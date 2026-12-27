// SPDX-License-Identifier: MIT
//! Compiles a proved core and links it into the crate whose build script includes this
//! file. It is a file and not a crate, so that a core's crate has no dependencies.
//!
//! 1. Lake checks the proofs of the core's module and turns it into C.
//! 2. The C compiler of Lean's own toolchain compiles that for the Rust target.
//! 3. The linker of the same toolchain links the core by itself, by `alone.ld`. That
//!    fails if the core needs anything from Lean's runtime.
//!
//! One list of calls gives both the Rust declarations and a C assertion on the type of
//! each function Lean made, so the two sides cannot disagree. The method is Cada's.

use std::env;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A core to link: one Lean module and what it exports.
pub(crate) struct Core {
    /// The unit: its directory in `lean/LeanBoot`.
    pub(crate) module: &'static str,
    /// Its calls: the symbol, its type in Rust and its type in C. In C, the
    /// caller's memory is a `lean_object *`.
    pub(crate) calls: &'static [(&'static str, &'static str, &'static str)],
}

impl Core {
    /// Builds and links the core.
    pub(crate) fn link(&self) -> Result<(), Box<dyn Error>> {
        let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
        let root = here.join("../..").canonicalize()?;
        let out = PathBuf::from(env::var("OUT_DIR")?);
        for input in [
            "rust/core-build",
            "lean/LeanBoot",
            "lakefile.toml",
            "lean-toolchain",
        ] {
            println!("cargo::rerun-if-changed={}", root.join(input).display());
        }
        println!("cargo::rerun-if-changed=build.rs");

        // Cargo may run two build scripts at once, but Lake must not run twice.
        fs::create_dir_all(root.join(".lake"))?;
        let turn = fs::File::create(root.join(".lake/rust-build.lock"))?;
        turn.lock()?;
        let (code, proofs) = self.modules(&root);
        run(Command::new("lake")
            .current_dir(&root)
            // The proof is built too: a core never links without it.
            .arg("build")
            .args(proofs)
            .arg(format!("{code}:c")))?;
        let prefix =
            run(Command::new("lake")
                .current_dir(&root)
                .args(["env", "lean", "--print-prefix"]))?;
        turn.unlock()?;

        let tools = Path::new(prefix.trim());
        let object = self.compile(&root, &code, tools, &out)?;
        self.link_alone(&root, tools, &out, &object)?;
        let module = self.module;
        let archive = out.join(format!("liblean_boot_{module}.a"));
        if archive.exists() {
            fs::remove_file(&archive)?;
        }
        run(Command::new(tools.join("bin/llvm-ar"))
            .arg("rcs")
            .arg(&archive)
            .arg(&object))?;
        self.declare(&out)?;
        println!("cargo::rustc-link-search=native={}", out.display());
        println!("cargo::rustc-link-lib=static=lean_boot_{module}");
        Ok(())
    }

    /// The Lean module of the code, and those of its proofs.
    fn modules(&self, root: &Path) -> (String, Vec<String>) {
        let unit = self.module;
        let files = root.join("lean/LeanBoot").join(unit);
        if !files.is_dir() {
            // A unit whose files are still in one directory for each layer.
            return (
                format!("LeanBoot.Core.{unit}"),
                vec![format!("LeanBoot.Refinement.{unit}")],
            );
        }
        let mut proofs = vec![format!("LeanBoot.{unit}.Refinement")];
        if files.join("Theorems.lean").exists() {
            proofs.push(format!("LeanBoot.{unit}.Theorems"));
        }
        (format!("LeanBoot.{unit}.Impl"), proofs)
    }

    /// Compiles the module's C, with an assertion on the type of each call.
    fn compile(
        &self,
        root: &Path,
        code: &str,
        tools: &Path,
        out: &Path,
    ) -> Result<PathBuf, Box<dyn Error>> {
        let generated = root
            .join(".lake/build/ir")
            .join(code.replace('.', "/"))
            .with_extension("c");
        let mut source = format!("#include \"{}\"\n", generated.display());
        for (name, _, c) in self.calls {
            source.push_str(&format!(
                "_Static_assert(__builtin_types_compatible_p(__typeof__({name}), {c}), \
                 \"{name} is not {c}\");\n"
            ));
        }
        let path = out.join("core.c");
        fs::write(&path, source)?;
        let object = out.join("core.o");
        run(Command::new(tools.join("bin/clang"))
            .args(target_flags(&env::var("TARGET")?)?)
            .args(["-std=c11", "-O2", "-ffreestanding", "-nostdinc"])
            .args(["-ffunction-sections", "-Wall", "-Werror"])
            // Lean emits labels and temporaries it does not always use.
            .args(["-Wno-unused-label", "-Wno-unused-variable"])
            .args(["-Wno-unused-value", "-Wno-unused-but-set-variable"])
            .arg("-isystem")
            .arg(tools.join("include/clang"))
            .arg("-isystem")
            .arg(tools.join("include"))
            .arg("-c")
            .arg(&path)
            .arg("-o")
            .arg(&object))?;
        Ok(object)
    }

    /// Links the core by itself, keeping what its calls reach.
    fn link_alone(
        &self,
        root: &Path,
        tools: &Path,
        out: &Path,
        object: &Path,
    ) -> Result<(), Box<dyn Error>> {
        run(Command::new(tools.join("bin/ld.lld"))
            .arg("--gc-sections")
            .args(
                self.calls
                    .iter()
                    .map(|call| format!("--undefined={}", call.0)),
            )
            .args(["--entry", "0", "-T"])
            .arg(root.join("rust/core-build/alone.ld"))
            .arg("-o")
            .arg(out.join("alone.elf"))
            .arg(object))
        .map_err(|e| format!("the core does not stand alone: {e}"))?;
        Ok(())
    }

    /// Writes the Rust declarations.
    fn declare(&self, out: &Path) -> Result<(), Box<dyn Error>> {
        let mut text = String::from(
            "// SAFETY: a C assertion made from the same list holds each function to its type.\n\
             unsafe extern \"C\" {\n",
        );
        for (name, rust, _) in self.calls {
            text.push_str(&format!("    pub(super) fn {name}{rust};\n"));
        }
        text.push_str("}\n");
        fs::write(out.join("calls.rs"), text)?;
        Ok(())
    }
}

/// The compiler flags that match a Rust target's code.
fn target_flags(target: &str) -> Result<&'static [&'static str], String> {
    match target {
        "aarch64-unknown-none-softfloat" => Ok(&[
            "--target=aarch64-unknown-none",
            "-mgeneral-regs-only",
            "-mstrict-align",
            // The register belongs to the platform, as `rust/.cargo/config.toml` says.
            "-ffixed-x18",
        ]),
        "aarch64-unknown-linux-gnu" => Ok(&["--target=aarch64-unknown-linux-gnu", "-fPIC"]),
        "x86_64-unknown-linux-gnu" => Ok(&["--target=x86_64-unknown-linux-gnu", "-fPIC"]),
        other => Err(format!("no compiler flags are recorded for {other}")),
    }
}

/// Runs a tool and returns what it printed, or why it failed.
fn run(command: &mut Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let done = command
        .output()
        .map_err(|e| format!("{program}: {e} (`scripts/setup_lean.sh` installs Lean)"))?;
    let said = String::from_utf8_lossy(&done.stdout).into_owned();
    if done.status.success() {
        return Ok(said);
    }
    let error = String::from_utf8_lossy(&done.stderr);
    Err(format!("{program} failed:\n{said}{error}"))
}
