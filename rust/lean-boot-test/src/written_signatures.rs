// SPDX-License-Identifier: MIT
//! Checking a signature by FIPS 205, written directly in Rust. It exists only to be compared with the proved core,
//! in answers and in instructions; nothing else may use it.

use crate::written_hashes::Hasher;

/// A hash value or a part of a signature.
type Node = [u8; 16];

/// What a hash is for: the layer, the tree, the type, and three more numbers.
#[derive(Clone, Copy)]
struct Address(u8, u64, u8, [u32; 3]);

/// The first half of a hash.
fn half(hash: [u8; 32]) -> Node {
    let mut node = [0; 16];
    for (to, from) in node.iter_mut().zip(hash) {
        *to = from;
    }
    node
}

/// Starts a hash with an address. `begun` has taken the seed.
fn start(begun: &Hasher, Address(layer, tree, kind, numbers): Address) -> Hasher {
    let mut hash = begun.clone();
    hash.add(&[layer]);
    hash.add(&tree.to_be_bytes());
    hash.add(&[kind]);
    for number in numbers {
        hash.add(&number.to_be_bytes());
    }
    hash
}

/// Hashes one or two nodes.
fn short(begun: &Hasher, address: Address, nodes: &[Node]) -> Node {
    let mut hash = start(begun, address);
    for node in nodes {
        hash.add(node);
    }
    half(hash.end())
}

/// Goes along a chain to its end.
fn chain(begun: &Hasher, place: (u8, u64, u32), number: u32, first: u32, mut node: Node) -> Node {
    let (layer, tree, leaf) = place;
    for step in first..15 {
        let address = Address(layer, tree, 0, [leaf, number, step]);
        node = short(begun, address, &[node]);
    }
    node
}

/// Climbs from a leaf to the root of its tree.
fn climb(begun: &Hasher, tree: Address, mut index: u32, path: &[Node], mut node: Node) -> Node {
    let Address(layer, tree, kind, [pair, ..]) = tree;
    for (height, other) in (1..).zip(path) {
        let both = if index & 1 == 0 {
            [node, *other]
        } else {
            [*other, node]
        };
        index >>= 1;
        node = short(
            begun,
            Address(layer, tree, kind, [pair, height, index]),
            &both,
        );
    }
    node
}

/// The number that some bytes stand for, the highest first.
fn number(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0, |n, byte| n << 8 | u64::from(*byte))
}

/// The digits that a node is signed as.
fn digits(node: Node) -> [u32; 35] {
    let mut digits = [0; 35];
    let halves = node.into_iter().flat_map(|byte| [byte >> 4, byte & 15]);
    let mut left: u32 = 480;
    for (digit, half) in digits.iter_mut().zip(halves) {
        *digit = u32::from(half);
        left = left.wrapping_sub(*digit);
    }
    let [.., a, b, c] = &mut digits;
    (*a, *b, *c) = (left >> 8, left >> 4 & 15, left & 15);
    digits
}

/// The message, if the signature in front of it is right for the key.
pub(crate) fn signed<'a>(key: &[u8; 32], bytes: &'a [u8]) -> Option<&'a [u8]> {
    let (signature, message) = bytes.split_at_checked(7856)?;
    let (parts, _) = signature.as_chunks::<16>();
    let (first, parts) = parts.split_first()?;
    let ([seed, root], _) = key.as_chunks::<16>() else {
        return None;
    };
    let mut inner = Hasher::new();
    for piece in [first, &key[..], message] {
        inner.add(piece);
    }
    let mut chosen = Hasher::new();
    for piece in [&first[..], seed, &inner.end(), &[0; 4]] {
        chosen.add(piece);
    }
    let chosen = chosen.end();
    let (trees, rest) = chosen.split_at_checked(21)?;
    let (tree, rest) = rest.split_at_checked(7)?;
    let mut tree = number(tree) & 0x3f_ffff_ffff_ffff;
    let mut leaf = u32::try_from(number(rest.get(..2)?) & 511).ok()?;

    let mut begun = Hasher::new();
    begun.add(seed);
    begun.add(&[0; 48]);
    let (forest, layers) = parts.split_at_checked(14 * 13)?;
    let mut roots = start(&begun, Address(0, tree, 4, [leaf, 0, 0]));
    // Three bytes choose a leaf in two of the trees.
    let indices = trees.as_chunks::<3>().0.iter().flat_map(|three| {
        let both = number(three);
        [both >> 12, both & 0xfff]
    });
    for ((i, index), part) in (0..).zip(indices).zip(forest.as_chunks::<13>().0) {
        let (secret, path) = part.split_first()?;
        let index = u32::try_from(index).ok()? | i << 12;
        let node = short(&begun, Address(0, tree, 3, [leaf, 0, index]), &[*secret]);
        roots.add(&climb(
            &begun,
            Address(0, tree, 3, [leaf, 0, 0]),
            index,
            path,
            node,
        ));
    }
    let mut node = half(roots.end());
    for (layer, part) in (0..).zip(layers.as_chunks::<44>().0) {
        let (chains, path) = part.split_at_checked(35)?;
        let mut ends = start(&begun, Address(layer, tree, 1, [leaf, 0, 0]));
        for ((i, digit), part) in (0..).zip(digits(node)).zip(chains) {
            ends.add(&chain(&begun, (layer, tree, leaf), i, digit, *part));
        }
        let end = half(ends.end());
        node = climb(&begun, Address(layer, tree, 2, [0; 3]), leaf, path, end);
        leaf = u32::try_from(tree & 511).ok()?;
        tree >>= 9;
    }
    (node == *root).then_some(message)
}
