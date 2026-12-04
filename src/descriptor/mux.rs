// SPDX-License-Identifier: CC0-1.0

//! Tapscript leaf version `0xc2` ("CHECKSIG multiplexer") leaves.
//!
//! Implements the script side of the draft BIPs "Tapscript Leaf Version 0xC2" and "SHRINCS: A
//! Compact Hash-Based Signature Scheme" (<https://github.com/SHRINCS/shrincs-bip>).
//!
//! In a leaf of version `0xc2` the signature opcodes take public keys of the form
//! `flag || pubkey_data`, where the one-byte scheme flag selects the signature scheme:
//!
//! * `0x01`: SHRINCS, a hash-based post-quantum scheme with 48-byte public keys;
//! * `0x02`: BIP 340 Schnorr, with 32-byte x-only public keys.
//!
//! Miniscript's type system is defined for leaf version `0xc0` only, so leaves of version `0xc2`
//! are not general miniscripts. Instead, a [`MuxLeaf`] is one of two fixed templates:
//!
//! * `pk_mux(KEY)`: `<KEY> OP_CHECKSIG`;
//! * `multi_mux(k,KEY_1,...,KEY_n)`:
//!   `<KEY_1> OP_CHECKSIG <KEY_2> OP_CHECKSIGADD ... <KEY_n> OP_CHECKSIGADD <k> OP_NUMEQUAL`.
//!
//! where each `KEY` is either an ordinary descriptor key expression (a BIP 340 key, flag `0x02`) or
//! `shrincs(HEX)` with the 96 hex characters of a SHRINCS public key (flag `0x01`). Keys of both
//! schemes can be mixed freely in one `multi_mux`.
//!
//! SHRINCS public keys cannot be derived from extended public keys, so a SHRINCS key in a
//! descriptor is always a fixed key, shared by every script the descriptor derives.
//!
//! # Experimental
//!
//! Both BIPs are drafts and no network enforces leaf version `0xc2`: until a soft fork activates
//! it, such a leaf is spendable by anyone who learns the script.

use core::convert::TryFrom;
use core::fmt;
use core::str::FromStr;

use bitcoin::opcodes::all::{OP_CHECKSIG, OP_CHECKSIGADD, OP_NUMEQUAL};
use bitcoin::script::{self, Instruction, PushBytesBuf};
use bitcoin::taproot::{LeafVersion, TapLeafHash};
use bitcoin::{Script, ScriptBuf, XOnlyPublicKey};

use crate::expression;
use crate::prelude::*;
use crate::util::varint_len;
use crate::{Error, FromStrKey, MiniscriptKey, Satisfier, ToPublicKey, TranslateErr, Translator};

/// The consensus value of the tapscript leaf version whose signature opcodes take flagged keys.
pub const TAPROOT_LEAF_MUX: u8 = 0xc2;
/// The scheme flag of SHRINCS public keys.
pub const MUX_FLAG_SHRINCS: u8 = 0x01;
/// The scheme flag of BIP 340 public keys.
pub const MUX_FLAG_BIP340: u8 = 0x02;
/// The byte size of a SHRINCS public key.
pub const SHRINCS_PUBLIC_KEY_SIZE: usize = 48;
/// The maximum byte size of a SHRINCS signature (a stateless signature).
pub const SHRINCS_MAX_SIGNATURE_SIZE: usize = 5777;
/// The minimum byte size of a SHRINCS signature (the first stateful signature).
pub const SHRINCS_MIN_SIGNATURE_SIZE: usize = 548;
/// The maximum stack element size in a leaf of version `0xc2`.
pub const MUX_MAX_STACK_ELEMENT_SIZE: usize = 6000;
/// The maximum number of keys in a `multi_mux`.
pub const MUX_MAX_KEYS: usize = 999;
/// The PSBT proprietary key prefix under which SHRINCS signatures are stored in an input.
///
/// The proprietary key has subtype [`PSBT_SHRINCS_SIG_SUBTYPE`] and key data
/// `shrincs_pubkey (48) || tapleaf_hash (32)`. The value is the signature as it goes in the
/// witness: the SHRINCS signature, optionally followed by a sighash type byte.
pub const PSBT_SHRINCS_PREFIX: &[u8] = b"shrincs";
/// The PSBT proprietary subtype of a SHRINCS tapscript signature.
pub const PSBT_SHRINCS_SIG_SUBTYPE: u8 = 0x00;

/// The leaf version `0xc2` as a [`LeafVersion`].
pub fn mux_leaf_version() -> LeafVersion {
    LeafVersion::from_consensus(TAPROOT_LEAF_MUX).expect("0xc2 is a valid future leaf version")
}

/// A 48-byte SHRINCS public key: `pk_seed || sl_root || sf_root`.
///
/// This crate treats the key as opaque bytes; it performs no SHRINCS cryptography.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShrincsPk([u8; SHRINCS_PUBLIC_KEY_SIZE]);

impl ShrincsPk {
    /// Wraps a serialized SHRINCS public key.
    pub const fn from_bytes(bytes: [u8; SHRINCS_PUBLIC_KEY_SIZE]) -> Self {
        ShrincsPk(bytes)
    }

    /// Parses a SHRINCS public key from a slice of exactly 48 bytes.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        let mut out = [0u8; SHRINCS_PUBLIC_KEY_SIZE];
        if bytes.len() != SHRINCS_PUBLIC_KEY_SIZE {
            return None;
        }
        out.copy_from_slice(bytes);
        Some(ShrincsPk(out))
    }

    /// The serialized public key.
    pub const fn to_bytes(self) -> [u8; SHRINCS_PUBLIC_KEY_SIZE] {
        self.0
    }

    /// The serialized public key.
    pub const fn as_bytes(&self) -> &[u8; SHRINCS_PUBLIC_KEY_SIZE] {
        &self.0
    }

    /// The PSBT proprietary key under which a signature by this key for `leaf_hash` is stored.
    pub fn psbt_sig_key(&self, leaf_hash: &TapLeafHash) -> bitcoin::psbt::raw::ProprietaryKey {
        use bitcoin::hashes::Hash as _;
        let mut key = Vec::with_capacity(SHRINCS_PUBLIC_KEY_SIZE + 32);
        key.extend_from_slice(&self.0);
        key.extend_from_slice(leaf_hash.as_byte_array());
        bitcoin::psbt::raw::ProprietaryKey {
            prefix: PSBT_SHRINCS_PREFIX.to_vec(),
            subtype: PSBT_SHRINCS_SIG_SUBTYPE,
            key,
        }
    }
}

impl fmt::Display for ShrincsPk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in &self.0 {
            write!(f, "{:02x}", b)?;
        }
        Ok(())
    }
}

impl fmt::Debug for ShrincsPk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for ShrincsPk {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Error> {
        let bad = || Error::Unexpected(format!("invalid SHRINCS public key `{}`", s));
        let b = s.as_bytes();
        if b.len() != SHRINCS_PUBLIC_KEY_SIZE * 2 {
            return Err(bad());
        }
        let nibble = |c: u8| match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            b'A'..=b'F' => Some(c - b'A' + 10),
            _ => None,
        };
        let mut out = [0u8; SHRINCS_PUBLIC_KEY_SIZE];
        for (i, pair) in b.chunks(2).enumerate() {
            out[i] = (nibble(pair[0]).ok_or_else(bad)? << 4) | nibble(pair[1]).ok_or_else(bad)?;
        }
        Ok(ShrincsPk(out))
    }
}

/// A public key in a leaf of version `0xc2`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MuxKey<Pk: MiniscriptKey> {
    /// A BIP 340 key, encoded in script as `0x02 || x-only key`.
    Schnorr(Pk),
    /// A SHRINCS key, encoded in script as `0x01 || key`.
    Shrincs(ShrincsPk),
}

impl<Pk: MiniscriptKey> MuxKey<Pk> {
    /// The scheme flag of this key.
    pub fn flag(&self) -> u8 {
        match self {
            MuxKey::Schnorr(..) => MUX_FLAG_BIP340,
            MuxKey::Shrincs(..) => MUX_FLAG_SHRINCS,
        }
    }

    /// The size of the flagged key as pushed in script, excluding the push opcode.
    pub fn encoded_len(&self) -> usize {
        match self {
            MuxKey::Schnorr(..) => 1 + 32,
            MuxKey::Shrincs(..) => 1 + SHRINCS_PUBLIC_KEY_SIZE,
        }
    }

    /// The maximum size of a witness item satisfying this key, including its length prefix,
    /// assuming SHRINCS signatures (with their optional sighash type byte) are at most
    /// `shrincs_sig_size` bytes.
    pub fn max_sig_item_size(&self, shrincs_sig_size: usize) -> usize {
        match self {
            // A 64-byte signature and a sighash type byte, with a one-byte length prefix.
            MuxKey::Schnorr(..) => 1 + 65,
            MuxKey::Shrincs(..) => varint_len(shrincs_sig_size) + shrincs_sig_size,
        }
    }

    fn translate<T, Q, E>(&self, t: &mut T) -> Result<MuxKey<Q>, TranslateErr<E>>
    where
        T: Translator<Pk, Q, E>,
        Q: MiniscriptKey,
    {
        Ok(match self {
            MuxKey::Schnorr(pk) => MuxKey::Schnorr(t.pk(pk)?),
            MuxKey::Shrincs(pk) => MuxKey::Shrincs(*pk),
        })
    }
}

impl<Pk: MiniscriptKey + ToPublicKey> MuxKey<Pk> {
    /// The flagged key bytes as pushed in script.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_len());
        out.push(self.flag());
        match self {
            MuxKey::Schnorr(pk) => out.extend_from_slice(&pk.to_x_only_pubkey().serialize()),
            MuxKey::Shrincs(pk) => out.extend_from_slice(pk.as_bytes()),
        }
        out
    }
}

impl MuxKey<XOnlyPublicKey> {
    /// Parses a flagged key as pushed in script. Returns `None` for unknown scheme flags and for
    /// keys of the wrong size for their scheme.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (flag, data) = bytes.split_first()?;
        match *flag {
            MUX_FLAG_BIP340 => XOnlyPublicKey::from_slice(data).ok().map(MuxKey::Schnorr),
            MUX_FLAG_SHRINCS => ShrincsPk::from_slice(data).map(MuxKey::Shrincs),
            _ => None,
        }
    }
}

impl<Pk: MiniscriptKey> fmt::Display for MuxKey<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MuxKey::Schnorr(pk) => write!(f, "{}", pk),
            MuxKey::Shrincs(pk) => write!(f, "shrincs({})", pk),
        }
    }
}

impl<Pk: MiniscriptKey> fmt::Debug for MuxKey<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MuxKey::Schnorr(pk) => write!(f, "{:?}", pk),
            MuxKey::Shrincs(pk) => write!(f, "shrincs({})", pk),
        }
    }
}

/// A taproot leaf of version `0xc2`: a single key or a `k`-of-`n` threshold over keys of
/// possibly different signature schemes. See the [module documentation](self).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MuxLeaf<Pk: MiniscriptKey> {
    /// `None` for `pk_mux`, the threshold for `multi_mux`.
    k: Option<usize>,
    keys: Vec<MuxKey<Pk>>,
}

impl<Pk: MiniscriptKey> MuxLeaf<Pk> {
    /// A `pk_mux(KEY)` leaf: `<KEY> OP_CHECKSIG`.
    pub fn single(key: MuxKey<Pk>) -> Self {
        MuxLeaf { k: None, keys: vec![key] }
    }

    /// A `multi_mux(k,KEY_1,...,KEY_n)` leaf.
    ///
    /// Errors unless `1 <= k <= n <= MUX_MAX_KEYS` and all keys are distinct.
    pub fn multi(k: usize, keys: Vec<MuxKey<Pk>>) -> Result<Self, Error> {
        if k == 0 || k > keys.len() || keys.len() > MUX_MAX_KEYS {
            return Err(Error::Unexpected(format!(
                "invalid multi_mux threshold {} of {}",
                k,
                keys.len()
            )));
        }
        for (i, key) in keys.iter().enumerate() {
            if keys[..i].contains(key) {
                return Err(Error::Unexpected(format!("duplicate key {} in multi_mux", key)));
            }
        }
        Ok(MuxLeaf { k: Some(k), keys })
    }

    /// The number of signatures required.
    pub fn k(&self) -> usize {
        self.k.unwrap_or(1)
    }

    /// The keys, in script order.
    pub fn keys(&self) -> &[MuxKey<Pk>] {
        &self.keys
    }

    /// Whether this is a `pk_mux` leaf, as opposed to a `multi_mux` leaf.
    pub fn is_single(&self) -> bool {
        self.k.is_none()
    }

    /// Iterates over the BIP 340 keys, in script order.
    pub fn iter_pk(&self) -> impl Iterator<Item = &Pk> {
        self.keys.iter().filter_map(|key| match key {
            MuxKey::Schnorr(pk) => Some(pk),
            MuxKey::Shrincs(..) => None,
        })
    }

    /// Iterates over the SHRINCS keys, in script order.
    pub fn iter_shrincs(&self) -> impl Iterator<Item = &ShrincsPk> {
        self.keys.iter().filter_map(|key| match key {
            MuxKey::Schnorr(..) => None,
            MuxKey::Shrincs(pk) => Some(pk),
        })
    }

    /// The leaf version of this leaf, `0xc2`.
    pub fn leaf_version(&self) -> LeafVersion {
        mux_leaf_version()
    }

    /// The size in bytes of the leaf script.
    pub fn script_size(&self) -> usize {
        // Every flagged key is pushed with a one-byte opcode and followed by a one-byte opcode.
        let keys: usize = self.keys.iter().map(|key| 1 + key.encoded_len() + 1).sum();
        match self.k {
            None => keys,
            Some(k) => keys + script::Builder::new().push_int(k as i64).len() + 1,
        }
    }

    /// The number of witness stack elements consumed by the script: one per key.
    pub fn max_satisfaction_witness_elements(&self) -> usize {
        self.keys.len()
    }

    /// The maximum size in bytes of the witness items satisfying the script, including their
    /// length prefixes, assuming SHRINCS signatures (with their optional sighash type byte) are
    /// at most `shrincs_sig_size` bytes.
    ///
    /// The satisfier signs with the `k` keys whose signatures are the smallest, so this is the
    /// size of the `k` largest signatures only if no smaller choice exists: the bound returned is
    /// the sum over the `k` *largest* signatures, which holds for any choice of signers.
    pub fn max_satisfaction_size(&self, shrincs_sig_size: usize) -> usize {
        let mut sizes: Vec<usize> = self
            .keys
            .iter()
            .map(|key| key.max_sig_item_size(shrincs_sig_size))
            .collect();
        sizes.sort_unstable_by(|a, b| b.cmp(a));
        let k = self.k();
        // Keys which do not sign take an empty witness item, which is one byte.
        sizes[..k].iter().sum::<usize>() + (sizes.len() - k)
    }

    /// Checks the structural validity of the leaf.
    pub fn sanity_check(&self) -> Result<(), Error> {
        match self.k {
            None if self.keys.len() == 1 => Ok(()),
            None => Err(Error::Unexpected("pk_mux takes exactly one key".to_string())),
            Some(k) => Self::multi(k, self.keys.clone()).map(|_| ()),
        }
    }

    /// Translates the BIP 340 keys of the leaf. SHRINCS keys are fixed and carried over as is.
    pub fn translate_pk<T, Q, E>(&self, t: &mut T) -> Result<MuxLeaf<Q>, TranslateErr<E>>
    where
        T: Translator<Pk, Q, E>,
        Q: MiniscriptKey,
    {
        let keys = self
            .keys
            .iter()
            .map(|key| key.translate(t))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(MuxLeaf { k: self.k, keys })
    }
}

impl<Pk: MiniscriptKey + ToPublicKey> MuxLeaf<Pk> {
    /// Encodes the leaf script.
    pub fn encode(&self) -> ScriptBuf {
        let mut builder = script::Builder::new();
        for (i, key) in self.keys.iter().enumerate() {
            let push = PushBytesBuf::try_from(key.to_bytes()).expect("flagged keys are short");
            builder = builder.push_slice(push).push_opcode(if i == 0 {
                OP_CHECKSIG
            } else {
                OP_CHECKSIGADD
            });
        }
        if let Some(k) = self.k {
            builder = builder.push_int(k as i64).push_opcode(OP_NUMEQUAL);
        }
        builder.into_script()
    }

    /// The leaf hash of the script under leaf version `0xc2`.
    pub fn leaf_hash(&self) -> TapLeafHash {
        TapLeafHash::from_script(&self.encode(), self.leaf_version())
    }

    /// Builds the witness stack items which satisfy the script (excluding the script and control
    /// block), using the signatures `satisfier` has for the leaf. If more than `k` signatures are
    /// available the smallest ones are used. Returns `None` if fewer than `k` are available.
    pub fn satisfy<S: Satisfier<Pk>>(&self, satisfier: &S) -> Option<Vec<Vec<u8>>> {
        let leaf_hash = self.leaf_hash();
        let mut sigs: Vec<Option<Vec<u8>>> = self
            .keys
            .iter()
            .map(|key| match key {
                MuxKey::Schnorr(pk) => satisfier
                    .lookup_tap_leaf_script_sig(pk, &leaf_hash)
                    .map(|sig| sig.to_vec()),
                MuxKey::Shrincs(pk) => satisfier.lookup_shrincs_sig(pk, &leaf_hash),
            })
            .collect();

        // Keep the `k` smallest signatures; an empty item means "this key does not sign".
        let mut available: Vec<(usize, usize)> = sigs
            .iter()
            .enumerate()
            .filter_map(|(i, sig)| sig.as_ref().map(|sig| (sig.len(), i)))
            .collect();
        if available.len() < self.k() {
            return None;
        }
        available.sort_unstable();
        for (_, i) in available.drain(self.k()..) {
            sigs[i] = None;
        }
        // The signature for the first key is consumed first, so it is the top of the stack.
        Some(
            sigs.into_iter()
                .rev()
                .map(Option::unwrap_or_default)
                .collect(),
        )
    }
}

impl MuxLeaf<XOnlyPublicKey> {
    /// Parses a leaf script of version `0xc2` which follows one of the two templates with only
    /// SHRINCS and BIP 340 keys. Returns `None` for any other script.
    pub fn parse_script(script: &Script) -> Option<Self> {
        let mut instructions = script.instructions_minimal();
        let mut keys = Vec::new();
        loop {
            let key = match instructions.next()?.ok()? {
                Instruction::PushBytes(bytes) if !keys.is_empty() => {
                    match MuxKey::from_bytes(bytes.as_bytes()) {
                        Some(key) => key,
                        // Not a key: this must be the threshold.
                        None => {
                            let k = script::read_scriptint(bytes.as_bytes()).ok()?;
                            return Self::parse_tail(k, keys, instructions);
                        }
                    }
                }
                Instruction::PushBytes(bytes) => MuxKey::from_bytes(bytes.as_bytes())?,
                Instruction::Op(op) if !keys.is_empty() => {
                    let k = Instruction::Op(op).script_num()?;
                    return Self::parse_tail(k, keys, instructions);
                }
                Instruction::Op(..) => return None,
            };
            let expected = if keys.is_empty() {
                OP_CHECKSIG
            } else {
                OP_CHECKSIGADD
            };
            if instructions.next()?.ok()?.opcode()? != expected {
                return None;
            }
            keys.push(key);
            if instructions.as_script().is_empty() {
                // `<KEY> OP_CHECKSIG` only: a pk_mux leaf.
                return if keys.len() == 1 {
                    Some(Self::single(keys.remove(0)))
                } else {
                    None
                };
            }
        }
    }

    fn parse_tail(
        k: i64,
        keys: Vec<MuxKey<XOnlyPublicKey>>,
        mut instructions: script::Instructions<'_>,
    ) -> Option<Self> {
        if instructions.next()?.ok()?.opcode()? != OP_NUMEQUAL || instructions.next().is_some() {
            return None;
        }
        let k = usize::try_from(k).ok()?;
        Self::multi(k, keys).ok()
    }
}

impl<Pk: FromStrKey> MuxLeaf<Pk> {
    /// Whether `s` looks like the string form of a [`MuxLeaf`], as opposed to a miniscript.
    pub(crate) fn is_mux_str(s: &str) -> bool {
        s.starts_with("pk_mux(") || s.starts_with("multi_mux(")
    }

    fn key_from_tree(tree: &expression::Tree) -> Result<MuxKey<Pk>, Error> {
        if tree.name == "shrincs" {
            if tree.args.len() != 1 {
                return Err(Error::Unexpected("shrincs() takes exactly one key".to_string()));
            }
            expression::terminal(&tree.args[0], ShrincsPk::from_str).map(MuxKey::Shrincs)
        } else {
            expression::terminal(tree, Pk::from_str).map(MuxKey::Schnorr)
        }
    }
}

impl<Pk: FromStrKey> expression::FromTree for MuxLeaf<Pk> {
    fn from_tree(top: &expression::Tree) -> Result<Self, Error> {
        match (top.name, top.args.len()) {
            ("pk_mux", 1) => Ok(Self::single(Self::key_from_tree(&top.args[0])?)),
            ("multi_mux", n) if n >= 2 => {
                let k = expression::terminal(&top.args[0], expression::parse_num)? as usize;
                let keys = top.args[1..]
                    .iter()
                    .map(Self::key_from_tree)
                    .collect::<Result<Vec<_>, _>>()?;
                Self::multi(k, keys)
            }
            _ => Err(Error::Unexpected(format!(
                "{}[#{} args] while parsing leaf of version 0xc2",
                top.name,
                top.args.len()
            ))),
        }
    }
}

impl<Pk: FromStrKey> FromStr for MuxLeaf<Pk> {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Error> {
        expression::check_valid_chars(s)?;
        let tree = expression::Tree::from_str(s)?;
        expression::FromTree::from_tree(&tree)
    }
}

impl<Pk: MiniscriptKey> fmt::Display for MuxLeaf<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.k {
            None => write!(f, "pk_mux({})", self.keys[0]),
            Some(k) => {
                write!(f, "multi_mux({}", k)?;
                for key in &self.keys {
                    write!(f, ",{}", key)?;
                }
                f.write_str(")")
            }
        }
    }
}

impl<Pk: MiniscriptKey> fmt::Debug for MuxLeaf<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.k {
            None => write!(f, "pk_mux({:?})", self.keys[0]),
            Some(k) => {
                write!(f, "multi_mux({}", k)?;
                for key in &self.keys {
                    write!(f, ",{:?}", key)?;
                }
                f.write_str(")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use core::str::FromStr;

    use bitcoin::hashes::Hash as _;
    use bitcoin::taproot::{self, TapLeafHash};
    use bitcoin::{secp256k1, Amount, OutPoint, Psbt, Transaction, TxIn, TxOut};

    use super::*;
    use crate::descriptor::TapLeaf;
    use crate::psbt::{PsbtExt, PsbtInputExt};
    use crate::{DefiniteDescriptorKey, Descriptor, DescriptorPublicKey};

    const XPUB: &str = "xpub6BgBgsespWvERF3LHQu6CnqdvfEvtMcQjYrcRzx53QJjSxarj2afYWcLteoGVky7D3UKDP9QyrLprQ3VCECoY49yfdDEHGCtMMj92pReUsQ";
    const K1: &str = "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5";
    const K2: &str = "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9";
    const NUMS: &str = "50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0";

    fn shrincs(tag: u8) -> String {
        format!("{:02x}", tag).repeat(48)
    }

    fn xonly(s: &str) -> XOnlyPublicKey {
        XOnlyPublicKey::from_str(s).unwrap()
    }

    #[test]
    fn leaf_string_round_trip_and_script() {
        let s = format!("pk_mux(shrincs({}))", shrincs(0xab));
        let leaf = MuxLeaf::<XOnlyPublicKey>::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        assert!(leaf.is_single());
        let script = leaf.encode();
        // <0x01 || 48-byte key> OP_CHECKSIG
        assert_eq!(script.len(), 1 + 49 + 1);
        assert_eq!(script.as_bytes()[0], 49);
        assert_eq!(script.as_bytes()[1], MUX_FLAG_SHRINCS);
        assert_eq!(&script.as_bytes()[2..50], &[0xab; 48]);
        assert_eq!(script.as_bytes()[50], OP_CHECKSIG.to_u8());
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MuxLeaf::parse_script(&script), Some(leaf));

        let s = format!("pk_mux({})", K1);
        let leaf = MuxLeaf::<XOnlyPublicKey>::from_str(&s).unwrap();
        assert_eq!(leaf.to_string(), s);
        let script = leaf.encode();
        assert_eq!(script.as_bytes()[..2], [33, MUX_FLAG_BIP340]);
        assert_eq!(script.len(), leaf.script_size());
        assert_eq!(MuxLeaf::parse_script(&script), Some(leaf));

        for k in [1usize, 2, 3] {
            let s = format!("multi_mux({},{},shrincs({}),{})", k, K1, shrincs(7), K2);
            let leaf = MuxLeaf::<XOnlyPublicKey>::from_str(&s).unwrap();
            assert_eq!(leaf.to_string(), s);
            assert_eq!(leaf.k(), k);
            let script = leaf.encode();
            assert_eq!(script.len(), leaf.script_size());
            assert_eq!(*script.as_bytes().last().unwrap(), OP_NUMEQUAL.to_u8());
            assert_eq!(MuxLeaf::parse_script(&script), Some(leaf));
        }
        // A threshold above 16 is pushed as data.
        let keys: Vec<_> = (0..20u8)
            .map(|i| MuxKey::<XOnlyPublicKey>::Shrincs(ShrincsPk([i; 48])))
            .collect();
        let leaf = MuxLeaf::multi(17, keys).unwrap();
        assert_eq!(leaf.encode().len(), leaf.script_size());
        assert_eq!(MuxLeaf::parse_script(&leaf.encode()), Some(leaf));
    }

    #[test]
    fn invalid_leaves() {
        type Leaf = MuxLeaf<XOnlyPublicKey>;
        Leaf::from_str("pk_mux()").unwrap_err();
        Leaf::from_str(&format!("pk_mux({},{})", K1, K2)).unwrap_err();
        Leaf::from_str(&format!("pk_mux(shrincs({}))", "ab".repeat(47))).unwrap_err();
        Leaf::from_str(&format!("pk_mux(shrincs({}))", "zz".repeat(48))).unwrap_err();
        Leaf::from_str(&format!("multi_mux(0,{})", K1)).unwrap_err();
        Leaf::from_str(&format!("multi_mux(2,{})", K1)).unwrap_err();
        Leaf::from_str(&format!("multi_mux(1,{},{})", K1, K1)).unwrap_err();
        Leaf::from_str(&format!("multi_mux(1,shrincs({0}),shrincs({0}))", shrincs(1))).unwrap_err();

        // Scripts which are not one of the templates.
        let good = Leaf::from_str(&format!("multi_mux(1,{},{})", K1, K2))
            .unwrap()
            .encode();
        let mut bytes = good.to_bytes();
        assert!(Leaf::parse_script(Script::from_bytes(&bytes[..bytes.len() - 1])).is_none());
        bytes.push(OP_CHECKSIG.to_u8());
        assert!(Leaf::parse_script(Script::from_bytes(&bytes)).is_none());
        // An unknown scheme flag.
        let mut bytes = Leaf::from_str(&format!("pk_mux({})", K1))
            .unwrap()
            .encode()
            .to_bytes();
        bytes[1] = 0x03;
        assert!(Leaf::parse_script(Script::from_bytes(&bytes)).is_none());
        assert!(Leaf::parse_script(Script::from_bytes(&[])).is_none());
    }

    #[test]
    fn descriptor_round_trip_and_spend_info() {
        let s = format!("tr({},{{pk({}),multi_mux(2,{},shrincs({}))}})", NUMS, K1, K2, shrincs(9));
        let desc = Descriptor::<XOnlyPublicKey>::from_str(&s).unwrap();
        assert_eq!(format!("{:#}", desc), s);
        // The checksummed form round trips too.
        assert_eq!(Descriptor::<XOnlyPublicKey>::from_str(&desc.to_string()).unwrap(), desc);
        desc.sanity_check().unwrap();

        let tr = match &desc {
            Descriptor::Tr(tr) => tr,
            _ => unreachable!(),
        };
        assert!(tr.has_mux_leaf());
        assert_eq!(tr.iter_scripts().count(), 1);
        let leaves: Vec<_> = tr.iter_leaves().collect();
        assert_eq!(leaves.len(), 2);
        assert_eq!(leaves[0].1.leaf_version(), taproot::LeafVersion::TapScript);
        let mux = leaves[1].1.as_mux().unwrap();
        assert_eq!(mux.leaf_version().to_consensus(), TAPROOT_LEAF_MUX);

        // The output commits to the mux script under leaf version 0xc2.
        let secp = secp256k1::Secp256k1::verification_only();
        let expected = taproot::TaprootBuilder::new()
            .add_leaf(1, leaves[0].1.encode())
            .unwrap()
            .add_leaf_with_ver(1, mux.encode(), mux_leaf_version())
            .unwrap()
            .finalize(&secp, xonly(NUMS))
            .unwrap();
        assert_eq!(tr.spend_info().output_key(), expected.output_key());
        // ... and differs from the same script under leaf version 0xc0.
        let other = taproot::TaprootBuilder::new()
            .add_leaf(1, leaves[0].1.encode())
            .unwrap()
            .add_leaf(1, mux.encode())
            .unwrap()
            .finalize(&secp, xonly(NUMS))
            .unwrap();
        assert_ne!(tr.spend_info().output_key(), other.output_key());

        // Only BIP 340 keys are visited as descriptor keys.
        use crate::ForEachKey;
        let mut keys = vec![];
        desc.for_each_key(|k| {
            keys.push(*k);
            true
        });
        assert_eq!(keys, vec![xonly(K1), xonly(K2), xonly(NUMS)]);
    }

    #[test]
    fn satisfaction_weight() {
        let s = format!("tr({},pk_mux(shrincs({})))", NUMS, shrincs(9));
        let desc = Descriptor::<XOnlyPublicKey>::from_str(&s).unwrap();
        // Witness: stack size varint diff is zero (0 -> 3 items, both one byte) plus one byte for
        // the count itself moving from 0... computed as in `Tr::max_weight_to_satisfy`:
        // signature item + script item + control block item.
        let script = 1 + 51;
        let control = 1 + 33;
        let worst = desc.max_weight_to_satisfy().unwrap().to_wu() as usize;
        assert_eq!(worst, (3 + SHRINCS_MAX_SIGNATURE_SIZE + 1) + script + control);
        let first = desc
            .max_weight_to_satisfy_with_shrincs_sig_size(SHRINCS_MIN_SIGNATURE_SIZE)
            .unwrap()
            .to_wu() as usize;
        assert_eq!(first, (3 + SHRINCS_MIN_SIGNATURE_SIZE) + script + control);

        // 2-of-3 with one SHRINCS key: the bound takes the two largest signatures.
        let leaf = MuxLeaf::<XOnlyPublicKey>::from_str(&format!(
            "multi_mux(2,{},shrincs({}),{})",
            K1,
            shrincs(1),
            K2
        ))
        .unwrap();
        assert_eq!(leaf.max_satisfaction_witness_elements(), 3);
        assert_eq!(leaf.max_satisfaction_size(548), (3 + 548) + 66 + 1);
    }

    struct Sigs {
        schnorr: Vec<(XOnlyPublicKey, taproot::Signature)>,
        shrincs: Vec<(ShrincsPk, Vec<u8>)>,
    }

    impl Satisfier<XOnlyPublicKey> for Sigs {
        fn lookup_tap_leaf_script_sig(
            &self,
            pk: &XOnlyPublicKey,
            _: &TapLeafHash,
        ) -> Option<taproot::Signature> {
            self.schnorr.iter().find(|(k, _)| k == pk).map(|(_, s)| *s)
        }

        fn lookup_shrincs_sig(&self, pk: &ShrincsPk, _: &TapLeafHash) -> Option<Vec<u8>> {
            self.shrincs
                .iter()
                .find(|(k, _)| k == pk)
                .map(|(_, s)| s.clone())
        }
    }

    fn schnorr_sig() -> taproot::Signature {
        taproot::Signature {
            signature: secp256k1::schnorr::Signature::from_slice(&[1; 64]).unwrap(),
            sighash_type: bitcoin::TapSighashType::Default,
        }
    }

    #[test]
    fn satisfy_orders_and_selects_signatures() {
        let pq = ShrincsPk([5; 48]);
        let leaf = MuxLeaf::<XOnlyPublicKey>::from_str(&format!(
            "multi_mux(2,{},shrincs({}),{})",
            K1, pq, K2
        ))
        .unwrap();
        let pq_sig = vec![9u8; 548];

        // Fewer than k signatures.
        let sat = Sigs { schnorr: vec![(xonly(K1), schnorr_sig())], shrincs: vec![] };
        assert_eq!(leaf.satisfy(&sat), None);

        // K1 and the SHRINCS key: the witness is in reverse key order.
        let sat =
            Sigs { schnorr: vec![(xonly(K1), schnorr_sig())], shrincs: vec![(pq, pq_sig.clone())] };
        let wit = leaf.satisfy(&sat).unwrap();
        assert_eq!(wit, vec![vec![], pq_sig.clone(), vec![1u8; 64]]);

        // All three available: the two smallest signatures are used.
        let sat = Sigs {
            schnorr: vec![(xonly(K1), schnorr_sig()), (xonly(K2), schnorr_sig())],
            shrincs: vec![(pq, pq_sig)],
        };
        let wit = leaf.satisfy(&sat).unwrap();
        assert_eq!(wit, vec![vec![1u8; 64], vec![], vec![1u8; 64]]);
    }

    #[test]
    fn psbt_update_and_finalize() {
        let pq = ShrincsPk([5; 48]);
        let s = format!(
            "tr({}/0/*,{{pk({}/1/*),multi_mux(2,{}/2/*,shrincs({}))}})",
            XPUB, XPUB, XPUB, pq
        );
        let desc = Descriptor::<DescriptorPublicKey>::from_str(&s).unwrap();
        assert!(desc.has_wildcard());
        let definite: Descriptor<DefiniteDescriptorKey> = desc.at_derivation_index(3).unwrap();
        let spk = definite.script_pubkey();
        assert!(spk.is_p2tr());
        // Different indexes give different scripts even though the SHRINCS key is fixed.
        assert_ne!(spk, desc.at_derivation_index(4).unwrap().script_pubkey());

        let mut psbt = Psbt::from_unsigned_tx(Transaction {
            version: bitcoin::transaction::Version::TWO,
            lock_time: bitcoin::absolute::LockTime::ZERO,
            input: vec![TxIn { previous_output: OutPoint::null(), ..Default::default() }],
            output: vec![TxOut { value: Amount::from_sat(1000), script_pubkey: spk.clone() }],
        })
        .unwrap();
        psbt.inputs[0].witness_utxo =
            Some(TxOut { value: Amount::from_sat(2000), script_pubkey: spk });
        psbt.inputs[0]
            .update_with_descriptor_unchecked(&definite)
            .unwrap();

        let input = &psbt.inputs[0];
        assert_eq!(input.tap_scripts.len(), 2);
        let (mux_script, mux_ver) = input
            .tap_scripts
            .values()
            .find(|(_, ver)| ver.to_consensus() == TAPROOT_LEAF_MUX)
            .cloned()
            .unwrap();
        let mux = MuxLeaf::parse_script(&mux_script).unwrap();
        let leaf_hash = TapLeafHash::from_script(&mux_script, mux_ver);
        assert_eq!(mux.leaf_hash(), leaf_hash);
        // The origin of the mux leaf's BIP 340 key is recorded, without the 0xc2 leaf hash.
        let mux_key = *mux.iter_pk().next().unwrap();
        let (leaf_hashes, (_fp, path)) = input.tap_key_origins.get(&mux_key).unwrap();
        assert!(leaf_hashes.is_empty());
        assert_eq!(path.to_string(), "2/3");
        // The key of the miniscript leaf has its leaf hash, as usual.
        assert!(input
            .tap_key_origins
            .values()
            .any(|(hashes, _)| hashes.len() == 1));

        // Without signatures the input cannot be finalized.
        let secp = secp256k1::Secp256k1::verification_only();
        assert!(psbt.clone().finalize_inp_mall(&secp, 0).is_err());

        // Add both signatures for the mux leaf and finalize. (The signatures are placeholders:
        // rust-miniscript's interpreter does not evaluate leaves of version 0xc2.)
        let pq_sig = vec![7u8; 548];
        psbt.inputs[0]
            .tap_script_sigs
            .insert((mux_key, leaf_hash), schnorr_sig());
        psbt.inputs[0]
            .proprietary
            .insert(pq.psbt_sig_key(&leaf_hash), pq_sig.clone());
        let key = pq.psbt_sig_key(&leaf_hash);
        assert_eq!(key.prefix, PSBT_SHRINCS_PREFIX);
        assert_eq!(key.key.len(), 80);
        assert_eq!(&key.key[48..], leaf_hash.as_byte_array());

        let sat = crate::psbt::PsbtInputSatisfier::new(&psbt, 0);
        let (witness, script_sig) = definite.get_satisfaction(&sat).unwrap();
        assert!(script_sig.is_empty());
        assert_eq!(witness.len(), 4);
        assert_eq!(witness[0], pq_sig);
        assert_eq!(witness[1], vec![1u8; 64]);
        assert_eq!(witness[2], mux_script.to_bytes());
        let control = taproot::ControlBlock::decode(&witness[3]).unwrap();
        assert_eq!(control.leaf_version.to_consensus(), TAPROOT_LEAF_MUX);
        let output_key = match &definite {
            Descriptor::Tr(tr) => tr.spend_info().output_key(),
            _ => unreachable!(),
        };
        assert!(control.verify_taproot_commitment(
            &secp,
            output_key.to_x_only_public_key(),
            &mux_script
        ));

        // The PSBT-only finalizer reaches the same witness from `tap_scripts`.
        psbt.finalize_inp_mut(&secp, 0).unwrap();
        let final_witness = psbt.inputs[0].final_script_witness.clone().unwrap();
        assert_eq!(final_witness.to_vec(), witness);
        assert!(psbt.inputs[0].tap_scripts.is_empty());
        let _ = TapLeaf::Mux(&mux);
    }
}
