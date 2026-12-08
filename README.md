![Build](https://github.com/rust-bitcoin/rust-miniscript/workflows/Continuous%20integration/badge.svg)

**Minimum Supported Rust Version:** 1.56.1

# Miniscript

Library for handling [Miniscript](http://bitcoin.sipa.be/miniscript/),
which is a subset of Bitcoin Script designed to support simple and general
tooling. Miniscripts represent threshold circuits of spending conditions,
and can therefore be easily visualized or serialized as human-readable
strings.

## High-Level Features

This library supports

* [Output descriptors](https://github.com/bitcoin/bitcoin/blob/master/doc/descriptors.md)
including embedded Miniscripts
* Parsing and serializing descriptors to a human-readable string format
* Compilation of abstract spending policies to Miniscript (enabled by the
`compiler` flag)
* Semantic analysis of Miniscripts and spending policies, with user-defined
public key types
* Encoding and decoding Miniscript as Bitcoin Script, given key types that
are convertible to `bitcoin::PublicKey`
* Determining satisfiability, and optimal witnesses, for a given descriptor;
completing an unsigned `bitcoin::TxIn` with appropriate data
* Determining the specific keys, hash preimages and timelocks used to spend
coins in a given Bitcoin transaction
* `no_std` support enabled by disabling the `default-features` and enabling
`"no-std"`. See `embedded/` for an example.

More information can be found in [the documentation](https://docs.rs/miniscript)
or in [the `examples/` directory](https://github.com/rust-bitcoin/rust-miniscript/tree/master/examples)

## SHRINCS and tapscript leaf version `0xc2` (experimental fork)

This branch (`shrincs`, based on the 12.x release line) adds descriptor support for the draft
[SHRINCS](https://github.com/SHRINCS/shrincs-bip) post-quantum signature scheme and the draft
tapscript leaf version `0xc2`, in which signature opcodes take keys of the form
`flag || pubkey_data`: flag `0x01` for a 48-byte SHRINCS key, `0x02` for a BIP 340 key.

Two new fragments may appear as leaves of a `tr()` descriptor:

| Fragment | Script |
|:--|:--|
| `pk_mux(KEY)` | `<KEY> OP_CHECKSIG` |
| `multi_mux(k,KEY_1,...,KEY_n)` | `<KEY_1> OP_CHECKSIG <KEY_2> OP_CHECKSIGADD ... <KEY_n> OP_CHECKSIGADD <k> OP_NUMEQUAL` |

Each `KEY` is `shrincs(<96 hex chars>)` or an ordinary key expression (a BIP 340 key); both kinds
can be mixed in one `multi_mux`.

```text
tr(xpub.../0/*,pk_mux(shrincs(8f2a...)))                    key path, or SHRINCS alone
tr(<unspendable>,multi_mux(2,xpub.../0/*,shrincs(8f2a...))) BIP 340 and SHRINCS together
```

What to know when using it:

* These leaves are **not** miniscripts: miniscript's type system is defined for leaf version
  `0xc0` only. They are the fixed templates above, represented by `descriptor::MuxLeaf`.
  `TapTree::iter` and `Tr::iter_scripts` skip them; use `iter_leaves` to visit every leaf.
* A SHRINCS key cannot be derived from an extended public key, so it is the same in every script
  a descriptor derives.
* This library does not sign or verify SHRINCS signatures. A `Satisfier` supplies them through
  `lookup_shrincs_sig`; for a PSBT they are read from proprietary input fields with prefix
  `shrincs`, subtype `0x00` and key data `shrincs_pubkey (48) || tapleaf_hash (32)`
  (`ShrincsPk::psbt_sig_key`).
* SHRINCS signatures are 548 to 5777 bytes. `Tr::max_weight_to_satisfy` assumes the maximum;
  `Tr::max_weight_to_satisfy_with_shrincs_sig_size` takes a tighter bound.
* Leaves of version `0xc2` are not considered by plans (`Descriptor::plan`).

**Do not use this with real funds.** Both BIPs are drafts and no network enforces leaf version
`0xc2`: today such a leaf is spendable by anyone who learns the script. See the
`descriptor::mux` module documentation for details.

## Building

The cargo feature `std` is enabled by default. At least one of the features `std` or `no-std` or both must be enabled.

Enabling the `no-std` feature does not disable `std`. To disable the `std` feature you must disable default features. The `no-std` feature only enables additional features required for this crate to be usable without `std`. Both can be enabled without conflict.

## Minimum Supported Rust Version (MSRV)

This library should always compile with any combination of features on **Rust 1.56.1**.

Some dependencies do not play nicely with our MSRV, if you are running the tests
you may need to pin some dependencies. See `./contrib/test.sh` for current pinning.

## Contributing

Contributions are generally welcome. If you intend to make larger changes please
discuss them in an issue before PRing them to avoid duplicate work and
architectural mismatches. If you have any questions or ideas you want to discuss
please join us in
[##miniscript](https://web.libera.chat/?channels=##miniscript) on Libera.

## Benchmarks

We use a custom Rust compiler configuration conditional to guard the bench mark code. To run the
bench marks use: `RUSTFLAGS='--cfg=bench' cargo +nightly bench`.


## Release Notes

See [CHANGELOG.md](CHANGELOG.md).


## Licensing

The code in this project is licensed under the [Creative Commons CC0 1.0
Universal license](LICENSE). We use the [SPDX license list](https://spdx.org/licenses/) and [SPDX
IDs](https://spdx.dev/ids/).
