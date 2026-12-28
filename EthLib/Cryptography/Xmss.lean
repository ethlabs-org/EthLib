module

public import EthLib.Cryptography.Xmss.Constants
public import EthLib.Cryptography.Xmss.Types
public import EthLib.Cryptography.Xmss.Errors
public import EthLib.Cryptography.Xmss.Address
public import EthLib.Cryptography.Xmss.TweakableHash
public import EthLib.Cryptography.Xmss.Encoding
public import EthLib.Cryptography.Xmss.Ots
public import EthLib.Cryptography.Xmss.Tree
public import EthLib.Cryptography.Xmss.Verify
public import EthLib.Cryptography.Xmss.Serialization
public import EthLib.Cryptography.Xmss.Leaves

/-!
# leanXMSS verification

leanXMSS: two layers of XMSS of height 16 over WOTS+C one-time keys.

From PQ the beacon chain verifies the signatures of validators with it, as `xmss_verify`.

A public key is 32 bytes and a signature 2404 bytes.

These modules are those of `ad4e23432^`, which [#5461] removed, less key generation and signing.

The beacon chain only verifies, so it needs neither.

Source: the note "leanXMSS for Ethereum PQ-Consensus, specification draft", [`main.tex`][note].

[note]: https://github.com/leanEthereum/leanVM/blob/4af2cdddd7cd41b9df2cc7e123e314a91b0b4462/doc/lean_xmss/main.tex

[#5461]: https://github.com/ethlabs-org/EthLib/pull/5461
-/
