module

public import EthLib.Base.Bytes
public import EthLib.Base.Fork
public import EthLib.Cryptography.Bls.Types
public import EthLib.Cryptography.Hash.Keccak

/-!
# `Consensus.DepositPubkey`

The ring's PQ beacon chain names an XMSS public key in a 48-byte key field.

It derives a key and a VRF root from a BLS public key.

The input is 48 raw bytes, not a BLS key: it can also name an XMSS key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- PQ `XMSSPubkey`: a leanXMSS public key. -/
abbrev XMSSPubkey := Vector UInt8 40

/-- PQ `VRFRoot`: the root of a validator's VRF tree. -/
abbrev VRFRoot := Vector UInt8 40

/-- PQ `XMSS_DEPOSIT_PREFIX`: 8 zero bytes, which start no compressed BLS public key. -/
def XMSS_DEPOSIT_PREFIX : Vector UInt8 8 := Vector.replicate 8 0

/-- PQ `LEGACY_XMSS_PUBKEY_DOMAIN`: the byte after a BLS key whose hash is a derived XMSS key. -/
def LEGACY_XMSS_PUBKEY_DOMAIN : UInt8 := 0

/-- PQ `LEGACY_VRF_ROOT_DOMAIN`: the byte after a BLS key whose hash is a derived VRF root. -/
def LEGACY_VRF_ROOT_DOMAIN : UInt8 := 1

/-- PQ `LEGACY_DEPOSIT_PUBKEY_DOMAIN` (9b46ad6ce): the last byte hashed for a legacy deposit key.
-/
def LEGACY_DEPOSIT_PUBKEY_DOMAIN : UInt8 := 2

/-- Izar pads each legacy digest to 40 bytes (izar/beacon-chain.md:1519–1558 at 1880af939). -/
def keccakBytes40 (data : ByteArray) : Vector UInt8 40 :=
  Cryptography.Hash.Keccak.keccak256 data ++ Vector.replicate 8 (0 : UInt8)

/-- `Bytes48(XMSS_DEPOSIT_PREFIX + pubkey)`: the 48-byte form that requests name an XMSS key by. -/
def requestPubkey (key : XMSSPubkey) : Cryptography.Bls.BLSPubkey :=
  ⟨XMSS_DEPOSIT_PREFIX ++ key⟩

/-- PQ `is_legacy_pubkey`: the first 8 bytes of the key field are not the XMSS prefix. -/
def isLegacyPubkey (key : Vector UInt8 48) : Bool :=
  -- A compressed BLS key sets the top bit of its first byte, so its prefix is never zero.
  key.extract 0 8 != XMSS_DEPOSIT_PREFIX

/-- `XMSSPubkey(pubkey[8:])`: the last 40 bytes of a key field, whatever its first 8 are. -/
def requestXmssPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  key.extract 8 48

/-- PQ `compute_legacy_xmss_pubkey`: the XMSS key derived from a BLS key. -/
def computeLegacyXmssPubkey (key : Vector UInt8 48) : XMSSPubkey :=
  keccakBytes40 ((bytesOfVector key).push LEGACY_XMSS_PUBKEY_DOMAIN)

/-- PQ `compute_legacy_vrf_root`: the VRF root derived from a BLS key. -/
def computeLegacyVrfRoot (key : Vector UInt8 48) : VRFRoot :=
  keccakBytes40 ((bytesOfVector key).push LEGACY_VRF_ROOT_DOMAIN)

/-- Izar `compute_deposit_pubkey`, at 1880af939: the XMSS key of a validator or builder deposit.

A legacy key is hashed with the withdrawal credentials of the deposit.

So two legacy deposits with one BLS key and other credentials get other XMSS keys.

The only exception is a collision of Keccak-256.

Which validator holds a given XMSS key is a separate question that the hash does not answer.

An XMSS key named in request form is read back, whatever the credentials. -/
def computeValidatorDepositPubkey (key : Vector UInt8 48) (withdrawalCredentials : Bytes32) :
    XMSSPubkey :=
  if isLegacyPubkey key then
    keccakBytes40 ((bytesOfVector (key ++ withdrawalCredentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN)
  else requestXmssPubkey key

/-- PQ `compute_deposit_vrf_root`: the VRF root of the validator that a deposit creates.

A legacy key gives the derived root.

Otherwise the root is the first 40 bytes of the signature field.

A PQ deposit does not sign with that field. -/
def computeDepositVrfRoot (key : Vector UInt8 48) (signature : Vector UInt8 96) :
    VRFRoot :=
  if isLegacyPubkey key then computeLegacyVrfRoot key else signature.extract 0 40

/-- The 48-byte key by which a validator deposit names its validator.

Before Izar it is the key of the deposit.

From Izar it is the request form of `compute_deposit_pubkey` (1880af939).

That key reads the key of the deposit and its withdrawal credentials.

So a legacy deposit reaches the validator that holds its credential-bound key, if any.

The hash does not say who created that holder: holder provenance is a separate fact. -/
def validatorDepositRecordPubkey (fork : Base.Fork) (pubkey : Cryptography.Bls.BLSPubkey)
    (withdrawalCredentials : Bytes32) : Cryptography.Bls.BLSPubkey :=
  if .izar ≤ fork then requestPubkey (computeValidatorDepositPubkey pubkey.bytes
    withdrawalCredentials)
  else pubkey

end EthLib.Consensus
