module

public import EthLib.Base.Bytes
public import EthLib.Cryptography.Bls.Types
public import EthLib.Cryptography.Hash.Keccak

/-!
# `Consensus.DepositPubkey`

The ring [PQ beacon chain] names an XMSS public key in a 48-byte key field.

It derives a key and a VRF root from a BLS public key.

The input is 48 raw bytes, not a BLS key: it can also name an XMSS key.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/1747ff569be33c94f41d36284506caa94d1d72b6/specs/_features/pq/beacon-chain.md#new-compute_deposit_pubkey
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- PQ `XMSS_DEPOSIT_PREFIX`: 12 zero bytes, which start no compressed BLS public key. -/
def XMSS_DEPOSIT_PREFIX : Vector UInt8 12 := Vector.replicate 12 0

/-- PQ `LEGACY_XMSS_PUBKEY_DOMAIN`: the byte after a BLS key whose hash is a derived XMSS key. -/
def LEGACY_XMSS_PUBKEY_DOMAIN : UInt8 := 0

/-- PQ `LEGACY_VRF_ROOT_DOMAIN`: the byte after a BLS key whose hash is a derived VRF root. -/
def LEGACY_VRF_ROOT_DOMAIN : UInt8 := 1

/-- PQ `shake256`: the first 36 bytes of the SHAKE256 output. -/
def shake256Bytes36 (data : ByteArray) : Vector UInt8 36 :=
  Cryptography.Hash.Keccak.shake256 data 36

/-- `Bytes48(XMSS_DEPOSIT_PREFIX + pubkey)`: the 48-byte form that requests name an XMSS key by. -/
def requestPubkey (key : Vector UInt8 36) : Cryptography.Bls.BLSPubkey :=
  ⟨XMSS_DEPOSIT_PREFIX ++ key⟩

/-- PQ `is_legacy_pubkey`: the first 12 bytes of the key field are not the XMSS prefix. -/
def isLegacyPubkey (key : Vector UInt8 48) : Bool :=
  -- A compressed BLS key sets the top bit of its first byte, so its prefix is never zero.
  key.extract 0 12 != XMSS_DEPOSIT_PREFIX

/-- `XMSSPubkey(pubkey[12:])`: the last 36 bytes of a key field, whatever its first 12 are. -/
def requestXmssPubkey (key : Vector UInt8 48) : Vector UInt8 36 :=
  key.extract 12 48

/-- PQ `compute_legacy_xmss_pubkey`: the XMSS key derived from a BLS key. -/
def computeLegacyXmssPubkey (key : Vector UInt8 48) : Vector UInt8 36 :=
  -- SHAKE256 of the 48 key bytes followed by the domain byte 0x00.
  shake256Bytes36 ((packBytes key).push LEGACY_XMSS_PUBKEY_DOMAIN)

/-- PQ `compute_legacy_vrf_root`: the VRF root derived from a BLS key. -/
def computeLegacyVrfRoot (key : Vector UInt8 48) : Vector UInt8 36 :=
  -- SHAKE256 of the 48 key bytes followed by the domain byte 0x01.
  shake256Bytes36 ((packBytes key).push LEGACY_VRF_ROOT_DOMAIN)

/-- PQ `compute_deposit_pubkey`: the XMSS key that a deposit naming the key field is for. -/
def computeDepositPubkey (key : Vector UInt8 48) : Vector UInt8 36 :=
  if isLegacyPubkey key then computeLegacyXmssPubkey key else requestXmssPubkey key

/-- PQ `compute_deposit_vrf_root`: the VRF root of the validator that a deposit creates.

A legacy key gives the derived root.

Otherwise the root is the first 36 bytes of the signature field.

A PQ deposit does not sign with that field. -/
def computeDepositVrfRoot (key : Vector UInt8 48) (signature : Vector UInt8 96) :
    Vector UInt8 36 :=
  if isLegacyPubkey key then computeLegacyVrfRoot key else signature.extract 0 36

end EthLib.Consensus
