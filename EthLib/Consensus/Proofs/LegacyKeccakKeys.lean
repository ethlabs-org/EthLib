module

public import EthLib.Consensus.LegacyKeccakKeys

/-!
# Proofs: the byte layout of the keys derived with Keccak-256

A derived key is the Keccak-256 digest, then 8 zero bytes.

So a key whose last 8 bytes are not all zero is the derived key of no BLS key.
-/

@[expose] public section

namespace EthLib.Consensus.LegacyKeccak

open Base

/-- The first 32 bytes of `keccakBytes40` are the Keccak-256 digest. -/
theorem keccakBytes40_extract_head (data : ByteArray) :
    (keccakBytes40 data).extract 0 32 = Cryptography.Hash.Keccak.keccak256 data := by
  ext i hi
  simp only [Nat.sub_zero, Nat.lt_min] at hi
  rw [Vector.getElem_extract]
  simp only [Nat.zero_add]
  exact Vector.getElem_append_left (n := 32) hi.1

/-- **The last 8 bytes of `keccakBytes40` are zero.** -/
theorem keccakBytes40_extract_tail (data : ByteArray) :
    (keccakBytes40 data).extract 32 40 = Vector.replicate 8 0 := by
  ext i hi
  simp only [Nat.min_self] at hi
  rw [Vector.getElem_extract, Vector.getElem_replicate]
  exact (Vector.getElem_append_right (n := 32) (by omega) (by omega)).trans
    (Vector.getElem_replicate _)

/-- A key whose last 8 bytes are not all zero is no padded Keccak-256 digest. -/
theorem ne_keccakBytes40_of_extract_tail_ne {pubkey : XMSSPubkey}
    (tail : pubkey.extract 32 40 ≠ Vector.replicate 8 0) (data : ByteArray) :
    pubkey ≠ keccakBytes40 data := by
  rintro rfl
  exact tail (keccakBytes40_extract_tail data)

/-- **The last 8 bytes of a derived XMSS key are zero.**

So a key whose last 8 bytes are not all zero is the derived key of no BLS key. -/
theorem computeLegacyXmssPubkey_extract_tail (key : Vector UInt8 48) :
    (computeLegacyXmssPubkey key).extract 32 40 = Vector.replicate 8 0 :=
  keccakBytes40_extract_tail _

/-- The last 8 bytes of a derived VRF root are zero. -/
theorem computeLegacyVrfRoot_extract_tail (key : Vector UInt8 48) :
    (computeLegacyVrfRoot key).extract 32 40 = Vector.replicate 8 0 :=
  keccakBytes40_extract_tail _

/-- A key whose last 8 bytes are not all zero is not the derived XMSS key of `key`. -/
theorem ne_computeLegacyXmssPubkey_of_extract_tail_ne {pubkey : XMSSPubkey}
    (tail : pubkey.extract 32 40 ≠ Vector.replicate 8 0) (key : Vector UInt8 48) :
    pubkey ≠ computeLegacyXmssPubkey key := by
  rintro rfl
  exact tail (computeLegacyXmssPubkey_extract_tail key)

/-- The derived XMSS key hashes the key bytes and the domain byte 0x00. -/
theorem computeLegacyXmssPubkey_eq (key : Vector UInt8 48) :
    computeLegacyXmssPubkey key =
      keccakBytes40 ((bytesOfVector key).push LEGACY_XMSS_PUBKEY_DOMAIN) :=
  rfl

/-- The derived VRF root hashes the key bytes and the domain byte 0x01. -/
theorem computeLegacyVrfRoot_eq (key : Vector UInt8 48) :
    computeLegacyVrfRoot key = keccakBytes40 ((bytesOfVector key).push LEGACY_VRF_ROOT_DOMAIN) :=
  rfl

/-- The key of a deposit that names an XMSS key in request form is that key. -/
theorem computeDepositPubkey_of_not_legacy {key : Vector UInt8 48}
    (xmss : isLegacyPubkey key = false) (withdrawalCredentials : Bytes32) :
    computeDepositPubkey key withdrawalCredentials = requestXmssPubkey key := by
  simp [computeDepositPubkey, computeValidatorDepositPubkey, xmss]

/-- The last 8 bytes of the key of a legacy deposit are zero. -/
theorem computeDepositPubkey_extract_tail_of_legacy {key : Vector UInt8 48}
    (legacy : isLegacyPubkey key = true) (withdrawalCredentials : Bytes32) :
    (computeDepositPubkey key withdrawalCredentials).extract 32 40 = Vector.replicate 8 0 := by
  simp only [computeDepositPubkey, computeValidatorDepositPubkey, legacy, ↓reduceIte]
  exact keccakBytes40_extract_tail _

end EthLib.Consensus.LegacyKeccak
