module

public import EthLib.Consensus.Xmss

/-!
# `Consensus.Transition.PqDepositIdentity`

PQ: the XMSS deposit prefix of a 48-byte key field, and the XMSS key after it.

[The PQ spec] gives the format: 12 zero bytes and the XMSS public key, and the VRF root.

[The PQ spec]: https://github.com/ethlabs-org/consensus-specs/blob/f90eeb4c2df145e83f3a1eba5ed2a069cece2c55/specs/_features/pq/beacon-chain.md#modified-apply_pending_deposit
-/

@[expose] public section

namespace EthLib.Consensus.PqDepositIdentity

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- PQ `XMSS_DEPOSIT_PREFIX`: 12 zero bytes, which start no compressed BLS public key. -/
def XMSS_DEPOSIT_PREFIX : Vector UInt8 12 := Vector.replicate 12 0

/-- Whether the first 12 bytes of the 48-byte key field are the XMSS deposit prefix. -/
def isXmssPubkey (pubkey : BLSPubkey) : Bool :=
  -- Byte `i` of the prefix is byte `i` of the key field.
  (Vector.ofFn fun i : Fin 12 => pubkey.bytes[i.val]) == XMSS_DEPOSIT_PREFIX

/-- The XMSS public key in a 48-byte key field: its bytes 12 to 47. -/
def xmssPubkeyOf (pubkey : BLSPubkey) : XMSSPubkey :=
  -- Byte `i` of the XMSS public key is byte `12 + i` of the key field.
  Vector.ofFn fun i : Fin 36 => pubkey.bytes[12 + i.val]

end EthLib.Consensus.PqDepositIdentity
