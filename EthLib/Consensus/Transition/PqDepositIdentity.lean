module

public import EthLib.Consensus.Xmss

/-!
# `Consensus.Transition.PqDepositIdentity`

PQ: the XMSS identity of a new validator that a deposit names, and whether it may enter.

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

/-- Whether the key of the deposit starts with the XMSS deposit prefix. -/
def isXmssDeposit (deposit : PendingDeposit) : Bool := isXmssPubkey deposit.pubkey

/-- The PQ data that a deposit names: the XMSS public key, then the VRF root. -/
def depositPqData (deposit : PendingDeposit) : Vector UInt8 72 :=
  -- The key field gives the public key and the signature field gives the first 36 bytes as root.
  xmssPubkeyOf deposit.pubkey ++ Vector.ofFn fun i : Fin 36 => deposit.signature[i.val]

/-- Whether a validator PQ registration already holds the XMSS public key. -/
def isRegisteredXmssPubkey (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (key : XMSSPubkey) : Bool :=
  -- The key is the first 36 bytes of the PQ data of a registration.
  (state.validatorPqRegistrations heze).data.any (pqKey ·.pqData == key)

/-- Whether a deposit to a key that no validator has creates a validator.

An XMSS deposit is not verified, and any other deposit needs its BLS deposit signature. -/
def createsValidator (config : Config) (checks : SignatureChecks) (deposit : PendingDeposit) :
    Except TransitionError Bool := do
  -- BLS withdrawal credentials create no validator.
  if deposit.withdrawalCredentials[0] == BLS_WITHDRAWAL_PREFIX[0] then return false
  -- An XMSS deposit carries no signature, so it creates a validator.
  if isXmssDeposit deposit then return true
  -- Any other key needs a valid deposit signature, its proof of possession.
  isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
    deposit.amount deposit.signature

/-- Whether the new validator of a deposit is registered: it names an XMSS public key that no
registration holds, whatever its balance, as PQ `apply_pending_deposit` at spec 0272625d3 says
(WIP mirror of pq-fast/gloas-min-ring 0272625d3, as EIP-8530).

A registered validator is activated as before the upgrade and becomes a candidate of the attesting
set. For any other new validator the deposit appends no registration, and from spec 0272625d3 it
exits at once. -/
def mayEnter (state : BeaconState preset fork) (heze : .hegota ≤ fork) (deposit : PendingDeposit) :
    Bool :=
  -- The deposit names an XMSS public key.
  isXmssDeposit deposit &&
    -- No registration holds that key.
    !isRegisteredXmssPubkey state heze (xmssPubkeyOf deposit.pubkey)

/-- The state with a registration of the PQ data of the deposit for the validator at the index.

The registration joins the end of the list. -/
def registerDepositIdentity (state : BeaconState preset fork) (heze : .hegota ≤ fork)
    (index : ValidatorIndex) (deposit : PendingDeposit) : BeaconState preset fork :=
  let registration : ValidatorPQRegistration := ⟨index, depositPqData deposit⟩
  { state with validatorPqRegistrations :=
      fun _ => ⟨(state.validatorPqRegistrations heze).data.push registration⟩ }

end EthLib.Consensus.PqDepositIdentity
