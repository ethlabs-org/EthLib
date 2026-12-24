module

import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Transition.UpgradeIzar

/-!
# The cap of a compounding key across the PQ upgrade, in the kernel

Each case is a mainnet compounding key whose credentials store a count of increments.

Bytes 1 and 2 of the credentials hold the count.

At Izar without a registration, the upgrade stores Electra's cap, not the count.

See `upgrade_validators_to_izar` in `specs/izar/fork.md` at 0df637d5f.

The kernel computes the caps, so a case holds only if the definitions give the stated values.
-/

open EthLib.Consensus EthLib.Base

/-- Compounding credentials whose byte 2 is `high`: a stored count of `high * 256` increments. -/
def capBoundCredentials (high : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 0x02 else if i.val = 2 then high else 0

/-- A compounding validator with those credentials and the given effective balance. -/
def capBoundKey (high : UInt8) (effective : Gwei) : Validator where
  pubkey := ⟨Vector.replicate 48 0⟩
  withdrawalCredentials := capBoundCredentials high
  effectiveBalance := effective
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := 0
  withdrawableEpoch := 0
  xmssPubkey := Validator.zeroKey
  vrfRoot := Validator.zeroKey

/-- A key storing 8,192 ETH, at 8,192 ETH, exceeds the cap read before PQ: 2,048 ETH at Heze. -/
theorem capBound_pre_pq_reading_fails :
    ¬ (capBoundKey 0x20 8192000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .hegota (capBoundKey 0x20 8192000000000) := by
  decide

/-- The record after the direct upgrade without a registration. -/
def capBoundUpgraded (high : UInt8) (effective : Gwei) : Validator :=
  IzarUpgrade.record (izarValidatorOfLegacy Preset.mainnet (fun _ => Validator.zeroKey)
    (fun _ => Validator.zeroKey) (capBoundKey high effective))

/-- At 8,192 ETH the key exceeds the 2,048 ETH cap that the upgrade stored. -/
theorem capBound_pq_reading_fails :
    ¬ (capBoundUpgraded 0x20 8192000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundUpgraded 0x20 8192000000000) := by
  decide

/-- A key at 2,048 ETH meets the PQ cap, whatever count it stores. -/
theorem capBound_pq_electra_holds :
    (capBoundUpgraded 0x20 2048000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundUpgraded 0x20 2048000000000) := by
  decide

/-- The fork permits 8,192 ETH, but the four unregistered keys each keep a 2,048 ETH cap. -/
theorem capBound_eq_cap_pq_cases : ∀ high ∈ [0x20, 0x08, 0x00, 0xff],
    capBoundAt Preset.mainnet .pq (capBoundUpgraded high 0) = 8192000000000 ∧
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundUpgraded high 0) =
        2048000000000 := by
  decide
