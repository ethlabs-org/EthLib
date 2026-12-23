module

import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# The cap of a compounding key across the PQ upgrade, in the kernel

Each case is a mainnet compounding key whose credentials store a count of increments.

Bytes 1 and 2 of the credentials hold the count.

From pq-orbit c49bb00df PQ keeps Electra's cap and no longer reads the count.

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

/-- From PQ the key keeps Electra's cap, 2,048 ETH, and exceeds it: PQ reads no stored count.

Before c49bb00df the PQ cap read the stored 8,192 ETH, and the key met it. -/
theorem capBound_pq_reading_fails :
    ¬ (capBoundKey 0x20 8192000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey 0x20 8192000000000) := by
  decide

/-- A key at 2,048 ETH meets the PQ cap, whatever count it stores. -/
theorem capBound_pq_electra_holds :
    (capBoundKey 0x20 2048000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey 0x20 2048000000000) := by
  decide

/-- At PQ the bound and the cap are 2,048 ETH for each of four stored counts.

The counts are 8,192 ETH, 2,048 ETH, zero and 0xff00 increments.

Before c49bb00df the first case read 8,192 ETH. -/
theorem capBound_eq_cap_pq_cases : ∀ high ∈ [0x20, 0x08, 0x00, 0xff],
    capBoundAt Preset.mainnet .pq (capBoundKey high 0) = 2048000000000 ∧
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey high 0) = 2048000000000 := by
  decide
