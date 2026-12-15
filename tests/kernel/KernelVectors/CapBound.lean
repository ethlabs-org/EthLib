module

import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# The cap of a compounding key across the PQ upgrade, in the kernel

Each case is a mainnet compounding key with a sweep threshold in its `sweepThreshold` field.

From PQ the cap of a compounding key is that field (pq/beacon-chain.md:1265–1273 at 60f972c2b).

Before PQ the cap ignores it: a compounding key has `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The kernel computes the caps, so a case holds only if the definitions give the stated values.
-/

open EthLib.Consensus EthLib.Base

/-- Compounding credentials whose byte 2 is `high`, and whose other bytes after the first are 0.

Bytes 1 and 2 held a count of increments in an earlier draft; no cap reads them now. -/
def capBoundCredentials (high : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 0x02 else if i.val = 2 then high else 0

/-- A compounding validator with those credentials, a sweep threshold and an effective balance. -/
def capBoundKey (high : UInt8) (threshold effective : Gwei) : Validator where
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
  sweepThreshold := threshold

/-- A key with a threshold of 8,192 ETH, at 8,192 ETH, exceeds its cap at Heze: 2,048 ETH. -/
theorem capBound_pre_pq_reading_fails :
    ¬ (capBoundKey 0 8192000000000 8192000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .hegota
        (capBoundKey 0 8192000000000 8192000000000) := by
  decide

/-- The same key meets its cap at PQ, its threshold of 8,192 ETH. -/
theorem capBound_pq_reading_holds :
    (capBoundKey 0 8192000000000 8192000000000).effectiveBalance ≤
      withdrawalMaxEffectiveBalance Preset.mainnet .pq
        (capBoundKey 0 8192000000000 8192000000000) := by
  decide

/-- At PQ the cap is the field, not bytes 1 and 2 of the credentials.

The credentials store 8,192 increments there, and the cap is the threshold of 2,048 ETH. -/
theorem capBound_pq_reads_field :
    withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey 0x20 2048000000000 0) =
      2048000000000 := by
  decide

/-- At PQ the bound equals the cap for thresholds of 8,192 ETH, 4,096 ETH and 2,048 ETH. -/
theorem capBound_eq_cap_pq_cases : ∀ threshold ∈ [8192000000000, 4096000000000, 2048000000000],
    capBoundAt Preset.mainnet .pq (capBoundKey 0 threshold 0) =
      withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey 0 threshold 0) := by
  intro threshold member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

/-- At PQ a threshold of 100 ETH is the cap, and the bound stays at 2,048 ETH.

That is `MAX_EFFECTIVE_BALANCE_ELECTRA`, the cap of the key before PQ. -/
theorem capBound_below_electra_pq :
    withdrawalMaxEffectiveBalance Preset.mainnet .pq (capBoundKey 0 100000000000 0) =
        100000000000 ∧
      capBoundAt Preset.mainnet .pq (capBoundKey 0 100000000000 0) = 2048000000000 := by
  decide
