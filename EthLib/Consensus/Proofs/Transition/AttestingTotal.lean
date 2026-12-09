module

public import EthLib.Consensus.Proofs.Transition.AttesterRecords
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Churn

/-!
# The total active balance from PQ is at most the seats times the cap

From PQ the total active balance sums the attesting set.

Well-formed records let at most `MAX_ACTIVE_VALIDATORS` records attest at the current epoch.

So the total is at most that count times the largest effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base AttesterRecords

variable {preset : Preset} {fork : Base.Fork}

/-- From PQ, with unique records, an attesting validator's record attests at the epoch. -/
private theorem att_of_attesting {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (unique : s.AttesterRecordsUnique) {r : AttesterRecord} (member : r ∈ records s pq)
    {epoch : Epoch} (attesting : isAttestingValidator s pq r.validatorIndex epoch = true) :
    att (exitOf s) epoch.toNat r := by
  unfold isAttestingValidator at attesting
  rw [getAttesterRecord?_of_unique unique member] at attesting
  split at attesting
  · rename_i record v same found
    cases same
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at attesting
    obtain ⟨⟨⟨-, below⟩, from_⟩, upto⟩ := attesting
    refine ⟨UInt64.le_iff_toNat_le.mp from_, UInt64.lt_iff_toNat_lt.mp upto, ?_⟩
    simp only [exitOf, found, Option.map_some, Option.getD_some]
    exact UInt64.lt_iff_toNat_lt.mp below
  · exact absurd attesting (by simp)

/-- From PQ, with well-formed records, at most `MAX_ACTIVE_VALIDATORS` validators are active. -/
theorem RecordsWellFormed.activeIndices_length_le {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) :
    (getActiveValidatorIndices s (getCurrentEpoch s)).length ≤
      config.MAX_ACTIVE_VALIDATORS.toNat := by
  unfold getActiveValidatorIndices getAttesterIndices
  rw [dite_eq_left pq, List.length_mergeSort, List.filter_map, List.length_map,
    ← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun r member held => ?_)
    (wf.counted.weigh (getCurrentEpoch s).toNat (by omega))
  simp only [Function.comp, decide_eq_true_eq] at held ⊢
  exact att_of_attesting wf.unique member held

/-- From PQ, with well-formed records and effective balances at most `cap`, the total is bounded.

It is at most `MAX_ACTIVE_VALIDATORS * cap`, or one increment. -/
theorem getTotalActiveBalance_le_of_wellFormed {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) {cap : Nat}
    (capped : ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ cap) {total : Gwei}
    (computed : getTotalActiveBalance s = .ok total) :
    total.toNat ≤
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (config.MAX_ACTIVE_VALIDATORS.toNat * cap) := by
  have ok := getTotalActiveBalance_ok computed
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp ok
  set active := getActiveValidatorIndices s (getCurrentEpoch s)
  have marked : sumMarked s.validators.data (markIndices s.validators.data.size active) ≤
      config.MAX_ACTIVE_VALIDATORS.toNat * cap := by
    rw [sumMarked_markIndices_eq_stake, Models.stake]
    calc ∑ i ∈ active.toFinset, balanceAt s i.toNat
        ≤ ∑ _i ∈ active.toFinset, cap := Finset.sum_le_sum fun i _ => by
          unfold balanceAt
          cases found : s.validators.data[i.toNat]? with
          | none => exact Nat.zero_le _
          | some v => exact capped v (Array.mem_of_getElem? found)
      _ = active.toFinset.card * cap := by simp
      _ ≤ config.MAX_ACTIVE_VALIDATORS.toNat * cap :=
          Nat.mul_le_mul_right _
            ((List.toFinset_card_le active).trans wf.activeIndices_length_le)
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
  exact max_le_max (Nat.le_refl _) marked

/-- On mainnet from PQ, the consolidation churn is at most 512 ETH.

It needs well-formed records and each effective balance at most 2048 ETH.

The total is at most `2^14 * 2048` ETH, and the churn is that total over `2^16`, rounded down. -/
theorem getConsolidationChurnLimit_le_mainnet {s : BeaconState Preset.mainnet fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed Config.mainnet s pq)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance.toNat ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    {rate : Gwei} (computed : getConsolidationChurnLimit Config.mainnet s = .ok rate) :
    rate.toNat ≤ 512000000000 := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  unfold getConsolidationChurnLimit at computed
  rw [ite_eq_left gloas] at computed
  obtain ⟨total, totalOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨share, shareOk, rest⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have bound := getTotalActiveBalance_le_of_wellFormed wf capped totalOk
  have raw : Uint64.divChecked total Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT =
      .ok share := by
    unfold liftArith Except.mapError at shareOk
    split at shareOk
    · exact absurd shareOk (by simp)
    · rename_i v same
      simp only [Except.ok.injEq] at shareOk
      rw [same, shareOk]
  have divided := (Uint64.divChecked_ok_iff.mp raw).2
  rw [toNat_roundToIncrement]
  have quotient : Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = 2 ^ 16 := rfl
  have seats : Config.mainnet.MAX_ACTIVE_VALIDATORS.toNat = 2 ^ 14 := rfl
  have most : Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat = 2048000000000 := rfl
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := rfl
  rw [quotient] at divided
  rw [seats, most, increment] at bound
  have : share.toNat ≤ 512000000000 := by
    rw [divided]
    exact Nat.div_le_of_le_mul (by omega)
  exact Nat.le_trans (Nat.sub_le _ _) this

end EthLib.Consensus
