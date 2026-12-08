/-
L7 review file: the attester records of the upgrade to PQ.
Check: `lake env lean review/pq-unit3-upgrade/AttesterRecords.lean`
-/
import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradePq

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-! STUB of L0's executable, mirroring `compute_attester_records` of fork.md at ba251841b.

Review only. When L0 lands `AttesterRecord` and `computeAttesterRecords`, this stub goes, and the
theorems below move into Proofs/Transition/UpgradePq.lean under L0's names. -/

structure AttesterRecord where
  validatorIndex : ValidatorIndex
  attesterActivationEpoch : Epoch
  attesterExitEpoch : Epoch

def computeAttesterRecords (maxActive : UInt64) (pre : BeaconState preset .hegota) :
    Array AttesterRecord :=
  let epoch := getCurrentEpoch pre
  let registered := pqRegisteredIndices pre
  let active := registered.toList.filter fun index =>
    match pre.validators.data[index]? with
    | some v => isActiveValidator v epoch
    | none => false
  let effective (index : Nat) := ((pre.validators.data[index]?).map (·.effectiveBalance)).getD 0
  let ranked := active.mergeSort fun i j =>
    if effective i == effective j then i ≤ j else effective i > effective j
  ((ranked.take maxActive.toNat).mergeSort (· ≤ ·)).toArray.map fun index =>
    ⟨UInt64.ofNat index, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩

/-! The theorems of L7, kernel-checked against the stub. -/

/-- Every registered index is the index of a registration, so it fits 64 bits. -/
theorem lt_of_mem_pqRegisteredIndices {pre : BeaconState preset .hegota} {index : Nat}
    (member : index ∈ pqRegisteredIndices pre) : index < 2 ^ 64 := by
  unfold pqRegisteredIndices at member
  suffices ∀ (start : Std.TreeSet Nat), (∀ k ∈ start, k < 2 ^ 64) →
      ∀ (rs : List _), ∀ k ∈ rs.foldl
        (fun (keys : Std.TreeSet Nat) (r : ValidatorPQRegistration) =>
          keys.insert r.validatorIndex.toNat) start, k < 2 ^ 64 by
    rw [← Array.foldl_toList] at member
    exact this ∅ (by simp) _ index member
  intro start bounded rs
  induction rs generalizing start with
  | nil => simpa using bounded
  | cons r rest ih =>
    refine ih _ fun k member => ?_
    rcases Std.TreeSet.mem_insert.mp member with same | old
    · have := r.validatorIndex.toNat_lt
      have same := Std.LawfulEqCmp.eq_of_compare same
      omega
    · exact bounded k old

/-- The attester records of the upgrade to PQ.

There are at most `maxActive` of them, in strictly increasing index order. Each starts at the
genesis epoch with no exit, and names a registered validator of the registry that is active at the
upgrade epoch. -/
theorem computeAttesterRecords_spec (maxActive : UInt64) (pre : BeaconState preset .hegota) :
    (computeAttesterRecords maxActive pre).size ≤ maxActive.toNat ∧
      ((computeAttesterRecords maxActive pre).toList.map (·.validatorIndex.toNat)).Pairwise
        (· < ·) ∧
      ∀ record ∈ computeAttesterRecords maxActive pre,
        record.attesterActivationEpoch = GENESIS_EPOCH ∧
          record.attesterExitEpoch = FAR_FUTURE_EPOCH ∧
          record.validatorIndex.toNat ∈ pqRegisteredIndices pre ∧
          ∃ v, pre.validators.data[record.validatorIndex.toNat]? = some v ∧
            isActiveValidator v (getCurrentEpoch pre) = true := by
  unfold computeAttesterRecords
  dsimp only
  generalize hActive : (pqRegisteredIndices pre).toList.filter _ = active
  generalize hRanked : active.mergeSort _ = ranked
  generalize hChosen : (ranked.take maxActive.toNat).mergeSort (fun a b => decide (a ≤ b)) =
    chosen
  -- Each chosen index is a registered index that passes the filter.
  have chosenMem : ∀ k ∈ chosen, k ∈ active := by
    intro k member
    rw [← hChosen, List.mem_mergeSort] at member
    have := List.mem_of_mem_take member
    rwa [← hRanked, List.mem_mergeSort] at this
  have activeMem : ∀ k ∈ active, k ∈ pqRegisteredIndices pre ∧
      ∃ v, pre.validators.data[k]? = some v ∧ isActiveValidator v (getCurrentEpoch pre) = true := by
    intro k member
    rw [← hActive, List.mem_filter] at member
    obtain ⟨inSet, passes⟩ := member
    refine ⟨Std.TreeSet.mem_toList.mp inSet, ?_⟩
    cases found : pre.validators.data[k]? with
    | none => simp [found] at passes
    | some v => exact ⟨v, rfl, by simpa [found] using passes⟩
  have small : ∀ k ∈ chosen, k < 2 ^ 64 := fun k member =>
    lt_of_mem_pqRegisteredIndices (activeMem k (chosenMem k member)).1
  -- The chosen indices are sorted and distinct.
  have nodup : chosen.Nodup := by
    rw [← hChosen]
    refine (List.mergeSort_perm _ _).nodup_iff.mpr ?_
    refine List.Nodup.sublist (List.take_sublist _ _) ?_
    rw [← hRanked]
    refine (List.mergeSort_perm _ _).nodup_iff.mpr ?_
    rw [← hActive]
    refine List.Nodup.sublist List.filter_sublist ?_
    exact Std.TreeSet.distinct_toList.imp fun different same => different (by
      rw [same]; exact Std.ReflCmp.compare_self)
  have sorted : chosen.Pairwise (fun a b => decide (a ≤ b) = true) := by
    rw [← hChosen]
    exact List.pairwise_mergeSort (fun a b c ab bc => by simp at *; omega)
      (fun a b => by simp; omega) _
  have increasing : chosen.Pairwise (· < ·) :=
    (sorted.and (List.nodup_iff_pairwise_ne.mp nodup)).imp fun ⟨le, ne⟩ => by
      simp at le; omega
  have toNat : ∀ k ∈ chosen, (UInt64.ofNat k).toNat = k := fun k member =>
    UInt64.toNat_ofNat_of_lt' (small k member)
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.size_map, List.size_toArray, ← hChosen, List.length_mergeSort]
    exact List.length_take_le _ _
  · simp only [Array.toList_map, List.map_map]
    have same : chosen.map ((·.validatorIndex.toNat) ∘
        fun index => (⟨UInt64.ofNat index, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩ : AttesterRecord)) =
        chosen := by
      conv => rhs; rw [← List.map_id chosen]
      exact List.map_congr_left fun k member => toNat k member
    rw [same]
    exact increasing
  · intro record member
    obtain ⟨k, inChosen, rfl⟩ := List.mem_map.mp (by simpa using member)
    dsimp only
    rw [toNat k inChosen]
    exact ⟨rfl, rfl, activeMem k (chosenMem k inChosen)⟩

/-- Each attester record of the upgrade names an unslashed validator.

On an arbitrary Heze state this needs two facts, which every reached state has: a registered
validator has no exit, since Heze removes the registration of one that exits, and a slashed
validator has an exit. -/
theorem computeAttesterRecords_unslashed (maxActive : UInt64) (pre : BeaconState preset .hegota)
    (unexited : ∀ index ∈ pqRegisteredIndices pre, ∀ v, pre.validators.data[index]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH)
    (slashedExit : ∀ (index : Nat) v, pre.validators.data[index]? = some v → v.slashed = true →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ record ∈ computeAttesterRecords maxActive pre, ∃ v,
      pre.validators.data[record.validatorIndex.toNat]? = some v ∧ v.slashed = false := by
  intro record member
  obtain ⟨-, -, registered, v, found, -⟩ :=
    (computeAttesterRecords_spec maxActive pre).2.2 record member
  refine ⟨v, found, ?_⟩
  cases flag : v.slashed
  · rfl
  · exact absurd (unexited _ registered v found) (slashedExit _ v found flag)

end EthLib.Consensus
#print axioms EthLib.Consensus.computeAttesterRecords_spec
#print axioms EthLib.Consensus.computeAttesterRecords_unslashed
#print axioms EthLib.Consensus.lt_of_mem_pqRegisteredIndices
