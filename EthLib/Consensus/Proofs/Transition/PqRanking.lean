module

public import EthLib.Consensus.Proofs.Transition.RegisteredValidators
public import EthLib.Consensus.Transition.UpgradePq
import Std.Data.TreeSet.Lemmas

/-!
# Candidates at the PQ fork

Registration does not require activation. Only active validators enter the ranking.

The top-N selection of attester records, `pqSignerIndices`, is gone with the ring (spec ff6b25d3e).

Its theorems here were retired with it (PQ-FORK, "Retired").

The upgrade's sets are `computeUpgradeAttestingSet`'s.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

private theorem contains_index (rs : List ValidatorPQRegistration) (keys : Std.TreeSet Nat)
    (i : Nat) : (rs.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat)
      keys).contains i = true ↔ keys.contains i = true ∨ ∃ r ∈ rs, r.validatorIndex.toNat = i := by
  induction rs generalizing keys with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, Std.TreeSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
      compare_eq_iff_eq, List.mem_cons]
    grind

/-- On a run from genesis each active registered candidate is unslashed and has no assigned exit. -/
theorem computeValidators_candidate_iff {preset : Preset} {pre : BeaconState preset .hegota}
    {g : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (v : Validator) (i : Nat) :
    let rs := (pre.validatorPqRegistrations (by decide)).data
    let keys := rs.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) {}
    (v, i) ∈ pre.validators.data.toList.zipIdx.filter (fun (w, j) =>
      keys.contains j && isActiveValidator w (getCurrentEpoch pre)) ↔
      pre.validators.data[i]? = some v ∧ (∃ r ∈ rs, r.validatorIndex.toNat = i) ∧
      isActiveValidator v (getCurrentEpoch pre) = true ∧ v.slashed = false ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
  dsimp only
  simp only [List.mem_filter, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList,
    Bool.and_eq_true, ← Array.foldl_toList, contains_index, Std.TreeSet.contains_emptyc,
    Bool.false_eq_true, false_or, Array.mem_toList_iff]
  constructor
  · rintro ⟨found, ⟨r, mem, rfl⟩, active⟩
    obtain ⟨w, same, stays, unslashed, _⟩ := run.registeredValidator genesis caps delay r mem
    obtain rfl := Option.some.inj (same.symm.trans found)
    exact ⟨found, ⟨r, mem, rfl⟩, active, unslashed, stays⟩
  · rintro ⟨found, registered, active, _, _⟩
    exact ⟨found, registered, active⟩

/-- Testing the slashed flag and exit epoch explicitly gives the same ranked prefix at every cap. -/
theorem computeValidators_rankedPrefix {preset : Preset} {pre : BeaconState preset .hegota}
    {g : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (maxActive : UInt64) :
    let entries := pre.validators.data.toList.zipIdx
    let keys := (pre.validatorPqRegistrations (by decide)).data.foldl
      (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) {}
    let candidate := fun (v, i) => keys.contains i && isActiveValidator v (getCurrentEpoch pre)
    let prefixOf := fun (xs : List (Validator × Nat)) => (xs.mergeSort fun (a, i) (b, j) =>
      if a.effectiveBalance == b.effectiveBalance then i ≤ j
      else a.effectiveBalance > b.effectiveBalance).take maxActive.toNat
    prefixOf (entries.filter candidate) = prefixOf (entries.filter fun p =>
      candidate p && !p.1.slashed && p.1.exitEpoch == FAR_FUTURE_EPOCH) := by
  intro entries keys candidate prefixOf
  apply congrArg prefixOf
  apply List.filter_congr
  rintro ⟨v, i⟩ member
  cases passes : candidate (v, i) with
  | false => simp
  | true =>
    have inside := List.mem_filter.mpr ⟨member, passes⟩
    obtain ⟨_, _, _, unslashed, stays⟩ :=
      (computeValidators_candidate_iff run genesis caps delay v i).mp inside
    simp [unslashed, stays]

end EthLib.Consensus
