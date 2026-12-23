module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Transition.UpgradePq
import Std.Data.TreeSet.Lemmas

/-!
# Candidates at the PQ fork

Registration does not require activation. Only active validators enter the ranking.

A registered validator may have started to exit, or been slashed, so the ranking tests neither.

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
      List.mem_cons]
    grind

/-- The candidates of the ranking are the active validators with a registration. -/
theorem computeValidators_candidate_iff {preset : Preset} {pre : BeaconState preset .hegota}
    (v : Validator) (i : Nat) :
    let rs := (pre.validatorPqRegistrations (by decide)).data
    let keys := rs.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) {}
    (v, i) ∈ pre.validators.data.toList.zipIdx.filter (fun (w, j) =>
      keys.contains j && isActiveValidator w (getCurrentEpoch pre)) ↔
      pre.validators.data[i]? = some v ∧ (∃ r ∈ rs, r.validatorIndex.toNat = i) ∧
      isActiveValidator v (getCurrentEpoch pre) = true := by
  dsimp only
  simp only [List.mem_filter, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList,
    Bool.and_eq_true, ← Array.foldl_toList, contains_index, Std.TreeSet.contains_emptyc,
    Bool.false_eq_true, false_or, Array.mem_toList_iff]

end EthLib.Consensus
