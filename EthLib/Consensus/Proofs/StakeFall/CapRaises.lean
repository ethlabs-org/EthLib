module

public import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Proofs.Mutators
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Proofs: how many stored maxima a batch of threshold requests moves

A request writes the stored maximum of at most one validator.

So a payload moves at most as many maxima as it carries requests.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {fork : Fork}

/-- The positions of a registry whose stored maximum differs at a later state. -/
def capsMoved (s t : BeaconState preset fork) : Finset Nat :=
  (Finset.range s.validators.data.size).filter fun i =>
    (s.validators.data[i]?).map Validator.maxEffectiveBalance ≠
      (t.validators.data[i]?).map Validator.maxEffectiveBalance

/-- No maximum moves between equal registries. -/
theorem capsMoved_of_data {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) : capsMoved s t = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun i _ moved => moved ?_
  rw [same]

/-- A maximum that moves over two steps moves in one of them. -/
theorem capsMoved_trans {s m t : BeaconState preset fork}
    (grows : s.validators.data.size ≤ m.validators.data.size) :
    capsMoved s t ⊆ capsMoved s m ∪ capsMoved m t := by
  intro i member
  obtain ⟨inside, moved⟩ := Finset.mem_filter.mp member
  have inside := Finset.mem_range.mp inside
  simp only [capsMoved, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  by_cases first : (s.validators.data[i]?).map Validator.maxEffectiveBalance =
      (m.validators.data[i]?).map Validator.maxEffectiveBalance
  · exact .inr ⟨Nat.lt_of_lt_of_le inside grows, fun second => moved (first.trans second)⟩
  · exact .inl ⟨inside, first⟩

/-- One request keeps the registry's size and moves at most one maximum. -/
theorem sweepThreshold_capsMoved {izar : .izar ≤ fork} {s t : BeaconState preset fork}
    {request : SetSweepThresholdRequest}
    (ok : processSetSweepThresholdRequest s izar request = .ok t) :
    t.validators.data.size = s.validators.data.size ∧ (capsMoved s t).card ≤ 1 := by
  have none : s.validators.data.size = s.validators.data.size ∧ (capsMoved s s).card ≤ 1 := by
    rw [capsMoved_of_data rfl]
    exact ⟨rfl, Nat.zero_le _⟩
  unfold processSetSweepThresholdRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' first | split at ok | contradiction | (cases ok; exact none)
  rw [liftAccessor, mapError_ok_iff] at ok
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  refine ⟨by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], ?_⟩
  -- Only the named position is written.
  refine Finset.card_le_one.mpr fun i one j two => ?_
  simp only [capsMoved, Finset.mem_filter, BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set] at one two
  split at one <;> split at two <;> first | omega | exact absurd rfl one.2 | exact absurd rfl two.2

/-- **A batch of requests moves at most one maximum per request.** -/
theorem sweepThresholds_capsMoved {izar : .izar ≤ fork} {s t : BeaconState preset fork}
    {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) s = .ok t) :
    t.validators.data.size = s.validators.data.size ∧
      (capsMoved s t).card ≤ requests.length := by
  induction requests generalizing s with
  | nil =>
    cases ok
    rw [capsMoved_of_data rfl]
    exact ⟨rfl, Nat.zero_le _⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, others⟩ := ok
    obtain ⟨size, one⟩ := sweepThreshold_capsMoved first
    obtain ⟨sizes, more⟩ := ih others
    refine ⟨sizes.trans size, ?_⟩
    have cover := Finset.card_le_card (capsMoved_trans (t := t) (Nat.le_of_eq size.symm))
    have union := Finset.card_union_le (capsMoved s mid) (capsMoved mid t)
    rw [List.length_cons]
    omega

end EthLib.Consensus.StakeFall
