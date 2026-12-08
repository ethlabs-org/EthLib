module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Control: the epoch step never lowers the departure count, at every fork

Scratch control for ChainHolds:865 at d7fc7e88c, where `EpochStage.Edge.finiteExitLifecycle`
holds at every fork. Not for landing.

`departingAt` and `departedSince` are verbatim copies of the definitions in
`Totality/Departures.lean`, which does not build at this commit (its import `Totality/Supply`
fails).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

namespace BoundaryControl

/-- Verbatim copy of `departingAt` (Totality/Departures.lean). -/
def departingAt {fork : Fork} (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).filter fun position =>
    isActiveAt state (UInt64.ofNat (epoch - 1)) position &&
      !isActiveAt state (UInt64.ofNat epoch) position).length

/-- Verbatim copy of `departedSince` (Totality/Departures.lean). -/
def departedSince {fork : Fork} (state : BeaconState preset fork) (first : Nat) : Nat :=
  ((List.range' first ((getCurrentEpoch state).toNat - first)).map (departingAt state)).sum

/-- The departure test of one position at one epoch. -/
def departs {fork : Fork} (state : BeaconState preset fork) (y p : Nat) : Bool :=
  isActiveAt state (UInt64.ofNat (y - 1)) p && !isActiveAt state (UInt64.ofNat y) p

private theorem active_iff {v : Validator} {y : Nat} (lt : y < 2 ^ 64) :
    isActiveValidator v (UInt64.ofNat y) = true ↔
      v.activationEpoch.toNat ≤ y ∧ y < v.exitEpoch.toNat := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' lt]

private theorem far_toNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl

/-- A step that keeps the assigned epochs of each validator with an assigned exit keeps each
departure below the far-future epoch. -/
theorem departs_of_finiteExit {fork' : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset fork'} (life : FiniteExitLifecycle s t) {y p : Nat}
    (lt : y < 2 ^ 64 - 1) (d : departs s y p = true) : departs t y p = true := by
  unfold departs isActiveAt at d ⊢
  cases found : s.validators.data[p]? with
  | none => simp [found] at d
  | some v =>
    simp only [found, Option.map_some, Option.getD_some, Bool.and_eq_true,
      Bool.not_eq_true'] at d
    obtain ⟨d1, d2⟩ := d
    rw [active_iff (by omega)] at d1
    rw [← Bool.not_eq_true, active_iff (by omega)] at d2
    have finite : v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far, far_toNat] at d2 d1
      omega
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far, far_toNat] at d1
      omega
    obtain ⟨w, later, step⟩ := life.validators p v found finite
    have exit := step.exitEpoch finite
    have activation := step.activationEpoch assigned
    simp only [later, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true']
    rw [active_iff (by omega), ← Bool.not_eq_true, active_iff (by omega), exit, activation]
    omega

private theorem departingAt_le {fork' : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset fork'} (life : FiniteExitLifecycle s t) {y : Nat}
    (lt : y < 2 ^ 64 - 1) : departingAt s y ≤ departingAt t y := by
  unfold departingAt
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  calc (List.range s.validators.data.size).countP (departs s y)
      ≤ (List.range s.validators.data.size).countP (departs t y) :=
        List.countP_mono_left fun p _ d => departs_of_finiteExit life lt d
    _ ≤ (List.range t.validators.data.size).countP (departs t y) :=
        (List.range_sublist.mpr life.size_le).countP_le

private theorem sum_le {f g : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, le => by
    simp only [List.map_cons, List.sum_cons]
    have := le x List.mem_cons_self
    have := sum_le (l := l) (fun y m => le y (List.mem_cons_of_mem _ m))
    omega

/-- The epoch step keeps the assigned epochs of each validator with an assigned exit. -/
theorem finiteExitLifecycle_processEpoch {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) : FiniteExitLifecycle state after := by
  apply (processEpoch_trace computed).transport FiniteExitLifecycle .refl (fun a b => a.trans b)
  intro k _ a b ok
  exact (EpochStage.action_cases.mp ok).finiteExitLifecycle

/-- A step into the next epoch that keeps the assigned epochs of each validator with an assigned
exit counts at least the departures so far and those at the epoch it ends.

This is the direct bound that ChainHolds:865 needs, at every fork. -/
theorem departedSince_add_departingAt_le {fork' : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset fork'} (life : FiniteExitLifecycle s t)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat + 1) {first : Nat}
    (started : first ≤ (getCurrentEpoch s).toNat) :
    departedSince s first + departingAt s (getCurrentEpoch s).toNat ≤ departedSince t first := by
  have bound := UInt64.toNat_lt (getCurrentEpoch t)
  unfold departedSince
  rw [next, show (getCurrentEpoch s).toNat + 1 - first =
      (getCurrentEpoch s).toNat - first + 1 by omega, List.range'_concat, List.map_append,
    List.sum_append]
  simp only [Nat.one_mul, show first + ((getCurrentEpoch s).toNat - first) = (getCurrentEpoch s).toNat by omega,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have rest := sum_le (f := departingAt s) (g := departingAt t)
    (l := List.range' first ((getCurrentEpoch s).toNat - first)) fun y member => by
      rw [List.mem_range'_1] at member
      exact departingAt_le life (by omega)
  have last := departingAt_le life (y := (getCurrentEpoch s).toNat) (by omega)
  omega

/-- The boundary of ChainHolds:865 in its own terms: the epoch step, then a new slot. -/
theorem departedSince_of_processEpoch {cached epoched : BeaconState preset fork}
    (computed : processEpoch config checks cached = .ok epoched) {t : BeaconState preset fork}
    (validators : t.validators.data = epoched.validators.data)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch cached).toNat + 1) {first : Nat}
    (started : first ≤ (getCurrentEpoch cached).toNat) :
    departedSince cached first + departingAt cached (getCurrentEpoch cached).toNat ≤
      departedSince t first :=
  departedSince_add_departingAt_le
    ((finiteExitLifecycle_processEpoch computed).trans
      (RegistryLifecycle.of_data validators).finiteExit) next started

end BoundaryControl

end EthLib.Consensus
