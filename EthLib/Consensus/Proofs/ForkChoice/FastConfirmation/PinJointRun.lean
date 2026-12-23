module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointEnds
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointMembership
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.ExitCharges
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The PQ pin's drift and ledger bridge, jointly, from the run

Within depth 4 the drift and the bridge weigh each key at the ends of the two branch runs.

The weights are the joint coefficients of `PinJointCoefficients.lean`, per key and per end.

This file ties each key's readings to the branch runs and bounds the weighted ends.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- An update's slot step lands in the epoch after the update's. -/
theorem Run.UpdateAt.after_epoch {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {m u after : BeaconState preset fork}
    (input : Run.UpdateAt run m u)
    (computed : advanceSlotAcross config checks ⟨fork, m⟩ = .ok ⟨fork, after⟩) :
    (getCurrentEpoch after).toNat = (getCurrentEpoch m).toNat + 1 := by
  obtain ⟨slotRun, -, -, -, boundary, -, -, -⟩ := input
  have moved := (advanceSlotAcross_cases computed).1
  have next := slotRun.next_toNat
  have zero := congrArg UInt64.toNat boundary
  rw [UInt64.toNat_mod, next] at zero
  dsimp only at moved
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, moved]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with empty | positive
  · rw [empty, Nat.mod_zero] at zero
    simp at zero
  · rw [UInt64.toNat_zero] at zero
    rw [Nat.succ_div]
    simp [Nat.dvd_of_mod_eq_zero zero]

namespace PinBranchDrift

def stepEndPartWeightedAt (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : BeaconState preset fork → ReserveParts → ℕ) (w : ℕ → ℕ) (start : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        w ((getCurrentEpoch before.state).toNat - start) *
          part (cast (congrArg (BeaconState preset) same) before.state)
            (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state) anc
              windowEnd)
      else 0
    else 0
  | _, _, .block .. => 0

/-- One part of the pin-only end reserve at each epoch end of a run, weighed by its offset.

The offset is the end's input epoch less the run's first epoch. -/
def runEndPartWeightedAt (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : BeaconState preset fork → ReserveParts → ℕ) (w : ℕ → ℕ)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => runEndPartWeightedAt config anc windowEnd part w pre +
      stepEndPartWeightedAt config anc windowEnd part w (getCurrentEpoch x.state).toNat step

/-- A part that does not read the end's state gives `runEndPartWeighted`. -/
theorem runEndPartWeightedAt_const (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (w : ℕ → ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    runEndPartWeightedAt config anc windowEnd (fun _ => part) w run =
      runEndPartWeighted config anc windowEnd part w run := by
  induction run with
  | nil => simp only [runEndPartWeightedAt, runEndPartWeighted]
  | snoc pre step ih =>
    simp only [runEndPartWeightedAt, runEndPartWeighted, ih]
    cases step <;> simp [stepEndPartWeightedAt, stepEndPartWeighted]

/-- The weighted end parts as end amounts: each end reads its weight times its part.

So `Run.endAmount_keys_le` can take them as its weighted bounds. -/
theorem runEndPartWeightedAt_eq_endAmount (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : BeaconState preset fork → ReserveParts → ℕ) (w : ℕ → ℕ)
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (runEndPartWeightedAt config anc windowEnd part w run : ℤ) =
      run.endAmount fun z _ =>
        if same : z.fork = fork then
          ((w ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) *
            part (cast (congrArg (BeaconState preset) same) z.state)
              (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) z.state) anc
                windowEnd) : ℕ) : ℤ)
        else 0 := by
  induction run with
  | nil => simp only [runEndPartWeightedAt, Run.endAmount, Nat.cast_zero]
  | snoc pre step ih =>
    simp only [runEndPartWeightedAt, Run.endAmount, Nat.cast_add, ih]
    congr 1
    cases step with
    | block => rfl
    | slot =>
      simp only [stepEndPartWeightedAt, Step.endAmount]
      split <;> split <;> simp_all

/-- **The weighted end parts are at most the weights over the run's offsets times a bound.**

Each slot step of the run that ends an epoch reads a part of at most `c`.

Each such end has its own offset below the run's epoch count, so the weights add at most once. -/
theorem runEndPartWeightedAt_le_sum_mul (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : BeaconState preset fork → ReserveParts → ℕ) (w : ℕ → ℕ) (c : ℕ)
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset fork) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        part z (pinEndGainLoss config z anc windowEnd) ≤ c) :
    runEndPartWeightedAt config anc windowEnd part w run ≤
      (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        w k) * c := by
  induction run with
  | nil => simp [runEndPartWeightedAt]
  | @snoc middle last pre step ih =>
    have before := ih fun z u computed member crossing =>
      bound z u computed (.earlier member step) crossing
    have fromStart := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have toLast := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    have one :
        stepEndPartWeightedAt config anc windowEnd part w (getCurrentEpoch x.state).toNat step ≤
        if getCurrentEpoch middle.state < getCurrentEpoch last.state then
          w ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) * c
        else 0 := by
      cases step with
      | block => simp [stepEndPartWeightedAt]
      | slot ok =>
        simp only [stepEndPartWeightedAt]
        split
        · rename_i same
          obtain ⟨f, st⟩ := middle
          dsimp only at same
          subst same
          split
          · rename_i crossing
            exact Nat.mul_le_mul_left _ (bound st last ok (.last pre (Step.slot ok)) crossing)
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    simp only [runEndPartWeightedAt]
    generalize hs : (getCurrentEpoch x.state).toNat = s at before one fromStart ⊢
    generalize hm : (getCurrentEpoch middle.state).toNat = m at before one fromStart toLast
    generalize hl : (getCurrentEpoch last.state).toNat = l at toLast ⊢
    split at one
    · rename_i crossing
      have more := UInt64.lt_iff_toNat_lt.mp crossing
      rw [hm, hl] at more
      have grow : (∑ k ∈ Finset.range (m - s), w k) * c + w (m - s) * c ≤
          (∑ k ∈ Finset.range (l - s), w k) * c := by
        rw [← Nat.add_mul, ← Finset.sum_range_succ]
        exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.mpr (Nat.succ_le_of_lt (Nat.sub_lt_sub_right fromStart more))))
      omega
    · have stay : (∑ k ∈ Finset.range (m - s), w k) * c ≤ (∑ k ∈ Finset.range (l - s), w k) * c :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.mpr (Nat.sub_le_sub_right toLast _)))
      omega

end PinBranchDrift

namespace PinJointRun

/-- A key's bridge events of three kinds on one branch, as one weight per update.

The admission and displacement events price the key at the pin's price less the update's.

The credits price it the other way round. -/
theorem events_eq (adm disp cred : BeaconState preset fork → Finset ValidatorIndex)
    (kA kD kC : ℤ) (price : ValidatorIndex → ℕ) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) :
    kA * PinJointKeys.eventSum adm (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updates v +
        kD * PinJointKeys.eventSum disp
          (fun x v => (price v : ℤ) - effectiveBalanceNat x v) updates v +
        kC * PinJointKeys.eventSum cred
          (fun x v => (effectiveBalanceNat x v : ℤ) - price v) updates v =
      (updates.map fun x => (-kA * PinJoint.bit (decide (v ∈ adm x)) -
        kD * PinJoint.bit (decide (v ∈ disp x)) + kC * PinJoint.bit (decide (v ∈ cred x))) *
          ((effectiveBalanceNat x v : ℤ) - price v)).sum := by
  have ite_bit : ∀ (b : Prop) [Decidable b] (f : ℤ),
      (if b then f else 0) = PinJoint.bit (decide b) * f := by
    intro b _ f
    by_cases hb : b <;> simp [PinJoint.bit, hb]
  induction updates with
  | nil => simp [PinJointKeys.eventSum]
  | cons x rest ih =>
    simp only [PinJointKeys.eventSum, List.map_cons, List.sum_cons, ite_bit] at ih ⊢
    rw [← ih]
    ring

/-- **A branch run's keys, weighed per end, are at most its weighted rise parts and falls.**

The bound also has each key's inflow `a`, at the positive part of its weight.

It has what a key loses apart, `lost`, at the negative part of its weight.

Without either it is the weighted kept rises and falls.

Each key `v` weighs its move at an end of offset `k` from the split by `c v k`.

A key with a nonzero weight there is a riser of the pin at the end's input, unslashed after it.

The weights are at most `αR k` on rises and `αF k` on falls. -/
theorem branchEnds_le {split last fin : BeaconState preset .pq} {windowEnd : Epoch}
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (U : Finset ValidatorIndex) (c : ValidatorIndex → ℕ → ℤ) (αR αF : ℕ → ℕ)
    (restPart : BeaconState preset .pq → ReserveParts → ℕ)
    (a lost : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (ends : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        (∀ V : Finset ValidatorIndex, (∀ v ∈ V, pinUpcomingAt z windowEnd v.toNat = true) →
          ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - a v ⟨.pq, z⟩ w) ≤
            restPart z (pinEndGainLoss config z fin windowEnd)) ∧
        (∀ C : Finset ValidatorIndex, (∀ v ∈ C, pinUpcomingAt z windowEnd v.toNat = true) →
          (∀ v ∈ C,
            ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
          ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - lost v ⟨.pq, z⟩ w) ≤
            (pinEndGainLoss config z fin windowEnd).falls) ∧
        ∀ v ∈ U, (c v (getCurrentEpoch z).toNat ≠ 0 →
          pinUpcomingAt z windowEnd v.toNat = true ∧
            ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) ∧
          c v (getCurrentEpoch z).toNat ≤
            αR ((getCurrentEpoch z).toNat - (getCurrentEpoch split).toNat) ∧
          -c v (getCurrentEpoch z).toNat ≤
            αF ((getCurrentEpoch z).toNat - (getCurrentEpoch split).toNat)) :
    run.endAmount (fun z w => ∑ v ∈ U,
        c v (getCurrentEpoch z.state).toNat * keyEndMove v.toNat z w) ≤
      ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart αR run +
        PinBranchDrift.runEndPartWeighted config fin windowEnd (·.falls) αF run : ℕ) : ℤ) +
        run.endAmount (fun z w => ∑ v ∈ U,
          max (c v (getCurrentEpoch z.state).toNat) 0 * (a v z w : ℤ)) +
        run.endAmount (fun z w => ∑ v ∈ U,
          max (-c v (getCurrentEpoch z.state).toNat) 0 * (lost v z w : ℤ)) := by
  -- The selected keys at an end: those with a nonzero weight there.
  let off := fun z : ForkedBeaconState preset =>
    (getCurrentEpoch z.state).toNat - (getCurrentEpoch split).toNat
  let ep := fun z : ForkedBeaconState preset => (getCurrentEpoch z.state).toNat
  let sel := fun (v : ValidatorIndex) (z : ForkedBeaconState preset) => decide (c v (ep z) ≠ 0)
  let part := fun (p : ReserveParts → ℕ) (z : ForkedBeaconState preset) =>
    if same : z.fork = .pq then
      p (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) z.state) fin windowEnd)
    else 0
  let partR := fun (z : ForkedBeaconState preset) =>
    if same : z.fork = .pq then
      restPart (cast (congrArg (BeaconState preset) same) z.state)
        (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) z.state) fin windowEnd)
    else 0
  -- The inflow part of each rise is at most the rise.
  let a' := fun v (z w : ForkedBeaconState preset) =>
    min (a v z w) (effectiveAt w v.toNat - effectiveAt z v.toNat)
  -- The part of each fall that is lost apart is at most the fall.
  let l' := fun v (z w : ForkedBeaconState preset) =>
    min (lost v z w) (effectiveAt z v.toNat - effectiveAt w v.toNat)
  have bound := run.endAmount_keys_le U sel sel (fun v z => c v (ep z)) (fun v z => -c v (ep z))
    a' (fun v z w => effectiveAt w v.toNat - effectiveAt z v.toNat - a' v z w)
    (fun v z w => effectiveAt z v.toNat - effectiveAt w v.toNat - l' v z w)
    (fun z => αR (off z)) (fun z => αF (off z)) partR (part (·.falls))
    (fun z w computed member crossing => by
      have zPq : z.fork = .pq := PinBranchDrift.eq_pq_of_le
        (fork_le_of_chainSteps (Run.contains_split run _ member).choose.chainSteps)
      obtain ⟨zf, zs⟩ := z
      dsimp only at zPq
      subst zPq
      obtain ⟨riseB, fallB, keys⟩ := ends zs w computed member crossing
      have selected : ∀ v ∈ U.filter (fun v => sel v ⟨.pq, zs⟩ = true),
          pinUpcomingAt zs windowEnd v.toNat = true ∧
            ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
        intro v member
        obtain ⟨inside, nonzero⟩ := Finset.mem_filter.mp member
        exact (keys v inside).1 (by simpa [sel] using nonzero)
      refine ⟨?_, ?_, fun v inside _ => (keys v inside).2.1, fun v inside out => ?_,
        fun v inside _ => (keys v inside).2.2, fun v inside out => ?_⟩
      · simp only [partR, ↓reduceDIte]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
          (riseB _ fun v member => (selected v member).1)
        simp only [a', effectiveAt, balanceAt]
        omega
      · simp only [part, ↓reduceDIte]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
          (fallB _ (fun v member => (selected v member).1) fun v member => (selected v member).2)
        simp only [l', effectiveAt, balanceAt]
        omega
      · have : c v (ep ⟨.pq, zs⟩) = 0 := by simpa [sel] using out
        simp [this]
      · have : c v (ep ⟨.pq, zs⟩) = 0 := by simpa [sel] using out
        simp [this])
  have lhs : (fun (z w : ForkedBeaconState preset) =>
        ∑ v ∈ U, c v (ep z) * keyEndMove v.toNat z w) = fun z w =>
      (∑ v ∈ U, (c v (ep z) * ((a' v z w + (effectiveAt w v.toNat -
        effectiveAt z v.toNat - a' v z w) : ℕ) : ℤ) + -c v (ep z) * ((effectiveAt z v.toNat -
          effectiveAt w v.toNat - l' v z w : ℕ) : ℤ))) +
        ∑ v ∈ U, -c v (ep z) * (l' v z w : ℤ) := by
    funext z w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have le : a' v z w ≤ effectiveAt w v.toNat - effectiveAt z v.toNat := Nat.min_le_right _ _
    have less : l' v z w ≤ effectiveAt z v.toNat - effectiveAt w v.toNat := Nat.min_le_right _ _
    rw [Nat.add_sub_cancel' le, Nat.cast_sub less]
    simp only [keyEndMove]
    ring
  have losses : run.endAmount (fun z w => ∑ v ∈ U, -c v (ep z) * (l' v z w : ℤ)) ≤
      run.endAmount (fun z w => ∑ v ∈ U, max (-c v (ep z)) 0 * (lost v z w : ℤ)) :=
    run.endAmount_mono_of_le _ _ fun z w => Finset.sum_le_sum fun k _ =>
      (Int.mul_le_mul_of_nonneg_right (le_max_left _ 0) (Int.natCast_nonneg _)).trans
        (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left _ _) (le_max_right _ _))
  have inflow : run.endAmount (fun z w => ∑ k ∈ U, max (c k (ep z)) 0 * (a' k z w : ℤ)) ≤
      run.endAmount (fun z w => ∑ k ∈ U, max (c k (ep z)) 0 * (a k z w : ℤ)) :=
    run.endAmount_mono_of_le _ _ fun z w => Finset.sum_le_sum fun k _ =>
      Int.mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left _ _) (le_max_right _ _)
  have rhs : run.endAmount (fun z _ => ((αR (off z) : ℕ) : ℤ) * (partR z : ℕ) +
      ((αF (off z) : ℕ) : ℤ) * (part (·.falls) z : ℕ)) =
      ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart αR run : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeighted config fin windowEnd (·.falls) αF run : ℕ) : ℤ) := by
    rw [PinBranchDrift.runEndPartWeightedAt_eq_endAmount,
      PinBranchDrift.runEndPartWeighted_eq_endAmount, ← Run.endAmount_add]
    congr 1
    funext z _
    simp only [part, partR]
    split <;> push_cast <;> ring
  rw [rhs] at bound
  rw [lhs, run.endAmount_add]
  push_cast at bound ⊢
  linarith

/-! ## The per-end weights of the joint producer, from the `PinJoint` tables -/

/-- Branch A's weight on rises at each of its ends: its drift weight, at most `2`. -/
def jointRiseA (_k : ℕ) : ℕ := 2

/-- Branch A's weight on falls at its end of offset `k`, when it crosses `n` ends.

With two ends the first is followed by A's update, which weighs `5`; otherwise `4`. -/
def jointFallA (n k : ℕ) : ℕ := if n = 2 ∧ k = 0 then 5 else 4

/-- Branch B's weight on rises at its end of offset `k`, when it crosses `m` ends.

An end followed by one of B's updates weighs `6`, the last end `3`. -/
def jointRiseB (m k : ℕ) : ℕ := if k + 1 < m then 6 else 3

/-- Branch B's weight on falls at its end of offset `k`, when it crosses `m` ends.

With three ends they weigh `5`, `3` and `2`; with two, `3` and `2`; with one, `2`. -/
def jointFallB (m k : ℕ) : ℕ := if k + 1 < m then (if m = 3 ∧ k = 0 then 5 else 3) else 2

/-- A's event weight at its update: admitted at `-2`, credited at `2`. -/
def eventA (read written credited : Bool) : ℤ :=
  -2 * PinJoint.bit (written && !read) + 2 * PinJoint.bit credited

/-- B's event weight at an update: admitted at `-1`, displaced at `-2`, credited at `3`. -/
def eventB (read written credited : Bool) : ℤ :=
  -PinJoint.bit (written && !read) - 2 * PinJoint.bit (read && !written && !credited) +
    3 * PinJoint.bit credited

/-- A key's weight on branch A at an end followed by A's update (`ends_depth4`). -/
theorem coefA_update (prev cur next voter credited : Bool) (voterCur : (!voter || cur) = true)
    (left : (!credited || (prev && !cur && !next)) = true) :
    -(5 : ℤ) ≤ PinJoint.weightA prev cur next voter + eventA prev cur credited ∧
      PinJoint.weightA prev cur next voter + eventA prev cur credited ≤ 2 := by
  have same : PinJoint.weightA prev cur next voter + eventA prev cur credited =
      PinJoint.endA4 prev cur next voter credited := by
    revert left; decide +revert
  obtain ⟨lo, hi, -⟩ := PinJoint.ends_depth4 prev cur next voter false false false credited false
    false (by revert voterCur left; decide +revert)
  rw [same]
  exact ⟨lo, hi⟩

/-- A key's weight on branch A at an end with no update after it (`ends_depth4`). -/
theorem coefA_last (prev cur next voter : Bool) (voterCur : (!voter || cur) = true) :
    -(4 : ℤ) ≤ PinJoint.weightA prev cur next voter ∧ PinJoint.weightA prev cur next voter ≤ 2 := by
  obtain ⟨-, -, lo, hi, -⟩ := PinJoint.ends_depth4 prev cur next voter false false false false
    false false (by revert voterCur; decide +revert)
  exact ⟨lo, hi⟩

/-- A key's weight on branch B at its last end (`ends_depth4`). -/
theorem coefB_last (other counted : Bool) :
    -(2 : ℤ) ≤ PinJoint.weightB other counted ∧ PinJoint.weightB other counted ≤ 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, lo, hi⟩ := PinJoint.ends_depth4 false false false false false
    counted false false false false (by decide +revert)
  cases other
  · exact ⟨lo, hi⟩
  · revert lo hi; decide +revert

/-- A key's weight on branch B at an end followed by one update of B (`ends_depth3`).

The update reads `read` and writes `written`.

A counted quorum voter outside the call's voters is in one of them. -/
theorem coefB_one (read written other credited : Bool)
    (otherIn : (!other || (written || read)) = true)
    (left : (!credited || (read && !written)) = true) :
    -(3 : ℤ) ≤ PinJoint.weightB other written + eventB read written credited ∧
      PinJoint.weightB other written + eventB read written credited ≤ 6 := by
  have same : PinJoint.weightB other written + eventB read written credited =
      PinJoint.endB3 read written other credited := by
    revert left; decide +revert
  obtain ⟨lo, hi, -⟩ := PinJoint.ends_depth3 false read false false written other credited
    (by revert otherIn left; decide +revert)
  rw [same]
  exact ⟨lo, hi⟩

/-- A key's weight on branch B at the first of three ends, followed by both of B's updates.

The first update reads `prev` and writes `atB` (`ends_depth4`).

The second reads `atB` and writes `counted`. -/
theorem coefB_first (prev atB counted other credited credited' : Bool)
    (otherIn : (!other || (counted || atB)) = true)
    (left : (!credited || (prev && !atB && !counted)) = true)
    (left' : (!credited' || (atB && !counted)) = true) :
    -(5 : ℤ) ≤ PinJoint.weightB other counted + eventB prev atB credited +
        eventB atB counted credited' ∧
      PinJoint.weightB other counted + eventB prev atB credited +
        eventB atB counted credited' ≤ 6 := by
  have same : PinJoint.weightB other counted + eventB prev atB credited +
      eventB atB counted credited' =
      PinJoint.endB4First prev atB counted other credited credited' := by
    revert left left'; decide +revert
  obtain ⟨-, -, -, -, lo, hi, -⟩ := PinJoint.ends_depth4 prev false false false atB counted other
    false credited credited' (by
      revert otherIn left left'; decide +revert)
  rw [same]
  exact ⟨lo, hi⟩

/-- A key's weight on branch B at the second of three ends, before B's second update.

The weights are those of `ends_depth4`. -/
theorem coefB_second (atB counted other credited' : Bool)
    (otherIn : (!other || (counted || atB)) = true)
    (left' : (!credited' || (atB && !counted)) = true) :
    -(3 : ℤ) ≤ PinJoint.weightB other counted + eventB atB counted credited' ∧
      PinJoint.weightB other counted + eventB atB counted credited' ≤ 6 := by
  have same : PinJoint.weightB other counted + eventB atB counted credited' =
      PinJoint.endB4Second atB counted other credited' := by
    revert left'; decide +revert
  obtain ⟨-, -, -, -, -, -, lo, hi, -⟩ := PinJoint.ends_depth4 false false false false atB
    counted other false false credited' (by
      revert otherIn left'; decide +revert)
  rw [same]
  exact ⟨lo, hi⟩

/-! ## The uplift's weight per key, from the `PinJoint` tables

A key's uplift `u` enters its readings with the negated sum of its weights. -/

/-- At depth 4 with the counted state after the call, a cohort key weighs at most `8`.

This is `cohort_coefficients` on reached memberships. -/
theorem uplift_depth4 (prev cur voter atB counted other credA credB credB' : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur)) = true)
    (otherIn : (!other || (!voter && (counted || atB))) = true)
    (leftB : (!credB || (prev && !atB && !counted)) = true)
    (leftB' : (!credB' || (atB && !counted)) = true) :
    -(PinJoint.weightA prev cur false voter + eventA prev cur credA +
        (PinJoint.weightB other counted + eventB prev atB credB + eventB atB counted credB')) ≤
      8 := by
  have same : -(PinJoint.weightA prev cur false voter + eventA prev cur credA +
      (PinJoint.weightB other counted + eventB prev atB credB + eventB atB counted credB')) =
      PinJoint.uplift4 prev cur false voter atB counted other credA credB credB' := by
    revert leftA leftB leftB'; decide +revert
  rw [same]
  exact PinJoint.cohort_coefficients.1 prev cur voter atB counted other credA credB credB'
    (by revert voterCur leftA otherIn leftB leftB'; decide +revert)

/-- At depth 4 with the counted state in the call's epoch, a cohort key weighs at most `8`.

This is `coefficients_same` on reached memberships. -/
theorem uplift_depth4_same (prev cur voter counted other credA credB : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur)) = true)
    (otherIn : (!other || (!voter && (counted || prev))) = true)
    (leftB : (!credB || (prev && !counted)) = true) :
    -(PinJoint.weightA prev cur false voter + eventA prev cur credA +
        (PinJoint.weightB other counted + eventB prev counted credB)) ≤ 8 := by
  have same : -(PinJoint.weightA prev cur false voter + eventA prev cur credA +
      (PinJoint.weightB other counted + eventB prev counted credB)) =
      PinJoint.upliftSame4 prev cur false voter counted other credA credB := by
    revert leftA leftB; decide +revert
  rw [same]
  exact (PinJoint.coefficients_same.1 prev cur false voter counted other credA credB
    (by revert voterCur leftA otherIn leftB; decide +revert)).2.2

/-- At depth 3 with the counted state after the call, a cohort key weighs at most `6`.

This is `cohort_coefficients` on reached memberships. -/
theorem uplift_depth3 (prev cur voter counted other credB : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || cur))) = true)
    (leftB : (!credB || (cur && !counted)) = true) :
    -(PinJoint.weightA prev cur false voter +
        (PinJoint.weightB other counted + eventB cur counted credB)) ≤ 6 := by
  have same : -(PinJoint.weightA prev cur false voter +
      (PinJoint.weightB other counted + eventB cur counted credB)) =
      PinJoint.uplift3 prev cur false voter counted other credB := by
    revert leftB; decide +revert
  rw [same]
  exact PinJoint.cohort_coefficients.2.1 prev cur voter counted other credB
    (by revert voterCur otherIn leftB; decide +revert)

/-- With no update on either branch, a cohort key weighs at most `5`.

It is outside the call's next core, so its drift weight on A is at least `-3`. -/
theorem uplift_no_update (prev cur voter other counted : Bool)
    (voterCur : (!voter || cur) = true) :
    -(PinJoint.weightA prev cur false voter + PinJoint.weightB other counted) ≤ 5 := by
  revert voterCur; decide +revert

/-! ## A branch's run and its readings -/

/-- **A branch's witness run, on which each update reads its key's split balance moved.**

The run is the ledger's run to `mid`, then on to the last state.

An update of epoch `E` reads each key moved by the run's ends before `E + 1`. -/
theorem branch_witness (pq : .pq ≤ fork) {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)}
    (branch : PinBranchUpdates config checks pq split last updates) :
    ∃ run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩, ∀ x ∈ updates, ∀ i,
      (balanceAt x i : ℤ) - balanceAt split i = run.endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1 then
          keyEndMove i z w
        else 0 := by
  obtain ⟨mid, toMid, churn, ledger, ⟨toLast⟩, _⟩ := branch
  refine ⟨toMid.append toLast, fun x member i => ?_⟩
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨m, input, epochM, -⟩ := ledger.onRun j h
  obtain ⟨slotRun, next, computed, contains, rest⟩ := input
  have lifted : Run.UpdateAt (toMid.append toLast) m updates[j] :=
    ⟨slotRun, next, computed, (Run.contains_append toMid toLast _).mpr (.inl contains), rest⟩
  obtain ⟨after, step, moved⟩ := lifted.balanceAt_sub_eq_endAmount pq
  have afterEpoch := lifted.after_epoch step
  rw [moved i, afterEpoch, epochM]

/-- **One key on one branch: its drift and bridge events, as its weighted moves at the ends.**

The key's drift weighs `w` against its price at the branch's last state.

Its admissions and displacements weigh `kA` and `kD`, and its credits `kC`, at each update.

The run's ends before the last state's epoch carry the drift weight.

Those before an update's epoch plus one carry its event weight. -/
theorem branchKey_eq {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork))
    (read : ∀ x ∈ updates, ∀ i, (balanceAt x i : ℤ) - balanceAt split i =
      run.endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch x).toNat + 1 then
          keyEndMove i z w
        else 0)
    (adm disp cred : BeaconState preset fork → Finset ValidatorIndex) (w kA kD kC : ℤ)
    (v : ValidatorIndex) (u : ℕ) :
    let p := balanceAt split v.toNat + u
    let ev := fun x => -kA * PinJoint.bit (decide (v ∈ adm x)) -
      kD * PinJoint.bit (decide (v ∈ disp x)) + kC * PinJoint.bit (decide (v ∈ cred x))
    w * ((balanceAt last v.toNat : ℤ) - p) +
        (kA * PinJointKeys.eventSum adm
          (fun x v => ((balanceAt split v.toNat + u : ℕ) : ℤ) - effectiveBalanceNat x v)
          updates v +
        kD * PinJointKeys.eventSum disp
          (fun x v => ((balanceAt split v.toNat + u : ℕ) : ℤ) - effectiveBalanceNat x v)
          updates v +
        kC * PinJointKeys.eventSum cred
          (fun x v => (effectiveBalanceNat x v : ℤ) - ((balanceAt split v.toNat + u : ℕ) : ℤ))
          updates v) =
      run.endAmount (fun z z' =>
        ((if (getCurrentEpoch z.state).toNat < (getCurrentEpoch last).toNat then w else 0) +
          (updates.map fun x => if (getCurrentEpoch z.state).toNat <
            (getCurrentEpoch x).toNat + 1 then ev x else 0).sum) *
          keyEndMove v.toNat z z') - (w + (updates.map ev).sum) * u := by
  intro p ev
  have events := events_eq adm disp cred kA kD kC (fun v => balanceAt split v.toNat + u)
    updates v
  rw [events]
  have lastRead : (balanceAt last v.toNat : ℤ) - balanceAt split v.toNat =
      run.endAmount fun z z' =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch last).toNat then
          keyEndMove v.toNat z z'
        else 0 := by
    rw [run.endAmount_ite_lt_of_le _ _ le_rfl]
    exact run.effectiveAt_sub_eq_endAmount pq v.toNat
  have eq := PinJointKeys.branch_eq run v.toNat (balanceAt split v.toNat) u
    (balanceAt last v.toNat) (getCurrentEpoch last).toNat w lastRead updates
    (fun x => (getCurrentEpoch x).toNat + 1) ev (fun x member => read x member v.toNat)
  have inputs : (updates.map fun x => ev x * ((effectiveBalanceNat x v : ℤ) -
      ((balanceAt split v.toNat + u : ℕ) : ℤ))).sum =
      (updates.map fun x => ev x * ((balanceAt x v.toNat : ℤ) -
        (balanceAt split v.toNat + u))).sum := by
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [effectiveBalanceNat_eq_balanceAt]
    push_cast
    ring
  rw [inputs, ← eq]
  simp only [p]
  push_cast
  ring

/-! ## Risers and clean keys on a branch run -/

/-- A key of a core that a branch state holds is a riser of the pin at `z`.

The core's epoch is from `z`'s to the window's end.

Activity up to the window's end is the split's on every state of the branch. -/
theorem riser_of_core {g : ForkedBeaconState preset} {split z X : BeaconState preset .pq}
    {windowEnd t : Epoch} (genesis : Genesis config checks g) (window : RingWindow preset)
    (toSplit : Run config checks g ⟨.pq, split⟩)
    (toZ : Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩) (toX : Run config checks ⟨.pq, split⟩ ⟨.pq, X⟩)
    (fixedS : windowEnd ≤ activityFixedEpoch split) (low : getCurrentEpoch z ≤ t)
    (high : t ≤ windowEnd) (reach : (getCurrentEpoch z).toNat + 1 ≤ windowEnd.toNat)
    {v : ValidatorIndex} (member : v ∈ coreSetAt X (Nat.le_refl _) t) :
    pinUpcomingAt z windowEnd v.toNat = true := by
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wf : AttestingSetsWellFormed X :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom (toSplit.append toX) genesisBefore
  have act := PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) wf member
  have fixedT : t ≤ activityFixedEpoch split := UInt64.le_trans high fixedS
  rw [activeKept_of_chainSteps_of_pq toX.chainSteps (show Fork.izar ≤ Fork.pq by decide) t
      fixedT v.toNat,
    ← activeKept_of_chainSteps_of_pq toZ.chainSteps (show Fork.izar ≤ Fork.pq by decide) t
      fixedT v.toNat] at act
  exact PinBranchDrift.pinUpcomingAt_of_active_between act low high reach

/-- A key unslashed at the end of a run is unslashed at its start. -/
theorem clean_before {x y : ForkedBeaconState preset} (run : Run config checks x y) {i : ℕ}
    (clean : (slashedFlagAt y.state i).getD false = false) :
    ((x.state.validators.data[i]?).map (·.slashed)).getD false = false := by
  cases found : x.state.validators.data[i]? with
  | none => rfl
  | some a =>
    have flat := PinDrift.Internal.unslashed_of_run run found fun w read => by
      simpa [slashedFlagAt, read] using clean
    simp [flat]

/-- A run's end amounts depend only on the amounts read from its first epoch on. -/
theorem endAmount_congr_of_ge (f f' : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (same : ∀ z w, getCurrentEpoch x.state ≤ getCurrentEpoch z.state → f z w = f' z w) :
    run.endAmount f = run.endAmount f' := by
  induction run with
  | nil => simp only [Run.endAmount]
  | @snoc middle last pre step ih =>
    have le := currentEpoch_le_of_chainSteps pre.chainSteps
    simp only [Run.endAmount, ih]
    congr 1
    cases step with
    | block => rfl
    | slot => simp only [Step.endAmount, same middle last le]

/-! ## Branch A at its ends -/

/-- A key's coefficient on one branch at an end of epoch `e`.

It carries the drift weight `w` before epoch `L`.

It carries each update's event weight `ev` up to that update's own end. -/
def branchCoef (L : ℕ) (w : ℤ) (updates : List (BeaconState preset fork))
    (ev : BeaconState preset fork → ℤ) (e : ℕ) : ℤ :=
  (if e < L then w else 0) +
    (updates.map fun x => if e < (getCurrentEpoch x).toNat + 1 then ev x else 0).sum

/-- A's event weight of a key at one of A's updates, as `branchKey_eq` reads it. -/
def evA (pq : .pq ≤ fork) (v : ValidatorIndex) (x : BeaconState preset fork) : ℤ :=
  -2 * PinJoint.bit (decide (v ∈ updateWritten config pq x \ updateRead pq x)) -
    0 * PinJoint.bit (decide (v ∈ updateDisplaced config pq x)) +
    2 * PinJoint.bit (decide (v ∈ PinJointKeys.creditedAt pq x))

/-- A's drift weight of a key at the call's state. -/
def wA (pq : .pq ≤ fork) (pulled : BeaconState preset fork) (voters : Finset ValidatorIndex)
    (v : ValidatorIndex) : ℤ :=
  PinJoint.weightA (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
    (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))

/-- A key outside every core of the call and outside the voters weighs nothing on A. -/
private theorem wA_eq_zero {pq : .pq ≤ fork} {pulled : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {v : ValidatorIndex}
    (out : v ∉ heldCoreSets pulled pq ∪ voters) : wA pq pulled voters v = 0 := by
  simp only [heldCoreSets, Finset.mem_union, not_or] at out
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := out
  simp [wA, a, b, c, d, PinJoint.weightA, PinJoint.bit]

/-- **Branch A: the keys' weighted moves at its ends are at most its weighted rises and falls.**

The rises are the residual parts `restPart`, and the bound adds each key's weighted inflow.

It adds each key's weighted part of a fall that `lost` takes apart.

A crosses the ends from the split's epoch to the call's.

With two ends, the first is followed by A's one update.

It reads the call's previous core and writes its current one. -/
theorem branchA_ends {g : ForkedBeaconState preset} {split pulled fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (toG : Run config checks g ⟨.pq, split⟩)
    (fixedS : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (U voters : Finset ValidatorIndex) (pq : .pq ≤ Fork.pq)
    (restPart : BeaconState preset .pq → ReserveParts → ℕ)
    (a lost : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (rise : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      runA.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - a v ⟨.pq, z⟩ w) ≤
          restPart z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)))
    (fall : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      runA.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - lost v ⟨.pq, z⟩ w) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (updates : List (BeaconState preset .pq))
    (shape : (updates = [] ∧
        (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 1) ∨
      ∃ a0, updates = [a0] ∧
        (getCurrentEpoch pulled).toNat = (getCurrentEpoch split).toNat + 2 ∧
        (getCurrentEpoch a0).toNat = (getCurrentEpoch split).toNat ∧
        updateRead pq a0 = coreSetAt pulled pq (getPreviousEpoch pulled) ∧
        updateWritten config pq a0 = coreSetAt pulled pq (getCurrentEpoch pulled) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq a0, v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
          v ∉ coreSetAt pulled pq (getCurrentEpoch pulled + 1))
    (clean : ∀ v ∈ heldCoreSets pulled pq, (slashedFlagAt pulled v.toNat).getD false = false) :
    runA.endAmount (fun z z' => ∑ v ∈ U,
        branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updates
          (evA (config := config) pq v) (getCurrentEpoch z.state).toNat *
        keyEndMove v.toNat z z') ≤
      ((PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1) restPart
          jointRiseA runA +
        PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
          (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA :
          ℕ) : ℤ) +
        runA.endAmount (fun z z' => ∑ v ∈ U, max (branchCoef (getCurrentEpoch pulled).toNat
          (wA pq pulled voters v) updates (evA (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)) +
        runA.endAmount (fun z z' => ∑ v ∈ U, max (-branchCoef (getCurrentEpoch pulled).toNat
          (wA pq pulled voters v) updates (evA (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)) := by
  set c0 := (getCurrentEpoch split).toNat with hc0
  set P := (getCurrentEpoch pulled).toNat with hP
  have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have WNat : (getCurrentEpoch pulled + 1).toNat = P + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have prevNat := getPreviousEpoch_toNat pulled
  -- The keys with a weight: the call's cores and voters, and A's event keys within them.
  have voterHeld : ∀ v ∈ voters, v ∈ heldCoreSets pulled pq := fun v member => by
    simp only [heldCoreSets, Finset.mem_union]
    exact .inl (.inr (voting member))
  refine branchEnds_le runA U _ _ _ restPart a lost fun z w computed member crossing => ?_
  have riseEnd := rise z w computed member crossing
  have fallEnd := fall z w computed member crossing
  obtain ⟨pre, post, -⟩ := Run.contains_split runA (Step.slot computed) member
  have wPq : w.fork = .pq := PinBranchDrift.eq_pq_of_le
    (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  obtain ⟨wf, ws⟩ := w
  dsimp only at wPq
  subst wPq
  have toW := pre.snoc (Step.slot computed)
  have before : getCurrentEpoch z < getCurrentEpoch pulled :=
    UInt64.lt_of_lt_of_le crossing (currentEpoch_le_of_chainSteps post.chainSteps)
  have eLt := UInt64.lt_iff_toNat_lt.mp before
  have eGe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  dsimp only at eGe
  refine ⟨riseEnd, fallEnd, fun v _ => ?_⟩
  set k := (getCurrentEpoch z).toNat - c0 with hk
  have kc : (getCurrentEpoch z).toNat = k + c0 := by omega
  rw [kc]
  -- Support: a key with a weight is in a core of the call, or a voter.
  have support : v ∈ heldCoreSets pulled pq →
      pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true ∧
        ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro held
    refine ⟨?_, clean_before post (clean v held)⟩
    simp only [heldCoreSets, Finset.mem_union] at held
    have reach : (getCurrentEpoch z).toNat + 1 ≤ (getCurrentEpoch pulled + 1).toNat := by
      rw [WNat]; omega
    rcases held with (a | b) | c
    · exact riser_of_core genesis window toG pre runA fixedS
        (UInt64.le_iff_toNat_le.mpr (by rw [prevNat]; omega))
        (UInt64.le_iff_toNat_le.mpr (by rw [prevNat, WNat]; omega)) reach a
    · exact riser_of_core genesis window toG pre runA fixedS
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (UInt64.le_iff_toNat_le.mpr (by rw [WNat]; omega)) reach b
    · exact riser_of_core genesis window toG pre runA fixedS
        (UInt64.le_iff_toNat_le.mpr (by rw [WNat]; omega)) (UInt64.le_refl _) reach c
  have voterCur : (!decide (v ∈ voters) ||
      decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled))) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  rcases shape with ⟨rfl, short⟩ | ⟨a0, rfl, two, epochA, readEq, writtenEq, credited⟩
  · -- No update: A's drift weight alone, at its one end.
    have value : branchCoef (preset := preset) P (wA pq pulled voters v) []
        (evA (config := config) pq v) (k + c0) =
        wA pq pulled voters v := by
      simp [branchCoef, show k + c0 < P by omega]
    simp only [value]
    have bounds := coefA_last (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
      (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
      voterCur
    refine ⟨fun nonzero => support ?_, bounds.2, ?_⟩
    · by_contra out
      exact nonzero (wA_eq_zero fun m => out (by
        rcases Finset.mem_union.mp m with h | h
        · exact h
        · exact voterHeld v h))
    · have : jointFallA (P - c0) k = 4 := by simp [jointFallA]; omega
      rw [this]; push_cast; unfold wA; linarith [bounds.1]
  · -- One update, at the split's epoch: the first end carries its event weight too.
    have creditRead : ∀ v ∈ PinJointKeys.creditedAt pq a0,
        v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) := fun v member => by
      rw [← readEq]; exact (Finset.mem_filter.mp member).1
    have evEq : evA (config := config) pq v a0 =
        eventA (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
          (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
          (decide (v ∈ PinJointKeys.creditedAt pq a0)) := by
      simp only [evA, eventA, readEq, writtenEq, Finset.mem_sdiff, Bool.decide_and, decide_not]
      ring
    have leftFacts : (!decide (v ∈ PinJointKeys.creditedAt pq a0) ||
        (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)) &&
          !decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)) &&
          !decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1)))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq a0
      · simp [h, creditRead v h, (credited v h).1, (credited v h).2]
      · simp [h]
    -- A key with an event is in the call's previous or current core.
    have eventHeld : evA (config := config) pq v a0 ≠ 0 → v ∈ heldCoreSets pulled pq := by
      intro nonzero
      by_contra out
      simp only [heldCoreSets, Finset.mem_union, not_or] at out
      obtain ⟨⟨a, b⟩, -⟩ := out
      apply nonzero
      have notCredit : v ∉ PinJointKeys.creditedAt pq a0 := fun h => a (creditRead v h)
      simp [evEq, eventA, a, b, notCredit, PinJoint.bit]
    by_cases first : k = 0
    · have value : branchCoef P (wA pq pulled voters v) [a0] (evA (config := config) pq v)
          (k + c0) = wA pq pulled voters v + evA (config := config) pq v a0 := by
        simp [branchCoef, show k + c0 < P by omega, show k + c0 < (getCurrentEpoch a0).toNat + 1
          by omega]
      simp only [value]
      have bounds := coefA_update (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
        (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
        (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
        (decide (v ∈ PinJointKeys.creditedAt pq a0)) voterCur leftFacts
      refine ⟨fun nonzero => support ?_, ?_, ?_⟩
      · by_cases w0 : wA pq pulled voters v = 0
        · exact eventHeld (by rw [w0] at nonzero; simpa using nonzero)
        · by_contra out
          exact w0 (wA_eq_zero fun m => out (by
            rcases Finset.mem_union.mp m with h | h
            · exact h
            · exact voterHeld v h))
      · rw [evEq]; exact bounds.2
      · have : jointFallA (P - c0) k = 5 := by simp [jointFallA, first]; omega
        rw [this, evEq]; push_cast; unfold wA; linarith [bounds.1]
    · have value : branchCoef P (wA pq pulled voters v) [a0] (evA (config := config) pq v)
          (k + c0) = wA pq pulled voters v := by
        simp [branchCoef, show k + c0 < P by omega,
          show ¬ k + c0 < (getCurrentEpoch a0).toNat + 1 by omega]
      simp only [value]
      have bounds := coefA_last (decide (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)))
        (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)))
        (decide (v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) (decide (v ∈ voters))
        voterCur
      refine ⟨fun nonzero => support ?_, bounds.2, ?_⟩
      · by_contra out
        exact nonzero (wA_eq_zero fun m => out (by
          rcases Finset.mem_union.mp m with h | h
          · exact h
          · exact voterHeld v h))
      · have : jointFallA (P - c0) k = 4 := by simp [jointFallA, first]
        rw [this]; push_cast; unfold wA; linarith [bounds.1]

/-! ## Branch B at its ends -/

/-- B's event weight of a key at one of B's updates, as `branchKey_eq` reads it. -/
def evB (pq : .pq ≤ fork) (v : ValidatorIndex) (x : BeaconState preset fork) : ℤ :=
  -1 * PinJoint.bit (decide (v ∈ updateWritten config pq x \ updateRead pq x)) -
    2 * PinJoint.bit (decide (v ∈ updateDisplaced config pq x)) +
    3 * PinJoint.bit (decide (v ∈ PinJointKeys.creditedAt pq x))

/-- B's drift weight of a key at the counted state. -/
def wB (pq : .pq ≤ fork) (counted : BeaconState preset fork) (voters : Finset ValidatorIndex)
    (v : ValidatorIndex) : ℤ :=
  PinJoint.weightB (decide (v ∈ quorumVoters counted \ voters))
    (decide (v ∈ coreSetAt counted pq (getCurrentEpoch counted)))

/-- B's event weight at an update that reads `read` and writes `written`, in `eventB`'s bits. -/
private theorem evB_eq {pq : .pq ≤ fork} {x : BeaconState preset fork} {v : ValidatorIndex}
    {read written : Finset ValidatorIndex} (readEq : updateRead pq x = read)
    (writtenEq : updateWritten config pq x = written) :
    evB (config := config) pq v x = eventB (decide (v ∈ read)) (decide (v ∈ written))
      (decide (v ∈ PinJointKeys.creditedAt pq x)) := by
  have credit : decide (v ∈ PinJointKeys.creditedAt pq x) =
      (decide (v ∈ read) && leftCandidates x (getCurrentEpoch x + 2) v) := by
    simp only [PinJointKeys.creditedAt, Finset.mem_filter, readEq, Bool.decide_and]
    cases leftCandidates x (getCurrentEpoch x + 2) v <;> simp
  have displaced : decide (v ∈ updateDisplaced config pq x) =
      (decide (v ∈ read) && !decide (v ∈ written) &&
        !leftCandidates x (getCurrentEpoch x + 2) v) := by
    simp only [updateDisplaced, Finset.mem_filter, readEq, writtenEq, Bool.decide_and,
      decide_not]
    cases leftCandidates x (getCurrentEpoch x + 2) v <;> simp
  simp only [evB, eventB, readEq, writtenEq, Finset.mem_sdiff, Bool.decide_and, decide_not,
    displaced, credit]
  cases decide (v ∈ read) <;> cases decide (v ∈ written) <;>
    cases leftCandidates x (getCurrentEpoch x + 2) v <;> simp [PinJoint.bit]

/-- A quorum voter of a state is unslashed there. -/
private theorem quorumVoters_clean {state : BeaconState preset fork} {v : ValidatorIndex}
    (member : v ∈ quorumVoters state) : (slashedFlagAt state v.toNat).getD false = false := by
  have flag := (Finset.mem_filter.mp member).2
  cases found : state.validators.data[v.toNat]? with
  | none => simp [found] at flag
  | some w => simpa [slashedFlagAt, found] using flag

/-- A key outside the counted current core and the counted quorum weighs nothing on B. -/
private theorem wB_eq_zero {pq : .pq ≤ fork} {counted : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {v : ValidatorIndex}
    (out : v ∉ (quorumVoters counted \ voters) ∪ coreSetAt counted pq (getCurrentEpoch counted)) :
    wB pq counted voters v = 0 := by
  simp only [Finset.mem_union, not_or] at out
  obtain ⟨a, b⟩ := out
  simp only [wB, PinJoint.weightB, PinJoint.bit]
  simp [a, b]

/-- A key outside an update's read and written cores has no event there. -/
private theorem evB_eq_zero {pq : .pq ≤ fork} {x : BeaconState preset fork} {v : ValidatorIndex}
    (out : v ∉ updateRead pq x ∪ updateWritten config pq x) :
    evB (config := config) pq v x = 0 := by
  simp only [Finset.mem_union, not_or] at out
  obtain ⟨a, b⟩ := out
  have notDisp : v ∉ updateDisplaced config pq x := fun h => a (Finset.mem_filter.mp h).1
  have notCred : v ∉ PinJointKeys.creditedAt pq x := fun h => a (Finset.mem_filter.mp h).1
  simp [evB, Finset.mem_sdiff, b, notDisp, notCred, PinJoint.bit]

/-- **Branch B: the keys' weighted moves at its ends are at most its weighted rises and falls.**

The rises are the residual parts `restPart`, and the bound adds each key's weighted inflow.

It adds each key's weighted part of a fall that `lost` takes apart.

B crosses the ends from the split's epoch to the counted state's.

Each end but the last is followed by one of B's updates, which carry their event weights. -/
theorem branchB_ends {g : ForkedBeaconState preset}
    {split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (toG : Run config checks g ⟨.pq, split⟩)
    (fixedS : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (U voters : Finset ValidatorIndex) (pq : .pq ≤ Fork.pq)
    (restPart : BeaconState preset .pq → ReserveParts → ℕ)
    (a lost : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (rise : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      runB.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - a v ⟨.pq, z⟩ w) ≤
          restPart z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)))
    (fall : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      runB.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - lost v ⟨.pq, z⟩ w) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls)
    (updates : List (BeaconState preset .pq))
    (shape : (updates = [] ∧
        (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 1) ∨
      (∃ b0, updates = [b0] ∧
        (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 2 ∧
        (getCurrentEpoch b0).toNat = (getCurrentEpoch split).toNat ∧
        updateRead pq b0 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateWritten config pq b0 = coreSetAt counted pq (getCurrentEpoch counted) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq b0, v ∉ coreSetAt counted pq (getCurrentEpoch counted)) ∨
      ∃ b0 b1, updates = [b0, b1] ∧
        (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 3 ∧
        (getCurrentEpoch b0).toNat = (getCurrentEpoch split).toNat ∧
        (getCurrentEpoch b1).toNat = (getCurrentEpoch split).toNat + 1 ∧
        updateRead pq b0 = coreSetAt split pq (getCurrentEpoch split + 1) ∧
        updateWritten config pq b0 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateRead pq b1 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateWritten config pq b1 = coreSetAt counted pq (getCurrentEpoch counted) ∧
        (∀ v ∈ PinJointKeys.creditedAt pq b0,
          v ∉ coreSetAt counted pq (getPreviousEpoch counted) ∧
            v ∉ coreSetAt counted pq (getCurrentEpoch counted)) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq b1, v ∉ coreSetAt counted pq (getCurrentEpoch counted))
    (clean : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) :
    runB.endAmount (fun z z' => ∑ v ∈ U,
        branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updates
          (evB (config := config) pq v) (getCurrentEpoch z.state).toNat *
        keyEndMove v.toNat z z') ≤
      ((PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1) restPart
          (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
        PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
          (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB :
          ℕ) : ℤ) +
        runB.endAmount (fun z z' => ∑ v ∈ U, max (branchCoef (getCurrentEpoch counted).toNat
          (wB pq counted voters v) updates (evB (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)) +
        runB.endAmount (fun z z' => ∑ v ∈ U, max (-branchCoef (getCurrentEpoch counted).toNat
          (wB pq counted voters v) updates (evB (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)) := by
  set c0 := (getCurrentEpoch split).toNat with hc0
  set P := (getCurrentEpoch pulled).toNat with hP
  set Q := (getCurrentEpoch counted).toNat with hQ
  have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
  have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have WNat : (getCurrentEpoch pulled + 1).toNat = P + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have KNat : (getCurrentEpoch split + 1).toNat = c0 + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have prevNat := getPreviousEpoch_toNat counted
  set prevC := coreSetAt counted pq (getPreviousEpoch counted) with hprevC
  set Cc := coreSetAt counted pq (getCurrentEpoch counted) with hCc
  set K := coreSetAt split pq (getCurrentEpoch split + 1) with hK
  set O := quorumVoters counted \ voters with hO
  have otherIn : ∀ v ∈ O, v ∈ Cc ∨ v ∈ prevC := fun v member => by
    have := quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp member).1
    simpa [Finset.mem_union] using this
  refine branchEnds_le runB U _ _ _ restPart a lost fun z w computed member crossing => ?_
  have riseEnd := rise z w computed member crossing
  have fallEnd := fall z w computed member crossing
  obtain ⟨pre, post, -⟩ := Run.contains_split runB (Step.slot computed) member
  have wPq : w.fork = .pq := PinBranchDrift.eq_pq_of_le
    (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  obtain ⟨wf, ws⟩ := w
  dsimp only at wPq
  subst wPq
  have before : getCurrentEpoch z < getCurrentEpoch counted :=
    UInt64.lt_of_lt_of_le crossing (currentEpoch_le_of_chainSteps post.chainSteps)
  have eLt := UInt64.lt_iff_toNat_lt.mp before
  have eGe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  dsimp only at eGe
  refine ⟨riseEnd, fallEnd, fun v _ => ?_⟩
  set k := (getCurrentEpoch z).toNat - c0 with hk
  have kc : (getCurrentEpoch z).toNat = k + c0 := by omega
  rw [kc]
  have reach : (getCurrentEpoch z).toNat + 1 ≤ (getCurrentEpoch pulled + 1).toNat := by
    rw [WNat]; omega
  -- Support: the counted cores of `Q - 1` and `Q`, the counted quorum, and at the first end `K`.
  have cleanAt : ∀ v : ValidatorIndex, (slashedFlagAt counted v.toNat).getD false = false →
      ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false :=
    fun v flag => clean_before post flag
  have heldC : ∀ v ∈ prevC ∪ Cc, v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq := by
    intro v member
    simp only [heldCoreSets, Finset.mem_union] at member ⊢
    rcases member with a | a
    · exact .inr (.inl (.inl a))
    · exact .inr (.inl (.inr a))
  have supportC : v ∈ prevC ∪ Cc →
      pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true ∧
        ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro member
    refine ⟨?_, cleanAt v (clean v (heldC v member))⟩
    rcases Finset.mem_union.mp member with a | a
    · exact riser_of_core genesis window toG pre runB fixedS
        (UInt64.le_iff_toNat_le.mpr (by rw [prevNat]; omega))
        (UInt64.le_iff_toNat_le.mpr (by rw [prevNat, WNat]; omega)) reach a
    · exact riser_of_core genesis window toG pre runB fixedS
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (UInt64.le_iff_toNat_le.mpr (by rw [WNat]; omega)) reach a
  have supportO : v ∈ O →
      pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true ∧
        ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro member
    refine ⟨(supportC ?_).1, cleanAt v (quorumVoters_clean (Finset.mem_sdiff.mp member).1)⟩
    rcases otherIn v member with a | a
    · exact Finset.mem_union_right _ a
    · exact Finset.mem_union_left _ a
  have supportK : k = 0 → v ∈ K →
      pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true ∧
        ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro first member
    refine ⟨riser_of_core genesis window toG pre .nil fixedS
      (UInt64.le_iff_toNat_le.mpr (by rw [KNat]; omega))
      (UInt64.le_iff_toNat_le.mpr (by rw [KNat, WNat]; omega)) reach member,
      cleanAt v (clean v ?_)⟩
    simp only [heldCoreSets, Finset.mem_union]
    exact .inl (.inr member)
  -- A key with a drift weight is in the counted quorum or the counted core.
  have driftSupport : wB pq counted voters v ≠ 0 →
      pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true ∧
        ((ws.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro nonzero
    by_cases o : v ∈ O
    · exact supportO o
    · by_cases c : v ∈ Cc
      · exact supportC (Finset.mem_union_right _ c)
      · exact absurd (wB_eq_zero (by simp only [Finset.mem_union, not_or]; exact ⟨o, c⟩)) nonzero
  have otherBits : (!decide (v ∈ O) || (decide (v ∈ Cc) || decide (v ∈ prevC))) = true := by
    by_cases o : v ∈ O
    · rcases otherIn v o with a | a <;> simp [o, a]
    · simp [o]
  rcases shape with ⟨rfl, short⟩ | ⟨b0, rfl, two, epoch0, read0, written0, cred0⟩ |
      ⟨b0, b1, rfl, three, epoch0, epoch1, read0, written0, read1, written1, cred0, cred1⟩
  · -- No update: B's drift weight alone, at its one end.
    have value : branchCoef (preset := preset) Q (wB pq counted voters v) []
        (evB (config := config) pq v) (k + c0) = wB pq counted voters v := by
      simp [branchCoef, show k + c0 < Q by omega]
    simp only [value]
    have bounds := coefB_last (decide (v ∈ O)) (decide (v ∈ Cc))
    refine ⟨driftSupport, ?_, ?_⟩
    · have : jointRiseB (Q - c0) k = 3 := by unfold jointRiseB; split_ifs <;> omega
      rw [this]; unfold wB; push_cast; linarith [bounds.2]
    · have : jointFallB (Q - c0) k = 2 := by unfold jointFallB; split_ifs <;> omega
      rw [this]; unfold wB; push_cast; linarith [bounds.1]
  · -- One update: the first end carries its event weight too.
    have evEq := evB_eq (v := v) read0 written0 (config := config)
    have leftBits : (!decide (v ∈ PinJointKeys.creditedAt pq b0) ||
        (decide (v ∈ prevC) && !decide (v ∈ Cc))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq b0
      · have r : v ∈ prevC := by rw [← read0]; exact (Finset.mem_filter.mp h).1
        simp [h, r, cred0 v h]
      · simp [h]
    have eventSupport : evB (config := config) pq v b0 ≠ 0 → v ∈ prevC ∪ Cc := by
      intro nonzero
      by_contra out
      apply nonzero
      exact evB_eq_zero (by rw [read0, written0]; simpa [Finset.mem_union] using out)
    by_cases first : k = 0
    · have value : branchCoef (preset := preset) Q (wB pq counted voters v) [b0]
          (evB (config := config) pq v) (k + c0) =
          wB pq counted voters v + evB (config := config) pq v b0 := by
        simp [branchCoef, show k + c0 < Q by omega,
          show k + c0 < (getCurrentEpoch b0).toNat + 1 by omega]
      simp only [value]
      have bounds := coefB_one (decide (v ∈ prevC)) (decide (v ∈ Cc)) (decide (v ∈ O))
        (decide (v ∈ PinJointKeys.creditedAt pq b0)) otherBits
        leftBits
      refine ⟨fun nonzero => ?_, ?_, ?_⟩
      · by_cases w0 : wB pq counted voters v = 0
        · exact supportC (eventSupport (by rw [w0] at nonzero; simpa using nonzero))
        · exact driftSupport w0
      · have : jointRiseB (Q - c0) k = 6 := by unfold jointRiseB; split_ifs <;> omega
        rw [this, evEq]; unfold wB; push_cast; linarith [bounds.2]
      · have : jointFallB (Q - c0) k = 3 := by unfold jointFallB; split_ifs <;> omega
        rw [this, evEq]; unfold wB; push_cast; linarith [bounds.1]
    · have value : branchCoef (preset := preset) Q (wB pq counted voters v) [b0]
          (evB (config := config) pq v) (k + c0) = wB pq counted voters v := by
        simp [branchCoef, show k + c0 < Q by omega,
          show ¬ k + c0 < (getCurrentEpoch b0).toNat + 1 by omega]
      simp only [value]
      have bounds := coefB_last (decide (v ∈ O)) (decide (v ∈ Cc))
      refine ⟨driftSupport, ?_, ?_⟩
      · have : jointRiseB (Q - c0) k = 3 := by unfold jointRiseB; split_ifs <;> omega
        rw [this]; unfold wB; push_cast; linarith [bounds.2]
      · have : jointFallB (Q - c0) k = 2 := by unfold jointFallB; split_ifs <;> omega
        rw [this]; unfold wB; push_cast; linarith [bounds.1]
  · -- Two updates: the first end carries both event weights, the second end the second's.
    have evEq0 := evB_eq (v := v) read0 written0 (config := config)
    have evEq1 := evB_eq (v := v) read1 written1 (config := config)
    have left0 : (!decide (v ∈ PinJointKeys.creditedAt pq b0) ||
        (decide (v ∈ K) && !decide (v ∈ prevC) && !decide (v ∈ Cc))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq b0
      · have r : v ∈ K := by rw [← read0]; exact (Finset.mem_filter.mp h).1
        simp [h, r, (cred0 v h).1, (cred0 v h).2]
      · simp [h]
    have left1 : (!decide (v ∈ PinJointKeys.creditedAt pq b1) ||
        (decide (v ∈ prevC) && !decide (v ∈ Cc))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq b1
      · have r : v ∈ prevC := by rw [← read1]; exact (Finset.mem_filter.mp h).1
        simp [h, r, cred1 v h]
      · simp [h]
    have eventSupport1 : evB (config := config) pq v b1 ≠ 0 → v ∈ prevC ∪ Cc := by
      intro nonzero
      by_contra out
      apply nonzero
      exact evB_eq_zero (by rw [read1, written1]; simpa [Finset.mem_union] using out)
    have eventSupport0 : evB (config := config) pq v b0 ≠ 0 → v ∈ K ∨ v ∈ prevC := by
      intro nonzero
      by_contra out
      apply nonzero
      exact evB_eq_zero (by rw [read0, written0]; simpa [Finset.mem_union] using out)
    have otherBits' : (!decide (v ∈ O) || (decide (v ∈ Cc) || decide (v ∈ prevC))) = true :=
      otherBits
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with first | second | third
    · have value : branchCoef (preset := preset) Q (wB pq counted voters v) [b0, b1]
          (evB (config := config) pq v) (k + c0) = wB pq counted voters v +
            evB (config := config) pq v b0 + evB (config := config) pq v b1 := by
        simp [branchCoef, show k + c0 < Q by omega,
          show k + c0 < (getCurrentEpoch b0).toNat + 1 by omega,
          show k + c0 < (getCurrentEpoch b1).toNat + 1 by omega]
        ring
      simp only [value]
      have bounds := coefB_first (decide (v ∈ K)) (decide (v ∈ prevC)) (decide (v ∈ Cc))
        (decide (v ∈ O)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
        (decide (v ∈ PinJointKeys.creditedAt pq b1)) otherBits'
        left0 left1
      refine ⟨fun nonzero => ?_, ?_, ?_⟩
      · by_cases w0 : wB pq counted voters v = 0
        · by_cases e1 : evB (config := config) pq v b1 = 0
          · rcases eventSupport0 (by rw [w0, e1] at nonzero; simpa using nonzero) with a | a
            · exact supportK first a
            · exact supportC (Finset.mem_union_left _ a)
          · exact supportC (eventSupport1 e1)
        · exact driftSupport w0
      · have : jointRiseB (Q - c0) k = 6 := by unfold jointRiseB; split_ifs <;> omega
        rw [this, evEq0, evEq1]; unfold wB; push_cast; linarith [bounds.2]
      · have : jointFallB (Q - c0) k = 5 := by unfold jointFallB; split_ifs <;> omega
        rw [this, evEq0, evEq1]; unfold wB; push_cast; linarith [bounds.1]
    · have value : branchCoef (preset := preset) Q (wB pq counted voters v) [b0, b1]
          (evB (config := config) pq v) (k + c0) = wB pq counted voters v +
            evB (config := config) pq v b1 := by
        simp [branchCoef, show k + c0 < Q by omega,
          show ¬ k + c0 < (getCurrentEpoch b0).toNat + 1 by omega,
          show k + c0 < (getCurrentEpoch b1).toNat + 1 by omega]
      simp only [value]
      have bounds := coefB_second (decide (v ∈ prevC)) (decide (v ∈ Cc)) (decide (v ∈ O))
        (decide (v ∈ PinJointKeys.creditedAt pq b1)) otherBits'
        left1
      refine ⟨fun nonzero => ?_, ?_, ?_⟩
      · by_cases w0 : wB pq counted voters v = 0
        · exact supportC (eventSupport1 (by rw [w0] at nonzero; simpa using nonzero))
        · exact driftSupport w0
      · have : jointRiseB (Q - c0) k = 6 := by unfold jointRiseB; split_ifs <;> omega
        rw [this, evEq1]; unfold wB; push_cast; linarith [bounds.2]
      · have : jointFallB (Q - c0) k = 3 := by unfold jointFallB; split_ifs <;> omega
        rw [this, evEq1]; unfold wB; push_cast; linarith [bounds.1]
    · have value : branchCoef (preset := preset) Q (wB pq counted voters v) [b0, b1]
          (evB (config := config) pq v) (k + c0) = wB pq counted voters v := by
        simp [branchCoef, show k + c0 < Q by omega,
          show ¬ k + c0 < (getCurrentEpoch b0).toNat + 1 by omega,
          show ¬ k + c0 < (getCurrentEpoch b1).toNat + 1 by omega]
      simp only [value]
      have bounds := coefB_last (decide (v ∈ O)) (decide (v ∈ Cc))
      refine ⟨driftSupport, ?_, ?_⟩
      · have : jointRiseB (Q - c0) k = 3 := by unfold jointRiseB; split_ifs <;> omega
        rw [this]; unfold wB; push_cast; linarith [bounds.2]
      · have : jointFallB (Q - c0) k = 2 := by unfold jointFallB; split_ifs <;> omega
        rw [this]; unfold wB; push_cast; linarith [bounds.1]

/-! ## The shapes of the two branches, from their ledgers -/

/-- A key that left the candidates at a branch update is in no later core of the last state.

That is, from two epochs after the update on. -/
theorem not_mem_of_left (window : RingWindow preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {split last : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split last updates) (i : ℕ)
    (h : i < updates.length) {v : ValidatorIndex}
    (credited : v ∈ PinJointKeys.creditedAt pq updates[i])
    (clean : (slashedFlagAt last v.toNat).getD false = false) (t : Epoch)
    (lo : (getCurrentEpoch split).toNat + i + 2 ≤ t.toNat) : v ∉ coreSetAt last pq t := by
  obtain ⟨read, left⟩ := Finset.mem_filter.mp credited
  have inactive := branch.inactive_of_left window genesis toG i h read left clean t lo
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wf : AttestingSetsWellFormed last :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom (toG.append run) genesisBefore
  intro member
  have := PinBranchDrift.active_of_coreSetAt pq wf member
  rw [inactive] at this
  exact Bool.false_ne_true this

/-- **Branch A's shape: no update, or one update at the split's epoch.**

The one update reads the call's previous core, the split's next core, and writes its current core.

A key it credits is in neither the call's current core nor its next. -/
theorem shapeA (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled : BeaconState preset .pq} (toG : Run config checks g ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩) (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (clean : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) :
    (updates = [] ∧
        (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 1) ∨
      ∃ a0, updates = [a0] ∧
        (getCurrentEpoch pulled).toNat = (getCurrentEpoch split).toNat + 2 ∧
        (getCurrentEpoch a0).toNat = (getCurrentEpoch split).toNat ∧
        updateRead pq a0 = coreSetAt pulled pq (getPreviousEpoch pulled) ∧
        updateWritten config pq a0 = coreSetAt pulled pq (getCurrentEpoch pulled) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq a0, v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
          v ∉ coreSetAt pulled pq (getCurrentEpoch pulled + 1) := by
  have lengthEq := branch.length_eq
  have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
  have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  dsimp only at low
  by_cases short : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 1
  · left
    refine ⟨List.length_eq_zero_iff.mp ?_, short⟩
    rw [max_eq_left (by omega)] at lengthEq
    omega
  right
  have two : (getCurrentEpoch pulled).toNat = (getCurrentEpoch split).toNat + 2 := by omega
  rw [max_eq_right (by omega)] at lengthEq
  obtain ⟨a0, rfl⟩ := List.length_eq_one_iff.mp (by omega : updates.length = 1)
  have h0 : 0 < [a0].length := by simp
  have epochA := branch.epoch_eq 0 h0
  have read := branch.read_zero h0
  have written := branch.coreSetAt_eq_written window twoSlots toG (by omega) 0 h0
    (getCurrentEpoch pulled) (by omega)
  simp only [List.getElem_cons_zero, Nat.add_zero] at epochA read written
  have prevNat := getPreviousEpoch_toNat pulled
  have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have prevEq : coreSetAt pulled pq (getPreviousEpoch pulled) =
      coreSetAt split pq (getCurrentEpoch split + 1) := by
    rw [coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by rw [prevNat, nextNat]; omega)]
    exact coreSetAt_kept window pq runA (hi := (getCurrentEpoch pulled).toNat)
      (fun E lo hi => by rw [nextNat]; omega) le_rfl
  refine ⟨a0, rfl, two, epochA, by rw [read, prevEq], written.symm, fun v credited => ?_⟩
  have inK : v ∈ coreSetAt split pq (getCurrentEpoch split + 1) := by
    rw [← read]; exact (Finset.mem_filter.mp credited).1
  have cleanV := clean v (Finset.mem_union_left _ (by
    simp only [heldCoreSets, Finset.mem_union]; exact .inr inK))
  have credited0 : v ∈ PinJointKeys.creditedAt pq [a0][0] := credited
  refine ⟨not_mem_of_left window genesis toG runA pq branch 0 h0 credited0 cleanV _
    (by omega), not_mem_of_left window genesis toG runA pq branch 0 h0 credited0 cleanV _ ?_⟩
  have : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Branch B's shape: no update, one update, or two, from the split's epoch on.**

Each update reads the core written before it, the first the split's next core.

The last writes the counted state's current core, and a key credited is in no later core. -/
theorem shapeB (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted : BeaconState preset .pq} (toG : Run config checks g ⟨.pq, split⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (pq : .pq ≤ Fork.pq)
    {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (shallow : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (clean : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) :
    (updates = [] ∧
        (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 1) ∨
      (∃ b0, updates = [b0] ∧
        (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 2 ∧
        (getCurrentEpoch b0).toNat = (getCurrentEpoch split).toNat ∧
        updateRead pq b0 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateWritten config pq b0 = coreSetAt counted pq (getCurrentEpoch counted) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq b0, v ∉ coreSetAt counted pq (getCurrentEpoch counted)) ∨
      ∃ b0 b1, updates = [b0, b1] ∧
        (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 3 ∧
        (getCurrentEpoch b0).toNat = (getCurrentEpoch split).toNat ∧
        (getCurrentEpoch b1).toNat = (getCurrentEpoch split).toNat + 1 ∧
        updateRead pq b0 = coreSetAt split pq (getCurrentEpoch split + 1) ∧
        updateWritten config pq b0 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateRead pq b1 = coreSetAt counted pq (getPreviousEpoch counted) ∧
        updateWritten config pq b1 = coreSetAt counted pq (getCurrentEpoch counted) ∧
        (∀ v ∈ PinJointKeys.creditedAt pq b0,
          v ∉ coreSetAt counted pq (getPreviousEpoch counted) ∧
            v ∉ coreSetAt counted pq (getCurrentEpoch counted)) ∧
        ∀ v ∈ PinJointKeys.creditedAt pq b1,
          v ∉ coreSetAt counted pq (getCurrentEpoch counted) := by
  have lengthEq := branch.length_eq
  have farQ := getCurrentEpoch_succ_lt_farFuture twoSlots counted
  have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runB.chainSteps)
  dsimp only at low
  have prevNat := getPreviousEpoch_toNat counted
  have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  -- A key credited at an update reads a core held at the split or the counted state.
  have cleanOf : ∀ v, v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq →
      (slashedFlagAt counted v.toNat).getD false = false := clean
  have splitNext : ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1),
      v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq := fun v member => by
    simp only [heldCoreSets, Finset.mem_union]; exact .inl (.inr member)
  have countedPrev : ∀ v ∈ coreSetAt counted pq (getPreviousEpoch counted),
      v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq := fun v member => by
    simp only [heldCoreSets, Finset.mem_union]
    exact .inr (.inl (.inl member))
  by_cases none : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 1
  · left
    refine ⟨List.length_eq_zero_iff.mp ?_, none⟩
    rw [max_eq_left (by omega)] at lengthEq
    omega
  right
  rw [max_eq_right (by omega)] at lengthEq
  have h0 : 0 < updates.length := by omega
  have epoch0 := branch.epoch_eq 0 h0
  have read0 := branch.read_zero h0
  have credited0 : ∀ v ∈ PinJointKeys.creditedAt pq updates[0],
      ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat → v ∉ coreSetAt counted pq t := by
    intro v credited t lo
    have inK : v ∈ coreSetAt split pq (getCurrentEpoch split + 1) := by
      rw [← read0]; exact (Finset.mem_filter.mp credited).1
    exact not_mem_of_left window genesis toG runB pq branch 0 h0 credited
      (cleanOf v (splitNext v inK)) t (by omega)
  by_cases one : (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 2
  · left
    obtain ⟨b0, rfl⟩ := List.length_eq_one_iff.mp (by omega : updates.length = 1)
    have written := branch.coreSetAt_eq_written window twoSlots toG shallow 0 h0
      (getCurrentEpoch counted) (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at epoch0 read0 written credited0
    have prevEq : coreSetAt counted pq (getPreviousEpoch counted) =
        coreSetAt split pq (getCurrentEpoch split + 1) := by
      rw [coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by rw [prevNat, nextNat]; omega)]
      exact coreSetAt_kept window pq runB (hi := (getCurrentEpoch counted).toNat)
        (fun E lo hi => by rw [nextNat]; omega) le_rfl
    exact ⟨b0, rfl, one, epoch0, by rw [read0, prevEq], written.symm,
      fun v credited => credited0 v credited _ (by omega)⟩
  · right
    have three : (getCurrentEpoch counted).toNat = (getCurrentEpoch split).toNat + 3 := by omega
    obtain ⟨b0, b1, rfl⟩ := List.length_eq_two.mp (by omega : updates.length = 2)
    have h1 : 1 < [b0, b1].length := by simp
    have epoch1 := branch.epoch_eq 1 h1
    have read1 := branch.read_succ 0 h1
    have written0 := branch.coreSetAt_eq_written window twoSlots toG shallow 0 h0
      (getPreviousEpoch counted) (by rw [prevNat]; omega)
    have written1 := branch.coreSetAt_eq_written window twoSlots toG shallow 1 h1
      (getCurrentEpoch counted) (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at epoch0 epoch1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at read0 read1 written0 written1
    simp only [List.getElem_cons_zero] at credited0
    refine ⟨b0, b1, rfl, three, epoch0, epoch1, read0, written0.symm,
      by rw [read1, written0], written1.symm,
      fun v credited => ⟨credited0 v credited _ (by rw [prevNat]; omega),
        credited0 v credited _ (by omega)⟩, fun v credited => ?_⟩
    have inPrev : v ∈ coreSetAt counted pq (getPreviousEpoch counted) := by
      rw [written0, ← read1]; exact (Finset.mem_filter.mp credited).1
    have credited1 : v ∈ PinJointKeys.creditedAt pq [b0, b1][1] := credited
    exact not_mem_of_left window genesis toG runB pq branch 1 h1 credited1
      (cleanOf v (countedPrev v inPrev)) _ (by omega)

/-! ## The joint inequality of one call -/

/-- A's event weight at an update that reads `read` and writes `written`, in `eventA`'s bits. -/
private theorem evA_eq {pq : .pq ≤ fork} {x : BeaconState preset fork} {v : ValidatorIndex}
    {read written : Finset ValidatorIndex} (readEq : updateRead pq x = read)
    (writtenEq : updateWritten config pq x = written) :
    evA (config := config) pq v x = eventA (decide (v ∈ read)) (decide (v ∈ written))
      (decide (v ∈ PinJointKeys.creditedAt pq x)) := by
  simp only [evA, eventA, readEq, writtenEq, Finset.mem_sdiff, Bool.decide_and, decide_not]
  ring

/-- An update's set is part of the union over the updates. -/
private theorem subset_unionOf (S : BeaconState preset fork → Finset ValidatorIndex)
    {updates : List (BeaconState preset fork)} {x : BeaconState preset fork}
    (member : x ∈ updates) : S x ⊆ PinJointKeys.unionOf S updates := by
  induction updates with
  | nil => simp at member
  | cons y rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Finset.subset_union_left
    · exact (ih later).trans Finset.subset_union_right

/-- One key's events read only that key's prices. -/
private theorem eventSum_congr (S : BeaconState preset fork → Finset ValidatorIndex)
    {f f' : BeaconState preset fork → ValidatorIndex → ℤ}
    (updates : List (BeaconState preset fork)) (v : ValidatorIndex)
    (same : ∀ x, f x v = f' x v) :
    PinJointKeys.eventSum S f updates v = PinJointKeys.eventSum S f' updates v := by
  simp only [PinJointKeys.eventSum, same]

/-- The drift weight on A of `PinBranchDrift` is that of `PinJoint`. -/
theorem weightA_eq (prev cur next voter : Bool) :
    PinBranchDrift.weightA prev cur next voter = PinJoint.weightA prev cur next voter := by
  decide +revert

/-- The drift weight on B of `PinBranchDrift` is that of `PinJoint`. -/
theorem weightB_eq (other counted : Bool) :
    PinBranchDrift.weightB other counted = PinJoint.weightB other counted := by
  decide +revert

/-! ## The inflow's weight per key, at the ends before the call's epoch -/

/-- At depth 4 with the counted state after the call, a key's inflow weights sum to at most `6`.

The weights are the largest on each branch's first two ends. -/
theorem inflow_depth4 (prev cur next voter atB counted other credA credB credB' : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur && !next)) = true)
    (otherIn : (!other || (!voter && (counted || atB))) = true)
    (leftB : (!credB || (prev && !atB && !counted)) = true)
    (leftB' : (!credB' || (atB && !counted)) = true) :
    max (max (PinJoint.weightA prev cur next voter + eventA prev cur credA)
      (PinJoint.weightA prev cur next voter)) 0 +
    max (max (PinJoint.weightB other counted + eventB prev atB credB + eventB atB counted credB')
      (PinJoint.weightB other counted + eventB atB counted credB')) 0 ≤ 6 := by
  revert voterCur leftA otherIn leftB leftB'; decide +revert

/-- At depth 4 with the counted state in the call's epoch, the same sum is at most `6`. -/
theorem inflow_depth4_same (prev cur next voter counted other credA credB : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur && !next)) = true)
    (otherIn : (!other || (!voter && (counted || prev))) = true)
    (leftB : (!credB || (prev && !counted)) = true) :
    max (max (PinJoint.weightA prev cur next voter + eventA prev cur credA)
      (PinJoint.weightA prev cur next voter)) 0 +
    max (max (PinJoint.weightB other counted + eventB prev counted credB)
      (PinJoint.weightB other counted)) 0 ≤ 6 := by
  revert voterCur leftA otherIn leftB; decide +revert

/-- At depth 3 with the counted state after the call, the same sum is at most `6`. -/
theorem inflow_depth3 (prev cur next voter counted other credB : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || cur))) = true)
    (leftB : (!credB || (cur && !counted)) = true) :
    max (max (PinJoint.weightA prev cur next voter) 0) 0 +
    max (max (PinJoint.weightB other counted + eventB cur counted credB)
      (PinJoint.weightB other counted)) 0 ≤ 6 := by
  revert voterCur otherIn leftB; decide +revert

/-- With no update on either branch, the same sum is at most `6`. -/
theorem inflow_no_update (prev cur next voter other counted : Bool)
    (voterCur : (!voter || cur) = true) (otherVoter : (!other || !voter) = true) :
    max (max (PinJoint.weightA prev cur next voter) 0) 0 +
    max (max (PinJoint.weightB other counted) 0) 0 ≤ 6 := by
  revert voterCur otherVoter; decide +revert

/-- At depth 4 with the counted state after the call, a key's fall weights sum to at most `9`.

The weights are the largest on A's two ends and on B's three. -/
theorem fall_depth4 (prev cur next voter atB counted other credA credB credB' : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur && !next)) = true)
    (otherIn : (!other || (!voter && (counted || atB))) = true)
    (leftB : (!credB || (prev && !atB && !counted)) = true)
    (leftB' : (!credB' || (atB && !counted)) = true) :
    max (max (-(PinJoint.weightA prev cur next voter + eventA prev cur credA))
      (-PinJoint.weightA prev cur next voter)) 0 +
    max (max (max (-(PinJoint.weightB other counted + eventB prev atB credB +
        eventB atB counted credB')) (-(PinJoint.weightB other counted + eventB atB counted credB')))
      (-PinJoint.weightB other counted)) 0 ≤ 9 := by
  revert voterCur leftA otherIn leftB leftB'; decide +revert

/-- At depth 4 with the counted state in the call's epoch, the same sum is at most `9`. -/
theorem fall_depth4_same (prev cur next voter counted other credA credB : Bool)
    (voterCur : (!voter || cur) = true) (leftA : (!credA || (prev && !cur && !next)) = true)
    (otherIn : (!other || (!voter && (counted || prev))) = true)
    (leftB : (!credB || (prev && !counted)) = true) :
    max (max (-(PinJoint.weightA prev cur next voter + eventA prev cur credA))
      (-PinJoint.weightA prev cur next voter)) 0 +
    max (max (-(PinJoint.weightB other counted + eventB prev counted credB))
      (-PinJoint.weightB other counted)) 0 ≤ 9 := by
  revert voterCur leftA otherIn leftB; decide +revert

/-- At depth 3 with the counted state after the call, the same sum is at most `9`. -/
theorem fall_depth3 (prev cur next voter counted other credB : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || cur))) = true)
    (leftB : (!credB || (cur && !counted)) = true) :
    max (-PinJoint.weightA prev cur next voter) 0 +
    max (max (-(PinJoint.weightB other counted + eventB cur counted credB))
      (-PinJoint.weightB other counted)) 0 ≤ 9 := by
  revert voterCur otherIn leftB; decide +revert

/-- With no update on either branch, the same sum is at most `9`. -/
theorem fall_no_update (prev cur next voter other counted : Bool)
    (voterCur : (!voter || cur) = true) :
    max (-PinJoint.weightA prev cur next voter) 0 +
    max (-PinJoint.weightB other counted) 0 ≤ 9 := by
  revert voterCur; decide +revert

/-- Nine is reached: a key in the call's previous and next cores and the counted current one.

It is outside the call's current core, so branch A weighs it `4`, and B's first end `5`. -/
theorem fall_depth4_tight :
    max (max (-(PinJoint.weightA true false true false + eventA true false false))
      (-PinJoint.weightA true false true false)) 0 +
    max (max (max (-(PinJoint.weightB false true + eventB true false false +
        eventB false true false)) (-(PinJoint.weightB false true + eventB false true false)))
      (-PinJoint.weightB false true)) 0 = 9 := by decide

/-- A run's weighted end amounts are at most a bound on the weights times the run's amounts.

The bound holds at every end from the run's first epoch on that reads a nonzero amount. -/
theorem endAmount_mul_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (c : ForkedBeaconState preset → ℤ) (a : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (M : ℤ) (bound : ∀ z w, getCurrentEpoch x.state ≤ getCurrentEpoch z.state → a z w ≠ 0 →
      max (c z) 0 ≤ M) :
    run.endAmount (fun z w => max (c z) 0 * (a z w : ℤ)) ≤
      M * run.endAmount fun z w => (a z w : ℤ) := by
  induction run with
  | nil => simp [Run.endAmount]
  | @snoc middle last pre step ih =>
    have le := currentEpoch_le_of_chainSteps pre.chainSteps
    have one : step.endAmount (fun z w => max (c z) 0 * (a z w : ℤ)) ≤
        M * step.endAmount fun z w => (a z w : ℤ) := by
      cases step with
      | block => simp [Step.endAmount]
      | slot =>
        simp only [Step.endAmount]
        split
        · by_cases zero : a middle last = 0
          · simp [zero]
          · exact Int.mul_le_mul_of_nonneg_right (bound middle last le zero)
              (Int.natCast_nonneg _)
        · simp
    simp only [Run.endAmount, mul_add]
    exact add_le_add ih one

/-- A run's end amounts of a nonnegative amount are nonnegative. -/
theorem endAmount_nonneg {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (a : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    0 ≤ run.endAmount fun z w => (a z w : ℤ) := by
  have := run.endAmount_mono_of_le (fun _ _ => (0 : ℤ)) (fun z w => (a z w : ℤ))
    fun _ _ => Int.natCast_nonneg _
  have zero := run.endAmount_const_mul 0 (fun _ _ => 0)
  simp only [zero_mul] at zero
  linarith

/-- A branch's coefficient with at most two updates, end by end. -/
private theorem branchCoef_nil (L : ℕ) (w : ℤ) (ev : BeaconState preset fork → ℤ) (e : ℕ) :
    branchCoef L w [] ev e = if e < L then w else 0 := by
  simp [branchCoef]

private theorem branchCoef_one (L : ℕ) (w : ℤ) (x : BeaconState preset fork)
    (ev : BeaconState preset fork → ℤ) (e : ℕ) :
    branchCoef L w [x] ev e =
      (if e < L then w else 0) + (if e < (getCurrentEpoch x).toNat + 1 then ev x else 0) := by
  simp [branchCoef]

private theorem branchCoef_two (L : ℕ) (w : ℤ) (x y : BeaconState preset fork)
    (ev : BeaconState preset fork → ℤ) (e : ℕ) :
    branchCoef L w [x, y] ev e =
      (if e < L then w else 0) + ((if e < (getCurrentEpoch x).toNat + 1 then ev x else 0) +
        (if e < (getCurrentEpoch y).toNat + 1 then ev y else 0)) := by
  simp [branchCoef]

/-- Past the branch's last epoch and its updates' ends a key's coefficient is `0`. -/
private theorem branchCoef_late (L : ℕ) (w : ℤ) (updates : List (BeaconState preset fork))
    (ev : BeaconState preset fork → ℤ) {e : ℕ} (last : L ≤ e)
    (past : ∀ x ∈ updates, (getCurrentEpoch x).toNat + 1 ≤ e) :
    branchCoef L w updates ev e = 0 := by
  have zero : (updates.map fun x => if e < (getCurrentEpoch x).toNat + 1 then ev x else 0).sum =
      0 := by
    refine List.sum_eq_zero fun y member => ?_
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    exact ite_eq_right (Nat.not_lt.mpr (past x inside))
  rw [branchCoef, zero, ite_eq_right (Nat.not_lt.mpr last), add_zero]

/-- **Per key, the largest weights on the two branches' ends sum to at most `6` and `9`.**

From PQ within depth 4, a key's inflow reaches only the ends of the split's epoch and the next.

The two branches' largest rise weights there sum to at most `6`.

A drop to a lowered maximum can fall on any end, the counted branch's third included.

The two branches' largest fall weights over their ends sum to at most `9`. -/
theorem jointKeyWeights_le (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {split pulled counted : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (pq : .pq ≤ Fork.pq)
    {updatesA updatesB : List (BeaconState preset .pq)}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) (v : ValidatorIndex) :
    max (max (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) (getCurrentEpoch split).toNat)
      (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) ((getCurrentEpoch split).toNat + 1))) 0 +
    max (max (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) (getCurrentEpoch split).toNat)
      (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 1))) 0 ≤ 6 ∧
    max (max (-branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) (getCurrentEpoch split).toNat)
      (-branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) ((getCurrentEpoch split).toNat + 1))) 0 +
    max (max (max (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) (getCurrentEpoch split).toNat)
      (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 1)))
      (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 2))) 0 ≤ 9 := by
  have shA := shapeA window twoSlots genesis toG runA pq branchA shallow cleanA
  have shB := shapeB window twoSlots genesis toG runB pq branchB (by omega) cleanB
  set c0 := (getCurrentEpoch split).toNat with hc0
  set Pp := coreSetAt pulled pq (getPreviousEpoch pulled) with hPp
  set Pc := coreSetAt pulled pq (getCurrentEpoch pulled) with hPc
  set Pn := coreSetAt pulled pq (getCurrentEpoch pulled + 1) with hPn
  set O := quorumVoters counted \ voters with hO
  set Cc := coreSetAt counted pq (getCurrentEpoch counted) with hCc
  have hwA : wA pq pulled voters v = PinJoint.weightA (decide (v ∈ Pp)) (decide (v ∈ Pc))
      (decide (v ∈ Pn)) (decide (v ∈ voters)) := rfl
  have hwB : wB pq counted voters v =
      PinJoint.weightB (decide (v ∈ O)) (decide (v ∈ Cc)) := by
    simp only [wB, ← hO, ← hCc]
  have vc : (!decide (v ∈ voters) || decide (v ∈ Pc)) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  have otherIn : v ∈ O → v ∉ voters ∧
      (v ∈ Cc ∨ v ∈ coreSetAt counted pq (getPreviousEpoch counted)) := fun member => by
    refine ⟨(Finset.mem_sdiff.mp member).2, ?_⟩
    have := quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp member).1
    simpa [Finset.mem_union] using this
  rw [hwA, hwB]
  rcases shA with ⟨rfl, shortA⟩ | ⟨a0, rfl, twoA, epochA, readA0, writtenA0, credA0⟩ <;>
    rcases shB with ⟨rfl, shortB⟩ | ⟨b0, rfl, twoB, epochB, readB0, writtenB0, credB0⟩ |
      ⟨b0, b1, rfl, threeB, epochB0, epochB1, readB0, writtenB0, readB1, writtenB1, credB0,
        credB1⟩
  · -- No update on either branch.
    simp only [branchCoef_nil,
      show ¬ c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show ¬ c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega, ↓reduceIte]
    have fall := fall_no_update (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ O)) (decide (v ∈ Cc)) vc
    have bound := inflow_no_update (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ O)) (decide (v ∈ Cc)) vc (by
        by_cases o : v ∈ O
        · simp [o, (otherIn o).1]
        · simp [o])
    constructor <;> split_ifs <;> omega
  · -- Depth 3, the counted state after the call.
    have kept : coreSetAt counted pq (getPreviousEpoch counted) = Pc := by
      have k1 : coreSetAt counted pq (getPreviousEpoch counted) =
          coreSetAt split pq (getCurrentEpoch split + 1) := by
        rw [← readB0]
        exact branchB.read_zero (by simp)
      have k2 : Pc = coreSetAt split pq (getCurrentEpoch split + 1) := by
        have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
        have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
        have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        rw [hPc, coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by omega)]
        exact coreSetAt_kept window pq runA (hi := (getCurrentEpoch pulled).toNat)
          (fun E lo hi => by rw [nextNat]; omega) le_rfl
      rw [k1, k2]
    have credIn : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pc := fun w h => by
      rw [← kept, ← readB0]; exact (Finset.mem_filter.mp h).1
    simp only [branchCoef_nil, branchCoef_one,
      show ¬ c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega, ↓reduceIte, add_zero,
      evB_eq (v := v) (readB0.trans kept) writtenB0]
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ Pc)))) = true := (by
        by_cases o : v ∈ O
        · obtain ⟨nv, inC⟩ := otherIn o
          rw [kept] at inC
          rcases inC with x | x <;> simp [o, nv, x]
        · simp [o])
    have leftB : (!decide (v ∈ PinJointKeys.creditedAt pq b0) ||
        (decide (v ∈ Pc) && !decide (v ∈ Cc))) = true := (by
        by_cases h : v ∈ PinJointKeys.creditedAt pq b0
        · simp [h, credIn v h, credB0 v h]
        · simp [h])
    have bound := inflow_depth3 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq b0)) vc others leftB
    have fall := fall_depth3 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq b0)) vc others leftB
    constructor <;> split_ifs <;> omega
  · omega
  · omega
  · -- Depth 4, the counted state in the call's epoch.
    have kA := branchA.read_zero (by simp)
    have kB := branchB.read_zero (by simp)
    simp only [List.getElem_cons_zero] at kA kB
    have same : coreSetAt counted pq (getPreviousEpoch counted) = Pp := by
      rw [← readB0, kB, ← kA, readA0]
    have credInA : ∀ w ∈ PinJointKeys.creditedAt pq a0, w ∈ Pp := fun w h => by
      rw [← readA0]; exact (Finset.mem_filter.mp h).1
    have credInB : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pp := fun w h => by
      rw [← same, ← readB0]; exact (Finset.mem_filter.mp h).1
    simp only [branchCoef_one,
      show c0 < (getCurrentEpoch pulled).toNat by omega,
      show c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch a0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch a0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega, ↓reduceIte, add_zero,
      evA_eq (v := v) readA0 writtenA0, evB_eq (v := v) (readB0.trans same) writtenB0]
    have leftA : (!decide (v ∈ PinJointKeys.creditedAt pq a0) ||
        (decide (v ∈ Pp) && !decide (v ∈ Pc) && !decide (v ∈ Pn))) = true := (by
        by_cases h : v ∈ PinJointKeys.creditedAt pq a0
        · simp [h, credInA v h, (credA0 v h).1, (credA0 v h).2]
        · simp [h])
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ Pp)))) = true := (by
        by_cases o : v ∈ O
        · obtain ⟨nv, inC⟩ := otherIn o
          rw [same] at inC
          rcases inC with x | x <;> simp [o, nv, x]
        · simp [o])
    have leftB : (!decide (v ∈ PinJointKeys.creditedAt pq b0) ||
        (decide (v ∈ Pp) && !decide (v ∈ Cc))) = true := (by
        by_cases h : v ∈ PinJointKeys.creditedAt pq b0
        · simp [h, credInB v h, credB0 v h]
        · simp [h])
    have bound := inflow_depth4_same (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq a0)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
      vc leftA others leftB
    have fall := fall_depth4_same (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq a0)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
      vc leftA others leftB
    constructor <;> omega
  · -- Depth 4, the counted state after the call.
    have kA := branchA.read_zero (by simp)
    have kB := branchB.read_zero (by simp)
    simp only [List.getElem_cons_zero] at kA kB
    have sameK : coreSetAt split pq (getCurrentEpoch split + 1) = Pp := by
      rw [← kA, readA0]
    have credInA : ∀ w ∈ PinJointKeys.creditedAt pq a0, w ∈ Pp := fun w h => by
      rw [← readA0]; exact (Finset.mem_filter.mp h).1
    have credInB0 : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pp := fun w h => by
      rw [← sameK, ← readB0]; exact (Finset.mem_filter.mp h).1
    have credInB1 : ∀ w ∈ PinJointKeys.creditedAt pq b1,
        w ∈ coreSetAt counted pq (getPreviousEpoch counted) := fun w h => by
      rw [← readB1]; exact (Finset.mem_filter.mp h).1
    simp only [branchCoef_one, branchCoef_two,
      show c0 < (getCurrentEpoch pulled).toNat by omega,
      show c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch a0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch a0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch b1).toNat + 1 by omega,
      show c0 + 1 < (getCurrentEpoch b1).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b1).toNat + 1 by omega, ↓reduceIte, add_zero, zero_add,
      evA_eq (v := v) readA0 writtenA0, evB_eq (v := v) (readB0.trans sameK) writtenB0,
      evB_eq (v := v) readB1 writtenB1]
    set prevB := coreSetAt counted pq (getPreviousEpoch counted) with hprevB
    have leftA : (!decide (v ∈ PinJointKeys.creditedAt pq a0) ||
        (decide (v ∈ Pp) && !decide (v ∈ Pc) && !decide (v ∈ Pn))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq a0
      · simp [h, credInA v h, (credA0 v h).1, (credA0 v h).2]
      · simp [h]
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ prevB)))) = true := by
      by_cases o : v ∈ O
      · obtain ⟨nv, inC⟩ := otherIn o
        rcases inC with x | x <;> simp [o, nv, x]
      · simp [o]
    have leftB : (!decide (v ∈ PinJointKeys.creditedAt pq b0) ||
        (decide (v ∈ Pp) && !decide (v ∈ prevB) && !decide (v ∈ Cc))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq b0
      · simp [h, credInB0 v h, (credB0 v h).1, (credB0 v h).2]
      · simp [h]
    have leftB' : (!decide (v ∈ PinJointKeys.creditedAt pq b1) ||
        (decide (v ∈ prevB) && !decide (v ∈ Cc))) = true := by
      by_cases h : v ∈ PinJointKeys.creditedAt pq b1
      · simp [h, credInB1 v h, credB1 v h]
      · simp [h]
    have bound := inflow_depth4 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ prevB)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq a0)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
      (decide (v ∈ PinJointKeys.creditedAt pq b1)) vc leftA others leftB leftB'
    have fall := fall_depth4 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ prevB)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (decide (v ∈ PinJointKeys.creditedAt pq a0)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
      (decide (v ∈ PinJointKeys.creditedAt pq b1)) vc leftA others leftB leftB'
    constructor <;> omega

/-- The keys that the joint inequality weighs for one call.

They are the call's voters and cores, and the counted quorum outside the voters.

They also take the counted current core, the near-exit cohort and the updates' event keys. -/
def jointKeys (config : Config) (pq : .pq ≤ fork) (pulled counted fin : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updatesA updatesB : List (BeaconState preset fork)) :
    Finset ValidatorIndex :=
  voters ∪ (quorumVoters counted \ voters) ∪ coreSetAt counted pq (getCurrentEpoch counted) ∪
    coreSetAt pulled pq (getPreviousEpoch pulled) ∪ coreSetAt pulled pq (getCurrentEpoch pulled) ∪
    coreSetAt pulled pq (getCurrentEpoch pulled + 1) ∪
    ((Finset.range pulled.validators.data.size).filter
      fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat ∪
    (PinJointKeys.unionOf (fun x => updateWritten config pq x \ updateRead pq x) updatesA ∪
      PinJointKeys.unionOf (PinJointKeys.creditedAt pq) updatesA ∪
      PinJointKeys.unionOf (fun x => updateWritten config pq x \ updateRead pq x) updatesB ∪
      PinJointKeys.unionOf (updateDisplaced config pq) updatesB ∪
      PinJointKeys.unionOf (PinJointKeys.creditedAt pq) updatesB)

/-- **One call's drift and ledger bridge, jointly, at most its branches' weighted ends.**

From PQ within depth 4, take a split between the call's finalized state and the call.

Branch A runs to the call's state and branch B to the counted state.

Each key's drift and bridge events are its moves at the branch ends, at the `PinJoint` weights.

So the drift and the bridge together are at most the branches' rises and falls at those weights.

The cohort's uplift adds `pinCohortCoeff` times itself.

The runs are the branches' ledger witnesses. -/
theorem jointDrift_le_ends {g : ForkedBeaconState preset}
    {split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (toG : Run config checks g ⟨.pq, split⟩)
    (fixedS : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (pq : .pq ≤ Fork.pq) (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false)
    {updatesA updatesB : List (BeaconState preset .pq)}
    {departedA slashedA departedB slashedB : Finset ValidatorIndex}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (creditsA : PinCreditsClassified pq split pulled updatesA departedA slashedA)
    (creditsB : PinCreditsClassified pq split counted updatesB departedB slashedB)
    (restPart : BeaconState preset .pq → ReserveParts → ℕ)
    (a lost : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (guard : ∀ v z w, (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch z.state).toNat →
      a v z w = 0)
    (riseA : ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩) (z : BeaconState preset .pq)
      (w : ForkedBeaconState preset) (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - a v ⟨.pq, z⟩ w) ≤
          restPart z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)))
    (riseB : ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (z : BeaconState preset .pq)
      (w : ForkedBeaconState preset) (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - a v ⟨.pq, z⟩ w) ≤
          restPart z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)))
    (fallA : ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩) (z : BeaconState preset .pq)
      (w : ForkedBeaconState preset) (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - lost v ⟨.pq, z⟩ w) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls)
    (fallB : ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (z : BeaconState preset .pq)
      (w : ForkedBeaconState preset) (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - lost v ⟨.pq, z⟩ w) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls) :
    ∃ (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
      (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1) restPart
            jointRiseA runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
          PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1) restPart
            (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) +
        6 * ∑ v ∈ jointKeys config pq pulled counted fin voters updatesA updatesB,
          max (runA.endAmount fun z w => (a v z w : ℤ))
            (runB.endAmount fun z w => (a v z w : ℤ)) +
        9 * ∑ v ∈ jointKeys config pq pulled counted fin voters updatesA updatesB,
          max (runA.endAmount fun z w => (lost v z w : ℤ))
            (runB.endAmount fun z w => (lost v z w : ℤ)) := by
  obtain ⟨runA, readA⟩ := branch_witness pq branchA
  obtain ⟨runB, readB⟩ := branch_witness pq branchB
  refine ⟨runA, runB, ?_⟩
  have shA := shapeA window twoSlots genesis toG runA pq branchA shallow cleanA
  have shB := shapeB window twoSlots genesis toG runB pq branchB (by omega) cleanB
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfP : AttestingSetsWellFormed pulled :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom (toG.append runA) genesisBefore
  -- The key sets.
  set p := pinPrice split pulled fin with hp
  set Pp := coreSetAt pulled pq (getPreviousEpoch pulled) with hPp
  set Pc := coreSetAt pulled pq (getCurrentEpoch pulled) with hPc
  set Pn := coreSetAt pulled pq (getCurrentEpoch pulled + 1) with hPn
  set O := quorumVoters counted \ voters with hO
  set Cc := coreSetAt counted pq (getCurrentEpoch counted) with hCc
  let admS := fun x : BeaconState preset .pq => updateWritten config pq x \ updateRead pq x
  let dispS : BeaconState preset .pq → Finset ValidatorIndex := updateDisplaced config pq
  let credS : BeaconState preset .pq → Finset ValidatorIndex := PinJointKeys.creditedAt pq
  let Kc := ((Finset.range pulled.validators.data.size).filter
    fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat
  let E := PinJointKeys.unionOf admS updatesA ∪ PinJointKeys.unionOf credS updatesA ∪
    PinJointKeys.unionOf admS updatesB ∪ PinJointKeys.unionOf dispS updatesB ∪
    PinJointKeys.unionOf credS updatesB
  let U := jointKeys config pq pulled counted fin voters updatesA updatesB
  have inU : ∀ {S : Finset ValidatorIndex}, (S ⊆ voters ∪ O ∪ Cc ∪ Pp ∪ Pc ∪ Pn ∪ Kc ∪ E) →
      S ⊆ U := fun h => h
  have hV : voters ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or]
  have hO' : O ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hC : Cc ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPp' : Pp ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPc' : Pc ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPn' : Pn ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hE : E ⊆ U := inU fun v m => by simp only [Finset.mem_union] at m ⊢; exact .inr m
  have hEA : ∀ {S : Finset ValidatorIndex}, S ⊆ E → S ⊆ U := fun h => h.trans hE
  -- The drift, key by key.
  have identity := PinBranchDrift.drift_eq_sum_keys hV hO' hC hPp' hPc' hPn' p
    (fun v => balanceAt pulled v.toNat) (fun v => balanceAt counted v.toNat)
  -- The bridge, key by key.
  have inE : ∀ (S : BeaconState preset .pq → Finset ValidatorIndex) (us : List _),
      PinJointKeys.unionOf S us ⊆ E → ∀ x ∈ us, S x ⊆ U :=
    fun S us sub x member => hEA ((subset_unionOf S member).trans sub)
  have eA1 : PinJointKeys.unionOf admS updatesA ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inl (.inl m)))
  have eA2 : PinJointKeys.unionOf credS updatesA ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inl (.inr m)))
  have eB1 : PinJointKeys.unionOf admS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inr m))
  have eB2 : PinJointKeys.unionOf dispS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inr m)
  have eB3 : PinJointKeys.unionOf credS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inr m
  have paid : ∀ {last : BeaconState preset .pq} {us : List (BeaconState preset .pq)}
      {dep sl : Finset ValidatorIndex}, PinCreditsClassified pq split last us dep sl →
      ∀ x ∈ us, credS x ⊆ dep ∪ sl := by
    intro last us dep sl classified x member v credited
    obtain ⟨read, left⟩ := Finset.mem_filter.mp credited
    rcases classified.1 x member v read left with a | a
    · exact Finset.mem_union_left _ a
    · exact Finset.mem_union_right _ a
  have onceA : ∀ v ∈ U, (updatesA.map fun x => if v ∈ credS x then 1 else 0).sum ≤ 1 := by
    intro v _
    rcases shA with ⟨rfl, -⟩ | ⟨a0, rfl, -⟩
    · simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split <;> omega
  have onceB : ∀ v ∈ U, (updatesB.map fun x => if v ∈ credS x then 1 else 0).sum ≤ 1 := by
    intro v _
    rcases shB with ⟨rfl, -⟩ | ⟨b0, rfl, -⟩ |
        ⟨b0, b1, rfl, -, -, -, -, -, read1, -, cred0, -⟩
    · simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split <;> omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases first : v ∈ credS b0
      · have notRead : v ∉ updateRead pq b1 := by rw [read1]; exact (cred0 v first).1
        have notSecond : v ∉ credS b1 := fun h => notRead (Finset.mem_filter.mp h).1
        simp [first, notSecond]
      · simp only [first, ↓reduceIte]; split <;> omega
  have bridge := PinJointKeys.pinLedgerBridge_le pq p updatesA updatesB (departedA ∪ slashedA)
    (departedB ∪ slashedB) U (inE admS updatesA eA1) (inE admS updatesB eB1)
    (inE dispS updatesB eB2) (inE credS updatesA eA2) (inE credS updatesB eB3) (paid creditsA)
    (paid creditsB) onceA onceB
  -- Each key's drift and events, as its moves at the two branches' ends.
  let u := fun v : ValidatorIndex => p v - balanceAt split v.toNat
  have priceEq : ∀ v, balanceAt split v.toNat + u v = p v := fun v =>
    Nat.add_sub_cancel' (PinBranchDrift.balanceAt_le_pinPrice split pulled fin v)
  let fA := fun (v : ValidatorIndex) (z z' : ForkedBeaconState preset) =>
    branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
      (evA (config := config) pq v) (getCurrentEpoch z.state).toNat * keyEndMove v.toNat z z'
  let fB := fun (v : ValidatorIndex) (z z' : ForkedBeaconState preset) =>
    branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
      (evB (config := config) pq v) (getCurrentEpoch z.state).toNat * keyEndMove v.toNat z z'
  let cA := fun v : ValidatorIndex =>
    wA pq pulled voters v + (updatesA.map fun x => evA (config := config) pq v x).sum
  let cB := fun v : ValidatorIndex =>
    wB pq counted voters v + (updatesB.map fun x => evB (config := config) pq v x).sum
  have perKey : ∀ v,
      (PinBranchDrift.weightB (decide (v ∈ O)) (decide (v ∈ Cc)) *
          ((balanceAt counted v.toNat : ℤ) - p v) +
        PinBranchDrift.weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
          (decide (v ∈ voters)) * ((balanceAt pulled v.toNat : ℤ) - p v)) +
      (PinJointKeys.eventSum admS (fun x v => (p v : ℤ) - effectiveBalanceNat x v) updatesB v +
        2 * PinJointKeys.eventSum admS (fun x v => (p v : ℤ) - effectiveBalanceNat x v)
          updatesA v +
        2 * PinJointKeys.eventSum dispS (fun x v => (p v : ℤ) - effectiveBalanceNat x v)
          updatesB v +
        2 * PinJointKeys.eventSum credS (fun x v => (effectiveBalanceNat x v : ℤ) - p v)
          updatesA v +
        3 * PinJointKeys.eventSum credS (fun x v => (effectiveBalanceNat x v : ℤ) - p v)
          updatesB v) =
      (runA.endAmount (fA v) - cA v * u v) + (runB.endAmount (fB v) - cB v * u v) := by
    intro v
    have keyA := branchKey_eq runA pq updatesA readA admS dispS credS (wA pq pulled voters v)
      2 0 2 v (u v)
    have keyB := branchKey_eq runB pq updatesB readB admS dispS credS (wB pq counted voters v)
      1 2 3 v (u v)
    dsimp only at keyA keyB
    have pv : ((balanceAt split v.toNat + u v : ℕ) : ℤ) = p v := by rw [priceEq]
    have congrAdm := fun us => eventSum_congr admS
      (f := fun x w => ((balanceAt split w.toNat + u v : ℕ) : ℤ) - effectiveBalanceNat x w)
      (f' := fun x w => (p w : ℤ) - effectiveBalanceNat x w) us v (fun x => by rw [pv])
    have congrDisp := fun us => eventSum_congr dispS
      (f := fun x w => ((balanceAt split w.toNat + u v : ℕ) : ℤ) - effectiveBalanceNat x w)
      (f' := fun x w => (p w : ℤ) - effectiveBalanceNat x w) us v (fun x => by rw [pv])
    have congrCred := fun us => eventSum_congr credS
      (f := fun x w => (effectiveBalanceNat x w : ℤ) - ((balanceAt split w.toNat + u v : ℕ) : ℤ))
      (f' := fun x w => (effectiveBalanceNat x w : ℤ) - p w) us v (fun x => by rw [pv])
    rw [congrAdm, congrDisp, congrCred] at keyA keyB
    rw [pv] at keyA keyB
    have dispA0 : (0 : ℤ) * PinJointKeys.eventSum dispS
        (fun x v => (p v : ℤ) - effectiveBalanceNat x v) updatesA v = 0 := zero_mul _
    simp only [wA, wB, admS, dispS, credS] at keyA keyB
    simp only [fA, fB, cA, cB, wA, wB, branchCoef, evA, evB, weightA_eq, weightB_eq, admS, dispS,
      credS]
    simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc] at keyA keyB ⊢
    linarith
  -- The ends of each branch, at the joint weights.
  have endsA := branchA_ends (fin := fin) genesis window twoSlots toG fixedS runA U voters pq
    restPart a lost (riseA runA) (fallA runA) voting updatesA shA
    fun v held => cleanA v (Finset.mem_union_right _ held)
  have endsB := branchB_ends (fin := fin) genesis window twoSlots toG fixedS near runB U voters pq
    restPart a lost (riseB runB) (fallB runB) updatesB shB cleanB
  have inflowLe : runA.endAmount (fun z z' => ∑ v ∈ U,
        max (branchCoef (getCurrentEpoch pulled).toNat
          (wA pq pulled voters v) updatesA (evA (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)) +
      runB.endAmount (fun z z' => ∑ v ∈ U, max (branchCoef (getCurrentEpoch counted).toNat
          (wB pq counted voters v) updatesB (evB (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)) ≤
      6 * ∑ v ∈ U, max (runA.endAmount fun z w => (a v z w : ℤ))
        (runB.endAmount fun z w => (a v z w : ℤ)) := by
    set c0 := (getCurrentEpoch split).toNat with hc0
    have weights := fun v => (jointKeyWeights_le window twoSlots genesis toG runA runB pq branchA
      branchB later near shallow voters voting cleanA cleanB v).1
    -- A nonzero inflow reaches only the ends of the split's epoch and the next.
    have guarded : ∀ (v : ValidatorIndex) (z w : ForkedBeaconState preset),
        getCurrentEpoch (ForkedBeaconState.state ⟨.pq, split⟩) ≤ getCurrentEpoch z.state →
        a v z w ≠ 0 → (getCurrentEpoch z.state).toNat = c0 ∨
          (getCurrentEpoch z.state).toNat = c0 + 1 := by
      intro v z w low nonzero
      have lo := UInt64.le_iff_toNat_le.mp low
      have hi : (getCurrentEpoch z.state).toNat < (getCurrentEpoch pulled).toNat := by
        by_contra h
        exact nonzero (guard v z w (by omega))
      dsimp only at lo
      omega
    rw [runA.endAmount_sum U (fun v z z' => max (branchCoef (getCurrentEpoch pulled).toNat
        (wA pq pulled voters v) updatesA (evA (config := config) pq v)
          (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)),
      runB.endAmount_sum U (fun v z z' => max (branchCoef (getCurrentEpoch counted).toNat
        (wB pq counted voters v) updatesB (evB (config := config) pq v)
          (getCurrentEpoch z.state).toNat) 0 * (a v z z' : ℤ)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    set MA := max (max (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) c0)
      (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) (c0 + 1))) 0 with hMA
    set MB := max (max (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v)
        updatesB (evB (config := config) pq v) c0)
      (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) (c0 + 1))) 0 with hMB
    have hA := endAmount_mul_le runA (fun z => branchCoef (getCurrentEpoch pulled).toNat
        (wA pq pulled voters v) updatesA (evA (config := config) pq v)
          (getCurrentEpoch z.state).toNat) (a v) MA fun z w low nonzero => by
      rcases guarded v z w low nonzero with e | e <;> rw [e]
      · exact max_le_max (le_max_left _ _) le_rfl
      · exact max_le_max (le_max_right _ _) le_rfl
    have hB := endAmount_mul_le runB (fun z => branchCoef (getCurrentEpoch counted).toNat
        (wB pq counted voters v) updatesB (evB (config := config) pq v)
          (getCurrentEpoch z.state).toNat) (a v) MB fun z w low nonzero => by
      rcases guarded v z w low nonzero with e | e <;> rw [e]
      · exact max_le_max (le_max_left _ _) le_rfl
      · exact max_le_max (le_max_right _ _) le_rfl
    have x0 := endAmount_nonneg runA (a v)
    have ma : 0 ≤ MA := le_max_right _ _
    have mb : 0 ≤ MB := le_max_right _ _
    have sum : MA + MB ≤ 6 := weights v
    set x := runA.endAmount fun z z' => (a v z z' : ℤ)
    set y := runB.endAmount fun z z' => (a v z z' : ℤ)
    have mx : MA * x ≤ MA * max x y := Int.mul_le_mul_of_nonneg_left (le_max_left _ _) ma
    have my : MB * y ≤ MB * max x y := Int.mul_le_mul_of_nonneg_left (le_max_right _ _) mb
    have total : (MA + MB) * max x y ≤ 6 * max x y :=
      Int.mul_le_mul_of_nonneg_right sum (le_trans x0 (le_max_left _ _))
    linarith
  -- What is lost apart weighs at most nine over both branches, whichever ends it falls on.
  have lostLe : runA.endAmount (fun z z' => ∑ v ∈ U,
        max (-branchCoef (getCurrentEpoch pulled).toNat
          (wA pq pulled voters v) updatesA (evA (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)) +
      runB.endAmount (fun z z' => ∑ v ∈ U, max (-branchCoef (getCurrentEpoch counted).toNat
          (wB pq counted voters v) updatesB (evB (config := config) pq v)
            (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)) ≤
      9 * ∑ v ∈ U, max (runA.endAmount fun z w => (lost v z w : ℤ))
        (runB.endAmount fun z w => (lost v z w : ℤ)) := by
    set c0 := (getCurrentEpoch split).toNat with hc0
    have weights := fun v => (jointKeyWeights_le window twoSlots genesis toG runA runB pq branchA
      branchB later near shallow voters voting cleanA cleanB v).2
    -- Past its last end a branch weighs nothing.
    have lateA : ∀ (v : ValidatorIndex) (e : ℕ), c0 + 2 ≤ e →
        branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
          (evA (config := config) pq v) e = 0 := fun v e high =>
      branchCoef_late _ _ _ _ (by omega) fun x inside => by
        rcases shA with ⟨rfl, -⟩ | ⟨a0, rfl, -, epochA, -⟩
        · simp at inside
        · rw [List.mem_singleton] at inside
          subst inside
          omega
    have lateB : ∀ (v : ValidatorIndex) (e : ℕ), c0 + 3 ≤ e →
        branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
          (evB (config := config) pq v) e = 0 := fun v e high =>
      branchCoef_late _ _ _ _ (by omega) fun x inside => by
        rcases shB with ⟨rfl, -⟩ | ⟨b0, rfl, -, epochB, -⟩ | ⟨b0, b1, rfl, -, epochB0, epochB1, -⟩
        · simp at inside
        · rw [List.mem_singleton] at inside
          subst inside
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> omega
    rw [runA.endAmount_sum U (fun v z z' => max (-branchCoef (getCurrentEpoch pulled).toNat
        (wA pq pulled voters v) updatesA (evA (config := config) pq v)
          (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)),
      runB.endAmount_sum U (fun v z z' => max (-branchCoef (getCurrentEpoch counted).toNat
        (wB pq counted voters v) updatesB (evB (config := config) pq v)
          (getCurrentEpoch z.state).toNat) 0 * (lost v z z' : ℤ)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    set cfA := branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
      (evA (config := config) pq v) with hcfA
    set cfB := branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
      (evB (config := config) pq v) with hcfB
    set MA := max (max (-cfA c0) (-cfA (c0 + 1))) 0 with hMA
    set MB := max (max (max (-cfB c0) (-cfB (c0 + 1))) (-cfB (c0 + 2))) 0 with hMB
    have hA := endAmount_mul_le runA (fun z => -cfA (getCurrentEpoch z.state).toNat) (lost v) MA
      fun z w low _ => by
        have lo := UInt64.le_iff_toNat_le.mp low
        dsimp only at lo ⊢
        have cases : (getCurrentEpoch z.state).toNat = c0 ∨
            (getCurrentEpoch z.state).toNat = c0 + 1 ∨
            c0 + 2 ≤ (getCurrentEpoch z.state).toNat := by omega
        rcases cases with e | e | e
        · rw [e]; omega
        · rw [e]; omega
        · rw [hcfA, lateA v _ e]; omega
    have hB := endAmount_mul_le runB (fun z => -cfB (getCurrentEpoch z.state).toNat) (lost v) MB
      fun z w low _ => by
        have lo := UInt64.le_iff_toNat_le.mp low
        dsimp only at lo ⊢
        have cases : (getCurrentEpoch z.state).toNat = c0 ∨
            (getCurrentEpoch z.state).toNat = c0 + 1 ∨
            (getCurrentEpoch z.state).toNat = c0 + 2 ∨
            c0 + 3 ≤ (getCurrentEpoch z.state).toNat := by omega
        rcases cases with e | e | e | e
        · rw [e]; omega
        · rw [e]; omega
        · rw [e]; omega
        · rw [hcfB, lateB v _ e]; omega
    have x0 := endAmount_nonneg runA (lost v)
    have ma : 0 ≤ MA := le_max_right _ _
    have mb : 0 ≤ MB := le_max_right _ _
    have sum : MA + MB ≤ 9 := weights v
    set x := runA.endAmount fun z z' => (lost v z z' : ℤ)
    set y := runB.endAmount fun z z' => (lost v z z' : ℤ)
    have mx : MA * x ≤ MA * max x y := Int.mul_le_mul_of_nonneg_left (le_max_left _ _) ma
    have my : MB * y ≤ MB * max x y := Int.mul_le_mul_of_nonneg_left (le_max_right _ _) mb
    have total : (MA + MB) * max x y ≤ 9 * max x y :=
      Int.mul_le_mul_of_nonneg_right sum (le_trans x0 (le_max_left _ _))
    linarith
  have sumA : ∑ v ∈ U, runA.endAmount (fA v) = runA.endAmount fun z z' => ∑ v ∈ U, fA v z z' :=
    (runA.endAmount_sum U fA).symm
  have sumB : ∑ v ∈ U, runB.endAmount (fB v) = runB.endAmount fun z z' => ∑ v ∈ U, fB v z z' :=
    (runB.endAmount_sum U fB).symm
  -- The uplift, at the cohort's joint coefficient.
  have upl : ∑ v ∈ U, (-(cA v + cB v) * u v) ≤
      ((pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) := by
    have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
    have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
    have WNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    -- A key with an uplift is in the cohort, which exits before the call's next core.
    have cohortOf : ∀ v, 0 < u v → pinCohortMember pulled fin v.toNat = true := by
      intro v positive
      by_contra outside
      simp only [u, p, pinPrice, outside, ↓reduceIte, Nat.sub_self]
        at positive
      exact Nat.lt_irrefl _ positive
    have notNext : ∀ v, 0 < u v → v ∉ Pn := by
      intro v positive next
      have cohort := cohortOf v positive
      have act := PinBranchDrift.active_of_coreSetAt pq wfP next
      obtain ⟨val, found, live⟩ := isActiveAt_eq_true_iff.mp act
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      unfold pinCohortMember at cohort
      simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at cohort
      have exitLt := UInt64.lt_iff_toNat_lt.mp live.2
      rw [WNat] at exitLt
      omega
    -- The first update of each branch reads the split's next core.
    have depthNat : pinDepth pulled fin = (getCurrentEpoch pulled).toNat + 2 -
        (getCurrentEpoch fin).toNat := rfl
    have coeff5 := five_le_pinCohortCoeff (pinDepth pulled fin)
    have voterCur : ∀ v, (!decide (v ∈ voters) || decide (v ∈ Pc)) = true := fun v => by
      by_cases h : v ∈ voters
      · simp [h, voting h]
      · simp [h]
    have otherIn : ∀ v ∈ O, v ∉ voters ∧
        (v ∈ Cc ∨ v ∈ coreSetAt counted pq (getPreviousEpoch counted)) := fun v member => by
      refine ⟨(Finset.mem_sdiff.mp member).2, ?_⟩
      have := quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp member).1
      simpa [Finset.mem_union] using this
    have each : ∀ v ∈ U, -(cA v + cB v) * (u v : ℤ) ≤
        (pinCohortCoeff (pinDepth pulled fin) : ℤ) * u v := by
      intro v _
      rcases Nat.eq_zero_or_pos (u v) with zero | positive
      · simp [zero]
      refine Int.mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
      have next : decide (v ∈ Pn) = false := by simpa using notNext v positive
      have vc := voterCur v
      rcases shA with ⟨rfl, shortA⟩ | ⟨a0, rfl, twoA, epochA, readA0, writtenA0, credA0⟩ <;>
        rcases shB with ⟨rfl, shortB⟩ | ⟨b0, rfl, twoB, epochB, readB0, writtenB0, credB0⟩ |
          ⟨b0, b1, rfl, threeB, epochB0, epochB1, readB0, writtenB0, readB1, writtenB1, credB0,
            credB1⟩
      · -- No update on either branch.
        have bound := uplift_no_update (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ voters))
          (decide (v ∈ O)) (decide (v ∈ Cc)) vc
        simp only [cA, cB, wA, wB, List.map_nil, List.sum_nil, add_zero] at bound ⊢
        simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc, next] at bound ⊢
        omega
      · -- Depth 3, the counted state after the call: B's one update reads the call's core.
        have kept : coreSetAt counted pq (getPreviousEpoch counted) = Pc := by
          have k1 : coreSetAt counted pq (getPreviousEpoch counted) =
              coreSetAt split pq (getCurrentEpoch split + 1) := by
            rw [← readB0]
            exact branchB.read_zero (by simp)
          have k2 : Pc = coreSetAt split pq (getCurrentEpoch split + 1) := by
            have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
            have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 :=
              by rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
            rw [hPc, coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by omega)]
            exact coreSetAt_kept window pq runA (hi := (getCurrentEpoch pulled).toNat)
              (fun E lo hi => by rw [nextNat]; omega) le_rfl
          rw [k1, k2]
        have credIn : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pc := fun w h => by
          rw [← kept, ← readB0]; exact (Finset.mem_filter.mp h).1
        have evEq := evB_eq (v := v) (readB0.trans kept) writtenB0 (config := config)
        have bound := uplift_depth3 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ voters))
          (decide (v ∈ Cc)) (decide (v ∈ O)) (decide (v ∈ PinJointKeys.creditedAt pq b0)) vc
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rw [kept] at inC
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq b0
            · simp [h, credIn v h, credB0 v h]
            · simp [h])
        have three : 6 ≤ pinCohortCoeff (pinDepth pulled fin) := by
          unfold pinCohortCoeff; split_ifs <;> omega
        simp only [cA, cB, wA, wB, List.map_nil, List.sum_nil, add_zero, List.map_cons,
          List.sum_cons, evEq] at bound ⊢
        simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc, next] at bound ⊢
        linarith
      · omega
      · omega
      · -- Depth 4, the counted state in the call's epoch.
        have kA := branchA.read_zero (by simp)
        have kB := branchB.read_zero (by simp)
        simp only [List.getElem_cons_zero] at kA kB
        have same : coreSetAt counted pq (getPreviousEpoch counted) = Pp := by
          rw [← readB0, kB, ← kA, readA0]
        have credInA : ∀ w ∈ PinJointKeys.creditedAt pq a0, w ∈ Pp := fun w h => by
          rw [← readA0]; exact (Finset.mem_filter.mp h).1
        have credInB : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pp := fun w h => by
          rw [← same, ← readB0]; exact (Finset.mem_filter.mp h).1
        have evEqA := evA_eq (v := v) readA0 writtenA0 (config := config)
        have evEqB := evB_eq (v := v) (readB0.trans same) writtenB0 (config := config)
        have bound := uplift_depth4_same (decide (v ∈ Pp)) (decide (v ∈ Pc))
          (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
          (decide (v ∈ PinJointKeys.creditedAt pq a0)) (decide (v ∈ PinJointKeys.creditedAt pq b0))
          vc
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq a0
            · simp [h, credInA v h, (credA0 v h).1]
            · simp [h])
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rw [same] at inC
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq b0
            · simp [h, credInB v h, credB0 v h]
            · simp [h])
        have four : pinCohortCoeff (pinDepth pulled fin) = 8 := by
          unfold pinCohortCoeff; split_ifs <;> omega
        simp only [cA, cB, wA, wB, List.map_nil, List.sum_nil, add_zero, List.map_cons,
          List.sum_cons, evEqA, evEqB] at bound ⊢
        simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc, next] at bound ⊢
        rw [four]
        push_cast
        linarith
      · -- Depth 4, the counted state after the call.
        have kA := branchA.read_zero (by simp)
        have kB := branchB.read_zero (by simp)
        simp only [List.getElem_cons_zero] at kA kB
        have sameK : coreSetAt split pq (getCurrentEpoch split + 1) = Pp := by
          rw [← kA, readA0]
        have credInA : ∀ w ∈ PinJointKeys.creditedAt pq a0, w ∈ Pp := fun w h => by
          rw [← readA0]; exact (Finset.mem_filter.mp h).1
        have credInB0 : ∀ w ∈ PinJointKeys.creditedAt pq b0, w ∈ Pp := fun w h => by
          rw [← sameK, ← readB0]; exact (Finset.mem_filter.mp h).1
        have credInB1 : ∀ w ∈ PinJointKeys.creditedAt pq b1,
            w ∈ coreSetAt counted pq (getPreviousEpoch counted) := fun w h => by
          rw [← readB1]; exact (Finset.mem_filter.mp h).1
        have evEqA := evA_eq (v := v) readA0 writtenA0 (config := config)
        have evEqB0 := evB_eq (v := v) (readB0.trans sameK) writtenB0 (config := config)
        have evEqB1 := evB_eq (v := v) readB1 writtenB1 (config := config)
        have bound := uplift_depth4 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ voters))
          (decide (v ∈ coreSetAt counted pq (getPreviousEpoch counted))) (decide (v ∈ Cc))
          (decide (v ∈ O)) (decide (v ∈ PinJointKeys.creditedAt pq a0))
          (decide (v ∈ PinJointKeys.creditedAt pq b0)) (decide (v ∈ PinJointKeys.creditedAt pq b1))
          vc
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq a0
            · simp [h, credInA v h, (credA0 v h).1]
            · simp [h])
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq b0
            · simp [h, credInB0 v h, (credB0 v h).1, (credB0 v h).2]
            · simp [h])
          (by
            by_cases h : v ∈ PinJointKeys.creditedAt pq b1
            · simp [h, credInB1 v h, credB1 v h]
            · simp [h])
        have four : pinCohortCoeff (pinDepth pulled fin) = 8 := by
          unfold pinCohortCoeff; split_ifs <;> omega
        simp only [cA, cB, wA, wB, List.map_nil, List.sum_nil, add_zero, List.map_cons,
          List.sum_cons, evEqA, evEqB0, evEqB1] at bound ⊢
        simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc, next] at bound ⊢
        rw [four]
        push_cast
        linarith
    -- The keys' uplift is within the cohort's.
    have upliftLe : ∑ v ∈ U, u v ≤ pinUplift split pulled fin := by
      have filtered : ∑ v ∈ U, u v =
          ∑ v ∈ U.filter (fun v => pinCohortMember pulled fin v.toNat = true), u v :=
        (Finset.sum_filter_of_ne fun v _ nonzero => cohortOf v (Nat.pos_of_ne_zero nonzero)).symm
      rw [filtered]
      unfold pinUplift
      have price : ∀ v : ValidatorIndex, u v =
          pinPrice split pulled fin (UInt64.ofNat v.toNat) - balanceAt split v.toNat := fun v => by
        simp only [u, p, UInt64.ofNat_toNat]
      simp only [price]
      refine voters_sum_le
        (fun i => pinPrice split pulled fin (UInt64.ofNat i) - balanceAt split i)
        fun v member => ?_
      have cohort := (Finset.mem_filter.mp member).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, cohort⟩
      unfold pinCohortMember at cohort
      cases found : pulled.validators.data[v.toNat]? with
      | none => simp [found] at cohort
      | some _ => exact (Array.getElem?_eq_some_iff.mp found).1
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum]
    push_cast
    exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast upliftLe) (Int.natCast_nonneg _)
  -- Assemble.
  have keys := Finset.sum_congr rfl fun v (_ : v ∈ U) => perKey v
  have rhs : ∑ v ∈ U, ((runA.endAmount (fA v) - cA v * u v) +
      (runB.endAmount (fB v) - cB v * u v)) =
      (runA.endAmount fun z z' => ∑ v ∈ U, fA v z z') - ∑ v ∈ U, cA v * u v +
        ((runB.endAmount fun z z' => ∑ v ∈ U, fB v z z') - ∑ v ∈ U, cB v * u v) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sumA, sumB]
  rw [rhs, Finset.sum_add_distrib] at keys
  simp only [admS, dispS, credS, fA, fB] at keys
  have turnP : coreTurnoverAt p pulled pq =
      3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc) := rfl
  have turnB : pinTurnover pulled pq =
      3 * stake (fun v => balanceAt pulled v.toNat) (Pp \ Pc) +
        2 * stake (fun v => balanceAt pulled v.toNat) (Pc \ Pn) +
        stake (fun v => balanceAt pulled v.toNat) (Pn \ Pc) := rfl
  rw [turnP, turnB]
  have uSplit : ∑ v ∈ U, (-(cA v + cB v) * u v) =
      -∑ v ∈ U, cA v * u v - ∑ v ∈ U, cB v * u v := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  push_cast at identity endsA endsB upl ⊢
  linarith

/-- **Nine times the larger gap sum of each joint key fits the finalized state's charges.**

Along a run from the finalized state one end at most reads a key's gap, and `PinCapGap` prices it.

The excess pays it, or the bridge's exposure if the key's balance starts below the band. -/
theorem gapTerm_le {g : ForkedBeaconState preset}
    {fin split pulled counted : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    (history : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each state from the finalized one up to the call's epoch has its registry within the limit.
    (within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit)
    (U : Finset ValidatorIndex) :
    9 * ∑ v ∈ U, max
        (runA.endAmount fun z w => (PinCapGap.gapRead ⟨.pq, fin⟩ z w v.toNat : ℤ))
        (runB.endAmount fun z w => (PinCapGap.gapRead ⟨.pq, fin⟩ z w v.toNat : ℤ)) ≤
      ((12 * StakeFall.registrySweepExcess ⟨.pq, fin⟩ + pinBridgeBound pulled fin : ℕ) : ℤ) := by
  have amounts : ∀ {x y : ForkedBeaconState preset} (run : Run config checks x y) (i : ℕ),
      run.endAmount (fun z w => (PinCapGap.gapRead ⟨.pq, fin⟩ z w i : ℤ)) =
        (PinCapGap.runGap ⟨.pq, fin⟩ i run : ℤ) := by
    intro x y run i
    induction run with
    | nil => simp only [Run.endAmount, PinCapGap.runGap, Nat.cast_zero]
    | snoc pre step ih =>
      simp only [Run.endAmount, PinCapGap.runGap, Nat.cast_add, ih]
      congr 1
      cases step with
      | block => rfl
      | slot => simp only [Step.endAmount, PinCapGap.stepGap]; split <;> simp
  let gap := fun v : ValidatorIndex => max (PinCapGap.runGap ⟨.pq, fin⟩ v.toNat runA)
    (PinCapGap.runGap ⟨.pq, fin⟩ v.toNat runB)
  have cast : ∑ v ∈ U, max
        (runA.endAmount fun z w => (PinCapGap.gapRead ⟨.pq, fin⟩ z w v.toNat : ℤ))
        (runB.endAmount fun z w => (PinCapGap.gapRead ⟨.pq, fin⟩ z w v.toNat : ℤ)) =
      ((∑ v ∈ U, gap v : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [amounts, amounts, ← Nat.cast_max]
  rw [cast]
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  dsimp only at finSplit splitPulled
  unfold pinDepth at depth
  -- Each branch reads a key's gap within the charges of the finalized state.
  have branch : ∀ {last : BeaconState preset .pq} (_ : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩),
      (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 → ∀ v : ValidatorIndex,
      9 * PinCapGap.runGap ⟨.pq, fin⟩ v.toNat ‹Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩› ≤
          12 * StakeFall.openingSweepExcessAt ⟨.pq, fin⟩ v.toNat +
            12 * PinCapGap.openDeficit ⟨.pq, fin⟩ v.toNat ∧
        (PinCapGap.runGap ⟨.pq, fin⟩ v.toNat ‹Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩› ≠ 0 →
          PinCapGap.liveAt ⟨.pq, fin⟩ v.toNat = true ∧ v.toNat < fin.validators.data.size) := by
    intro last run high v
    have nine := PinCapGap.nine_runGap_le genesis (Nat.le_refl _) history (fromFin.append run)
      bands caps activation quarter aligned params (by dsimp only; omega)
      (fun z toZ before => within z toZ (by
        have := UInt64.lt_iff_toNat_lt.mp before
        dsimp only at this
        omega)) v
    have split := PinCapGap.runGap_append ⟨.pq, fin⟩ v.toNat fromFin run
    exact ⟨by omega, fun nonzero =>
      PinCapGap.live_of_runGap (Nat.le_refl _) (fromFin.append run) (by omega)⟩
  have each : ∀ v ∈ U, 9 * gap v ≤ if PinCapGap.liveAt ⟨.pq, fin⟩ v.toNat = true ∧
        v.toNat < fin.validators.data.size then
      12 * StakeFall.openingSweepExcessAt ⟨.pq, fin⟩ v.toNat +
        12 * PinCapGap.openDeficit ⟨.pq, fin⟩ v.toNat else 0 := by
    intro v _
    obtain ⟨a, liveA⟩ := branch runA (by omega) v
    obtain ⟨b, liveB⟩ := branch runB near v
    split
    · simp only [gap]; omega
    · rename_i dead
      have zeroA : PinCapGap.runGap ⟨.pq, fin⟩ v.toNat runA = 0 := by
        by_contra nonzero; exact dead (liveA nonzero)
      have zeroB : PinCapGap.runGap ⟨.pq, fin⟩ v.toNat runB = 0 := by
        by_contra nonzero; exact dead (liveB nonzero)
      simp only [gap, zeroA, zeroB]
      omega
  -- The live keys of the finalized state, by position.
  let live := (Finset.range fin.validators.data.size).filter
    fun i => PinCapGap.liveAt ⟨.pq, fin⟩ i = true
  have positions : ∑ v ∈ U, 9 * gap v ≤ ∑ i ∈ live,
      (12 * StakeFall.openingSweepExcessAt ⟨.pq, fin⟩ i +
        12 * PinCapGap.openDeficit ⟨.pq, fin⟩ i) := by
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.sum_filter]
    exact voters_sum_le (fun i => 12 * StakeFall.openingSweepExcessAt ⟨.pq, fin⟩ i +
      12 * PinCapGap.openDeficit ⟨.pq, fin⟩ i) fun v member => by
        obtain ⟨-, alive, inside⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside, alive⟩
  have excess : ∑ i ∈ live, 12 * StakeFall.openingSweepExcessAt ⟨.pq, fin⟩ i ≤
      12 * StakeFall.registrySweepExcess ⟨.pq, fin⟩ := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  -- An open deficit of a live key is in the envelope, whose exposure holds it.
  have deficits : ∑ i ∈ live, 12 * PinCapGap.openDeficit ⟨.pq, fin⟩ i ≤
      pinBridgeBound pulled fin := by
    have izar : Fork.izar ≤ .pq := by decide
    unfold pinBridgeBound
    rw [ite_eq_left izar, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum_of_ne_zero (t := pinBridgeEnvelope pulled fin)
      fun i member nonzero => ?_).trans (Finset.sum_le_sum fun i member => ?_)
    · obtain ⟨inside, alive⟩ := Finset.mem_filter.mp member
      refine Finset.mem_filter.mpr ⟨inside, ?_, .inr ?_⟩
      · unfold PinCapGap.liveAt at alive
        cases found : fin.validators.data[i]? with
        | none => simp [found] at alive
        | some w => simpa [found] using alive
      · by_contra closed
        apply nonzero
        have same : effectiveAt (⟨.pq, fin⟩ : ForkedBeaconState preset) i -
            actualBalanceAt ⟨.pq, fin⟩ i = pinOriginDeficit fin i := rfl
        simp [PinCapGap.openDeficit, same, closed]
    · have le : PinCapGap.openDeficit ⟨.pq, fin⟩ i ≤ pinOriginDeficit fin i := by
        have same : effectiveAt (⟨.pq, fin⟩ : ForkedBeaconState preset) i -
            actualBalanceAt ⟨.pq, fin⟩ i = pinOriginDeficit fin i := rfl
        unfold PinCapGap.openDeficit
        rw [same]
        split <;> omega
      unfold pinBridgeExposure
      omega
  rw [Finset.sum_add_distrib] at positions
  rw [← Finset.mul_sum] at positions
  exact_mod_cast positions.trans (Nat.add_le_add excess deficits)

/-- **From PQ, the falls at an end of a branch fit its falls and the gaps of its keys.**

Each key that rises or falls there is active within the window that the finalized state fixes.

So the finalized state holds it, as the gap's reading needs. -/
theorem gap_fall {g : ForkedBeaconState preset} {b split fin last : BeaconState preset .pq}
    {windowEnd : Epoch} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixedB : windowEnd ≤ activityFixedEpoch b) (fixedFin : windowEnd ≤ activityFixedEpoch fin)
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) {z : BeaconState preset .pq}
    {w : ForkedBeaconState preset} (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (member : run.Contains (Step.slot computed))
    (cross : getCurrentEpoch z < getCurrentEpoch w.state) (within : z.RegistryWithinLimit)
    (C : Finset ValidatorIndex)
    (risers : ∀ v ∈ C, pinUpcomingAt z windowEnd v.toNat = true)
    (clean : ∀ v ∈ C,
      ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) :
    ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat -
        PinCapGap.gapRead ⟨.pq, fin⟩ ⟨.pq, z⟩ w v.toNat) ≤
      (pinEndGainLoss config z fin windowEnd).falls := by
  obtain ⟨pre, -, -⟩ := Run.contains_split run (Step.slot computed) member
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
  have noWrap : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch w.state).toNat_lt
    dsimp only at crossNat stepSucc
    omega
  refine (PinBranchDrift.end_bounds (anc := fin) genesis bands withdrawDelay caps activation window
    delays order quarter aligned params toB toSplit hysteresis startSlot splitEpoch fixedB run
    computed member cross within).2 C (fun v key => ?_) risers clean
  obtain ⟨ep, -, high, active⟩ := PinBranchDrift.pinUpcomingAt_active noWrap (risers v key)
  rw [activeKept_of_chainSteps_of_pq (fromFin.append pre).chainSteps
    (show Fork.izar ≤ Fork.pq by decide) ep (UInt64.le_trans high fixedFin) v.toNat] at active
  obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- **With no inflow split off, one call's drift and bridge are at most its branches' kept ends.**

`jointDrift_le_ends` with no inflow: each end charges its whole kept rise.

`PinBranchDrift.end_bounds` bounds the risers' rise at every end.

Drops to lowered maxima add the finalized state's excess and the bridge's bound, `gapTerm_le`. -/
theorem jointDrift_le_keptEnds {g : ForkedBeaconState preset}
    {b split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixedB : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch b)
    (fixedS : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split)
    (fixedFin : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch fin)
    (history : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit)
    (pq : .pq ≤ Fork.pq) (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false)
    {updatesA updatesB : List (BeaconState preset .pq)}
    {departedA slashedA departedB slashedB : Finset ValidatorIndex}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (creditsA : PinCreditsClassified pq split pulled updatesA departedA slashedA)
    (creditsB : PinCreditsClassified pq split counted updatesB departedB slashedB) :
    ∃ (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
      (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.keptRise)
            jointRiseA runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.keptRise)
            (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) +
        ((12 * StakeFall.registrySweepExcess ⟨.pq, fin⟩ + pinBridgeBound pulled fin : ℕ) : ℤ)
        := by
  -- Each risers' rise at an end of a branch is at most the end's kept rise.
  have rise : ∀ {last : BeaconState preset .pq}, (getCurrentEpoch last).toNat ≤
      (getCurrentEpoch pulled).toNat + 1 → ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - 0) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).keptRise := by
    intro last high run z w computed member crossing V risers
    obtain ⟨pre, post, -⟩ := Run.contains_split run (Step.slot computed) member
    have wLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have zLt := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at wLe
    have registry := within ⟨.pq, z⟩ ⟨fromFin.append pre⟩ (by dsimp only; omega)
    simpa only [Nat.sub_zero] using (PinBranchDrift.end_bounds genesis bands withdrawDelay caps
      activation window delays order quarter aligned params toB toSplit hysteresis startSlot
      splitEpoch fixedB run computed member crossing registry (anc := fin)).1 V risers
  -- Each faller's fall is its share of the end's falls and its gap.
  have fall : ∀ {last : BeaconState preset .pq}, (getCurrentEpoch last).toNat ≤
      (getCurrentEpoch pulled).toNat + 1 → ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat -
            PinCapGap.gapRead ⟨.pq, fin⟩ ⟨.pq, z⟩ w v.toNat) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls := by
    intro last high run z w computed member crossing C risers clean
    obtain ⟨pre, post, -⟩ := Run.contains_split run (Step.slot computed) member
    have wLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have zLt := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at wLe
    exact gap_fall genesis bands withdrawDelay caps activation window delays order quarter aligned
      params toB toSplit hysteresis startSlot splitEpoch fixedB fixedFin fromFin run computed member
      crossing (within ⟨.pq, z⟩ ⟨fromFin.append pre⟩ (by dsimp only; omega)) C risers clean
  obtain ⟨runA, runB, joint⟩ := jointDrift_le_ends genesis window twoSlots (toB.append toSplit)
    fixedS finSplit later near shallow pq voters voting cleanA cleanB branchA branchB creditsA
    creditsB (fun _ => (·.keptRise)) (fun _ _ _ => 0)
    (fun v z w => PinCapGap.gapRead ⟨.pq, fin⟩ z w v.toNat) (fun _ _ _ _ => rfl)
    (rise (by omega)) (rise near) (fall (by omega)) (fall near)
  refine ⟨runA, runB, ?_⟩
  have gaps := gapTerm_le genesis bands caps activation quarter aligned params history fromFin runA
    runB near depth within (jointKeys config pq pulled counted fin voters updatesA updatesB)
  have zero : ∀ {x y : ForkedBeaconState preset} (run : Run config checks x y),
      run.endAmount (fun _ _ => (0 : ℤ)) = 0 := fun run => by
    simpa using run.endAmount_const_mul 0 (fun _ _ => 0)
  simp only [PinBranchDrift.runEndPartWeightedAt_const, Nat.cast_zero, zero, max_self,
    Finset.sum_const_zero,
    mul_zero, add_zero] at joint
  linarith

end PinJointRun

end EthLib.Consensus.Models.Network
