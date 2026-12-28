module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
-- The private facts about one branch's weights and about the keys of the updates.
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun

/-!
# One call's drift and ledger bridge, as the moves of its keys

The drift and the bridge weigh each key's moves at the ends of the two branch runs.

Here each key's rises and falls on a branch count at the largest weight that it has there.

`moveKeyWeights` in `PinMoveWeights.lean` bounds those weights.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJointRun

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A key's weights at the first two ends of the call's branch, as one maximum with `0`. -/
def topTwo (coef : ℕ → ℤ) (e : ℕ) : ℤ := max (max (coef e) (coef (e + 1))) 0

/-- A key's weights at the first three ends of the counted branch, as one maximum with `0`. -/
def topThree (coef : ℕ → ℤ) (e : ℕ) : ℤ :=
  max (max (max (coef e) (coef (e + 1))) (coef (e + 2))) 0

/-- A key's weight on the call's branch, by the epoch of the end. -/
noncomputable def moveCoefA (config : Config) (pq : .pq ≤ Fork.pq)
    (pulled : BeaconState preset .pq) (voters : Finset ValidatorIndex)
    (updates : List (BeaconState preset .pq)) (v : ValidatorIndex) : ℕ → ℤ :=
  branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updates
    (evA (config := config) pq v)

/-- A key's weight on the counted branch, by the epoch of the end. -/
noncomputable def moveCoefB (config : Config) (pq : .pq ≤ Fork.pq)
    (counted : BeaconState preset .pq) (voters : Finset ValidatorIndex)
    (updates : List (BeaconState preset .pq)) (v : ValidatorIndex) : ℕ → ℤ :=
  branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updates
    (evB (config := config) pq v)

/-- A key's weighted moves along a run are at most its rises and falls at the largest weights. -/
theorem endAmount_coef_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (coef : ℕ → ℤ) (i : ℕ) {rise fall : ℤ}
    (bound : ∀ e, (getCurrentEpoch x.state).toNat ≤ e →
      max (coef e) 0 ≤ rise ∧ max (-coef e) 0 ≤ fall) :
    run.endAmount (fun z w => coef (getCurrentEpoch z.state).toNat * keyEndMove i z w) ≤
      rise * run.keyEndRise i + fall * run.keyEndFall i := by
  have split := run.endAmount_mono_of_le
    (fun z w => coef (getCurrentEpoch z.state).toNat * keyEndMove i z w)
    (fun z w => max (coef (getCurrentEpoch z.state).toNat) 0 *
        ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ) +
      max (-coef (getCurrentEpoch z.state).toNat) 0 *
        ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ)) fun z w => by
    have up := Int.mul_le_mul_of_nonneg_right
      (le_max_left (coef (getCurrentEpoch z.state).toNat) 0)
      (Int.natCast_nonneg (effectiveAt w i - effectiveAt z i))
    have down := Int.mul_le_mul_of_nonneg_right
      (le_max_left (-coef (getCurrentEpoch z.state).toNat) 0)
      (Int.natCast_nonneg (effectiveAt z i - effectiveAt w i))
    unfold keyEndMove
    linarith
  rw [run.endAmount_add] at split
  have rises := endAmount_mul_le run (fun z => coef (getCurrentEpoch z.state).toNat)
    (fun z w => effectiveAt w i - effectiveAt z i) rise fun z _ low _ =>
      (bound _ (UInt64.le_iff_toNat_le.mp low)).1
  have falls := endAmount_mul_le run (fun z => -coef (getCurrentEpoch z.state).toNat)
    (fun z w => effectiveAt z i - effectiveAt w i) fall fun z _ low _ =>
      (bound _ (UInt64.le_iff_toNat_le.mp low)).2
  rw [run.keyEndRise_eq_endAmount, run.keyEndFall_eq_endAmount]
  linarith

/-- The largest weights of the call's branch bound its weight at every end. -/
theorem coefA_le (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} {split pulled : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (voters : Finset ValidatorIndex) (v : ValidatorIndex) (e : ℕ)
    (low : (getCurrentEpoch split).toNat ≤ e) :
    max (moveCoefA config pq pulled voters updates v e) 0 ≤
        topTwo (moveCoefA config pq pulled voters updates v) (getCurrentEpoch split).toNat ∧
      max (-moveCoefA config pq pulled voters updates v e) 0 ≤
        topTwo (-moveCoefA config pq pulled voters updates v) (getCurrentEpoch split).toNat := by
  have shape := shapeA window twoSlots toG runA pq branch shallow
  simp only [topTwo, Pi.neg_apply]
  have cases : e = (getCurrentEpoch split).toNat ∨ e = (getCurrentEpoch split).toNat + 1 ∨
      (getCurrentEpoch split).toNat + 2 ≤ e := by omega
  rcases cases with rfl | rfl | high
  · constructor <;> omega
  · constructor <;> omega
  · have zero : moveCoefA config pq pulled voters updates v e = 0 :=
      branchCoef_late _ _ _ _ (by omega) fun x inside => by
        rcases shape with ⟨rfl, -⟩ | ⟨a0, rfl, -, epochA, -⟩
        · simp at inside
        · rw [List.mem_singleton] at inside
          subst inside
          omega
    rw [zero]
    constructor <;> omega

/-- The largest weights of the counted branch bound its weight at every end. -/
theorem coefB_le (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} {split counted : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (shallow : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (voters : Finset ValidatorIndex) (v : ValidatorIndex) (e : ℕ)
    (low : (getCurrentEpoch split).toNat ≤ e) :
    max (moveCoefB config pq counted voters updates v e) 0 ≤
        topThree (moveCoefB config pq counted voters updates v) (getCurrentEpoch split).toNat ∧
      max (-moveCoefB config pq counted voters updates v e) 0 ≤
        topThree (-moveCoefB config pq counted voters updates v)
          (getCurrentEpoch split).toNat := by
  have shape := shapeB window twoSlots toG runB pq branch shallow
  simp only [topThree, Pi.neg_apply]
  have cases : e = (getCurrentEpoch split).toNat ∨ e = (getCurrentEpoch split).toNat + 1 ∨
      e = (getCurrentEpoch split).toNat + 2 ∨ (getCurrentEpoch split).toNat + 3 ≤ e := by omega
  rcases cases with rfl | rfl | rfl | high
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · have zero : moveCoefB config pq counted voters updates v e = 0 :=
      branchCoef_late _ _ _ _ (by omega) fun x inside => by
        rcases shape with ⟨rfl, -⟩ | ⟨b0, rfl, -, epochB, -⟩ |
          ⟨b0, b1, rfl, -, epochB0, epochB1, -⟩
        · simp at inside
        · rw [List.mem_singleton] at inside
          subst inside
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> omega
    rw [zero]
    constructor <;> omega

/-- A branch's coefficient is zero without a drift weight or an event. -/
private theorem branchCoef_eq_zero {L : ℕ} {w : ℤ} {updates : List (BeaconState preset .pq)}
    {ev : BeaconState preset .pq → ℤ} (weight : w = 0) (events : ∀ x ∈ updates, ev x = 0) :
    branchCoef L w updates ev = 0 := by
  funext e
  have sum : (updates.map fun x => if e < (getCurrentEpoch x).toNat + 1 then ev x else 0).sum =
      0 := by
    refine List.sum_eq_zero fun y member => ?_
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    simp [events x inside]
  rw [branchCoef, sum, weight]
  simp

/-- A key with a weight on the call's branch is in a core that the call's state holds. -/
theorem moveCoefA_eq_zero (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} {split pulled : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) {v : ValidatorIndex}
    (out : v ∉ heldCoreSets pulled pq) : moveCoefA config pq pulled voters updates v = 0 := by
  have shape := shapeA window twoSlots toG runA pq branch shallow
  refine branchCoef_eq_zero (wA_eq_zero fun member => ?_) fun x inside => ?_
  · rcases Finset.mem_union.mp member with held | voter
    · exact out held
    · exact out (by
        simp only [heldCoreSets, Finset.mem_union]
        exact .inl (.inr (voting voter)))
  · rcases shape with ⟨rfl, -⟩ | ⟨a0, rfl, -, -, readEq, writtenEq⟩
    · simp at inside
    · rw [List.mem_singleton] at inside
      subst inside
      simp only [heldCoreSets, Finset.mem_union, not_or] at out
      rw [evA_eq readEq writtenEq]
      simp [eventA, out.1.1, out.1.2, PinJoint.bit]

/-- A key with a weight on the counted branch is in a core that its updates read or write. -/
theorem moveCoefB_eq_zero (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} {split counted : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (pq : .pq ≤ Fork.pq) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (shallow : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 3)
    {voters : Finset ValidatorIndex} {v : ValidatorIndex}
    (out : v ∉ coreSetAt split pq (getCurrentEpoch split + 1) ∪
      (coreSetAt counted pq (getPreviousEpoch counted) ∪
        coreSetAt counted pq (getCurrentEpoch counted))) :
    moveCoefB config pq counted voters updates v = 0 := by
  have shape := shapeB window twoSlots toG runB pq branch shallow
  simp only [Finset.mem_union, not_or] at out
  obtain ⟨atSplit, atPrevious, atCurrent⟩ := out
  refine branchCoef_eq_zero (wB_eq_zero fun member => ?_) fun x inside =>
    evB_eq_zero fun member => ?_
  · rcases Finset.mem_union.mp member with voter | held
    · have := quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp voter).1
      simp only [Finset.mem_union] at this
      tauto
    · exact atCurrent held
  · rcases shape with ⟨rfl, -⟩ | ⟨b0, rfl, -, -, readEq, writtenEq⟩ |
      ⟨b0, b1, rfl, -, -, -, readB0, writtenB0, readB1, writtenB1⟩
    · simp at inside
    · rw [List.mem_singleton] at inside
      subst inside
      rw [readEq, writtenEq] at member
      simp only [Finset.mem_union] at member
      tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · rw [readB0, writtenB0] at member
        simp only [Finset.mem_union] at member
        tauto
      · rw [readB1, writtenB1] at member
        simp only [Finset.mem_union] at member
        tauto

/-- **One call's drift and ledger bridge are at most its keys' weighted rises and falls.**

From PQ within depth 4, take a split between the call's finalized state and the call.

Branch A runs to the call's state and branch B to the counted state.

Each key's rises and falls on a branch count at its largest weight there.

The cohort's uplift adds `pinCohortCoeff` times itself.

The runs are the branches' ledger witnesses. -/
theorem jointDrift_le_moves {g : ForkedBeaconState preset}
    {split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (toG : Run config checks g ⟨.pq, split⟩)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (pq : .pq ≤ Fork.pq) (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    {updatesA updatesB : List (BeaconState preset .pq)}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB) :
    ∃ (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
      (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) +
        ∑ v ∈ jointKeys config pq pulled counted fin voters updatesA updatesB,
          (topTwo (moveCoefA config pq pulled voters updatesA v)
                (getCurrentEpoch split).toNat * runA.keyEndRise v.toNat +
            topTwo (-moveCoefA config pq pulled voters updatesA v)
                (getCurrentEpoch split).toNat * runA.keyEndFall v.toNat) +
        ∑ v ∈ jointKeys config pq pulled counted fin voters updatesA updatesB,
          (topThree (moveCoefB config pq counted voters updatesB v)
                (getCurrentEpoch split).toNat * runB.keyEndRise v.toNat +
            topThree (-moveCoefB config pq counted voters updatesB v)
                (getCurrentEpoch split).toNat * runB.keyEndFall v.toNat) := by
  obtain ⟨runA, readA⟩ := branch_witness pq branchA
  obtain ⟨runB, readB⟩ := branch_witness pq branchB
  refine ⟨runA, runB, ?_⟩
  have shA := shapeA window twoSlots toG runA pq branchA shallow
  have shB := shapeB window twoSlots toG runB pq branchB (by omega)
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
  let popS : BeaconState preset .pq → Finset ValidatorIndex := updatePopped config pq
  let Kc := ((Finset.range pulled.validators.data.size).filter
    fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat
  let E := PinJointKeys.unionOf admS updatesA ∪ PinJointKeys.unionOf admS updatesB ∪
    PinJointKeys.unionOf popS updatesB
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
    simp only [E, Finset.mem_union]; exact .inl (.inl m)
  have eB1 : PinJointKeys.unionOf admS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inr m)
  have eB2 : PinJointKeys.unionOf popS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inr m
  have bridge := PinJointKeys.pinLedgerBridge_le pq p updatesA updatesB U
    (inE admS updatesA eA1) (inE admS updatesB eB1) (inE popS updatesB eB2)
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
        2 * PinJointKeys.eventSum popS (fun x v => (p v : ℤ) - effectiveBalanceNat x v)
          updatesB v) =
      (runA.endAmount (fA v) - cA v * u v) + (runB.endAmount (fB v) - cB v * u v) := by
    intro v
    have keyA := branchKey_eq runA pq updatesA readA admS popS (wA pq pulled voters v)
      2 0 v (u v)
    have keyB := branchKey_eq runB pq updatesB readB admS popS (wB pq counted voters v)
      1 2 v (u v)
    dsimp only at keyA keyB
    have pv : ((balanceAt split v.toNat + u v : ℕ) : ℤ) = p v := by rw [priceEq]
    have congrAdm := fun us => eventSum_congr admS
      (f := fun x w => ((balanceAt split w.toNat + u v : ℕ) : ℤ) - effectiveBalanceNat x w)
      (f' := fun x w => (p w : ℤ) - effectiveBalanceNat x w) us v (fun x => by rw [pv])
    have congrPop := fun us => eventSum_congr popS
      (f := fun x w => ((balanceAt split w.toNat + u v : ℕ) : ℤ) - effectiveBalanceNat x w)
      (f' := fun x w => (p w : ℤ) - effectiveBalanceNat x w) us v (fun x => by rw [pv])
    rw [congrAdm, congrPop] at keyA keyB
    rw [pv] at keyA keyB
    have popA0 : (0 : ℤ) * PinJointKeys.eventSum popS
        (fun x v => (p v : ℤ) - effectiveBalanceNat x v) updatesA v = 0 := zero_mul _
    simp only [wA, wB, admS, popS] at keyA keyB
    simp only [fA, fB, cA, cB, wA, wB, branchCoef, evA, evB, weightA_eq, weightB_eq, admS, popS]
    simp only [← hPp, ← hPc, ← hPn, ← hO, ← hCc] at keyA keyB ⊢
    linarith
  -- Each key's moves on a branch, at its largest weights there.
  have endsA : runA.endAmount (fun z z' => ∑ v ∈ U, fA v z z') ≤
      ∑ v ∈ U,
          (topTwo (moveCoefA config pq pulled voters updatesA v)
                (getCurrentEpoch split).toNat * runA.keyEndRise v.toNat +
            topTwo (-moveCoefA config pq pulled voters updatesA v)
                (getCurrentEpoch split).toNat * runA.keyEndFall v.toNat) := by
    rw [runA.endAmount_sum U fA]
    exact Finset.sum_le_sum fun v _ => endAmount_coef_le runA _ v.toNat
      (coefA_le window twoSlots toG runA pq branchA shallow voters v)
  have endsB : runB.endAmount (fun z z' => ∑ v ∈ U, fB v z z') ≤
      ∑ v ∈ U,
          (topThree (moveCoefB config pq counted voters updatesB v)
                (getCurrentEpoch split).toNat * runB.keyEndRise v.toNat +
            topThree (-moveCoefB config pq counted voters updatesB v)
                (getCurrentEpoch split).toNat * runB.keyEndFall v.toNat) := by
    rw [runB.endAmount_sum U fB]
    exact Finset.sum_le_sum fun v _ => endAmount_coef_le runB _ v.toNat
      (coefB_le window twoSlots toG runB pq branchB (by omega) voters v)
  simp only [fA] at endsA
  simp only [fB] at endsB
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
      rcases shA with ⟨rfl, shortA⟩ | ⟨a0, rfl, twoA, epochA, readA0, writtenA0⟩ <;>
        rcases shB with ⟨rfl, shortB⟩ | ⟨b0, rfl, twoB, epochB, readB0, writtenB0⟩ |
          ⟨b0, b1, rfl, threeB, epochB0, epochB1, readB0, writtenB0, readB1, writtenB1⟩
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
        have evEq := evB_eq (v := v) (readB0.trans kept) writtenB0 (config := config)
        have bound := uplift_depth3 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ voters))
          (decide (v ∈ Cc)) (decide (v ∈ O)) (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat) vc
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rw [kept] at inC
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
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
        have evEqA := evA_eq (v := v) readA0 writtenA0 (config := config)
        have evEqB := evB_eq (v := v) (readB0.trans same) writtenB0 (config := config)
        have bound := uplift_depth4_same (decide (v ∈ Pp)) (decide (v ∈ Pc))
          (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
          (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat) vc
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rw [same] at inC
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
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
        have evEqA := evA_eq (v := v) readA0 writtenA0 (config := config)
        have evEqB0 := evB_eq (v := v) (readB0.trans sameK) writtenB0 (config := config)
        have evEqB1 := evB_eq (v := v) readB1 writtenB1 (config := config)
        have bound := uplift_depth4 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ voters))
          (decide (v ∈ coreSetAt counted pq (getPreviousEpoch counted))) (decide (v ∈ Cc))
          (decide (v ∈ O)) (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat)
          (isActiveAt b1 (getCurrentEpoch b1 + 2) v.toNat) vc
          (by
            by_cases o : v ∈ O
            · obtain ⟨nv, inC⟩ := otherIn v o
              rcases inC with a | a <;> simp [o, nv, a]
            · simp [o])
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
  simp only [admS, popS, fA, fB] at keys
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

end EthLib.Consensus.Models.Network.PinJointRun
