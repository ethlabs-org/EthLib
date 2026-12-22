module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq

/-!
# Proofs: the PQ pin's per-end core charge from the joint core spend

Each core update spends its carry and its churn on what it admits and twice what it displaces.

This file bounds each branch end's weighed charge `a * A + b * D` by that spend.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

namespace PinJointSpend

/-! ## The weighted bound from the joint spend -/

/-- The factor of an end that weighs admissions by `a` and displacements by `b`: `max a ⌈b / 2⌉`.
-/
def jointFactor (a b : ℕ) : ℕ := max a ((b + 1) / 2)

/-- **The per-end bound.**

From `A + 2 * D + kept <= carry + churn`, `a * A + b * D` is within the factor times what was spent.

What was spent is `carry + churn - kept`. -/
theorem weighted_le_of_joint {A D kept carry churn : ℕ} (a b : ℕ)
    (spend : A + 2 * D + kept ≤ carry + churn) :
    a * A + b * D ≤ jointFactor a b * (carry + churn - kept) := by
  have admit : a ≤ jointFactor a b := le_max_left _ _
  -- Twice the rounded-up half of `b` is at least `b`.
  have displace : b ≤ 2 * jointFactor a b := by
    have := le_max_right a ((b + 1) / 2)
    unfold jointFactor
    omega
  calc a * A + b * D ≤ jointFactor a b * A + 2 * jointFactor a b * D :=
        Nat.add_le_add (Nat.mul_le_mul_right _ admit) (Nat.mul_le_mul_right _ displace)
    _ = jointFactor a b * (A + 2 * D) := by ring
    _ ≤ jointFactor a b * (carry + churn - kept) := Nat.mul_le_mul_left _ (by omega)

/-- No smaller factor works: for each `m` below it, a spend of `2` breaks `m * 2`. -/
theorem jointFactor_least (a b m : ℕ) (below : m < jointFactor a b) :
    ∃ A D : ℕ, A + 2 * D ≤ 2 ∧ m * 2 < a * A + b * D := by
  unfold jointFactor at below
  rcases lt_max_iff.mp below with admit | displace
  -- Two units of admitted stake cost `2 * a`.
  · exact ⟨2, 0, by omega, by rw [Nat.mul_comm]; omega⟩
  -- One unit of displaced stake costs `b`, which exceeds `2 * m`.
  · exact ⟨0, 1, by omega, by omega⟩

/-- The joint factor is at most `a + b`, the factor of separate admission and displacement caps. -/
theorem jointFactor_le_add (a b : ℕ) : jointFactor a b ≤ a + b := by
  unfold jointFactor
  omega

/-! ## The pin's per-end coefficients

Each pair is a branch's weight on admitted and on displaced stake in the pin's ledger bridge. -/

/-- The call's branch within depth 4: admissions twice, displacements not at all. -/
def shallowA : ℕ × ℕ := (2, 0)

/-- The counted branch, at every depth: admissions once, displacements twice. -/
def countedB : ℕ × ℕ := (1, 2)

/-- The call's branch past depth 4: admissions twice, displacements once. -/
def deepA : ℕ × ℕ := (2, 1)

/-- The joint factors: 2 for the call's branch at both depths, and 1 for the counted branch. -/
theorem jointFactor_coefficients :
    jointFactor shallowA.1 shallowA.2 = 2 ∧ jointFactor deepA.1 deepA.2 = 2 ∧
      jointFactor countedB.1 countedB.2 = 1 := by
  decide

/-- Both pins charge 3 budgets jointly, against 5 and 6 with separate caps.

The separate totals are the budget multiples of the shallow and deep core charges. -/
theorem jointFactor_totals :
    jointFactor shallowA.1 shallowA.2 + jointFactor countedB.1 countedB.2 = 3 ∧
      jointFactor deepA.1 deepA.2 + jointFactor countedB.1 countedB.2 = 3 ∧
      (shallowA.1 + shallowA.2) + (countedB.1 + countedB.2) = 5 ∧
      (deepA.1 + deepA.2) + (countedB.1 + countedB.2) = 6 := by
  decide

end PinJointSpend

open PinJointSpend

/-! ## The bridge's spends at these coefficients -/

/-- The stake that two branches' updates admit and displace, at a price, weighed per branch. -/
def pinPricedSpend (config : Config) (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (weightA weightB : ℕ × ℕ) (updatesA updatesB : List (BeaconState preset fork)) : ℕ :=
  weightA.1 * stake price (coreAdmittedSet config pq updatesA) +
    weightA.2 * stake price (coreDisplacedSet config pq updatesA) +
    weightB.1 * stake price (coreAdmittedSet config pq updatesB) +
    weightB.2 * stake price (coreDisplacedSet config pq updatesB)

/-- The same stake at each update's input, weighed per branch. -/
def pinInputSpend (config : Config) (pq : .pq ≤ fork) (weightA weightB : ℕ × ℕ)
    (updatesA updatesB : List (BeaconState preset fork)) : ℕ :=
  weightA.1 * coreAdmittedSum config pq updatesA + weightA.2 * coreDisplacedSum config pq updatesA +
    weightB.1 * coreAdmittedSum config pq updatesB + weightB.2 * coreDisplacedSum config pq updatesB

/-- The shallow ledger bridge weighs the call's branch by `shallowA` and the counted by `countedB`.
-/
theorem pinLedgerBridge_eq_spends (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB : Finset ValidatorIndex) :
    pinLedgerBridge config pq price updatesA updatesB removedA removedB =
      (pinPricedSpend config pq price shallowA countedB updatesA updatesB : ℤ) -
          pinInputSpend config pq shallowA countedB updatesA updatesB +
        (2 * ((coreDepartedSum pq updatesA : ℕ) : ℤ) + 3 * ((coreDepartedSum pq updatesB : ℕ) : ℤ) -
          (2 * ((stake price removedA : ℕ) : ℤ) + 3 * ((stake price removedB : ℕ) : ℤ))) := by
  unfold pinLedgerBridge pinPricedSpend pinInputSpend shallowA countedB
  push_cast
  ring

/-- The deep ledger bridge weighs the call's branch by `deepA` and the counted by `countedB`. -/
theorem pinDeepLedgerBridge_eq_spends (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB : Finset ValidatorIndex) :
    pinDeepLedgerBridge config pq price updatesA updatesB removedA removedB =
      (pinPricedSpend config pq price deepA countedB updatesA updatesB : ℤ) -
          pinInputSpend config pq deepA countedB updatesA updatesB +
        (3 * ((coreDepartedSum pq updatesA : ℕ) : ℤ) + 3 * ((coreDepartedSum pq updatesB : ℕ) : ℤ) -
          (3 * ((stake price removedA : ℕ) : ℤ) + 3 * ((stake price removedB : ℕ) : ℤ))) := by
  unfold pinDeepLedgerBridge pinPricedSpend pinInputSpend deepA countedB
  push_cast
  ring

/-- Two branches whose joint spends are within `budget` have a weighed input spend within budgets.

The number of budgets is the sum of the two branches' joint factors. -/
theorem pinInputSpend_le_of_joint (pq : .pq ≤ fork) (weightA weightB : ℕ × ℕ)
    {updatesA updatesB : List (BeaconState preset fork)} {budget : ℕ}
    (spendA :
      coreAdmittedSum config pq updatesA + 2 * coreDisplacedSum config pq updatesA ≤ budget)
    (spendB :
      coreAdmittedSum config pq updatesB + 2 * coreDisplacedSum config pq updatesB ≤ budget) :
    pinInputSpend config pq weightA weightB updatesA updatesB ≤
      (jointFactor weightA.1 weightA.2 + jointFactor weightB.1 weightB.2) * budget := by
  have endA := weighted_le_of_joint (A := coreAdmittedSum config pq updatesA)
    (D := coreDisplacedSum config pq updatesA) (kept := 0) (carry := budget) (churn := 0)
    weightA.1 weightA.2 (by omega)
  have endB := weighted_le_of_joint (A := coreAdmittedSum config pq updatesB)
    (D := coreDisplacedSum config pq updatesB) (kept := 0) (carry := budget) (churn := 0)
    weightB.1 weightB.2 (by omega)
  simp only [Nat.add_zero, Nat.sub_zero] at endA endB
  unfold pinInputSpend
  rw [Nat.add_mul]
  omega

/-! ## The joint spend of a branch from genesis -/

/-- A ledger's weighed charge `a * A + b * D` is within the joint factor times what it spent.

What it spent is the opening carry plus the limits read, less the carry left. -/
theorem Run.CoreLedger.weighted_le {pq : .pq ≤ fork} {source state : BeaconState preset fork}
    {last : ForkedBeaconState preset} {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq run state churn updates)
    (a b : ℕ) :
    a * coreAdmittedSum config pq updates + b * coreDisplacedSum config pq updates ≤
      jointFactor a b * ((source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates -
        (state.coreEntryBalance pq).toNat) :=
  weighted_le_of_joint a b ledger.spent

/-- From a source that a run from genesis reaches, each limit a ledger reads is within the cap.

So the limits sum to at most the number of updates times `coreEntryChurnCap`.

This holds whatever churn the ledger was built with. -/
theorem Run.CoreLedger.limitSum_le_churnCap (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {source state : BeaconState preset fork} (pre : Run config checks g ⟨fork, source⟩)
    {last : ForkedBeaconState preset} {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    coreEntryLimitSum config updates ≤ updates.length * coreEntryChurnCap config preset := by
  have each : ∀ x ∈ updates.map (coreEntryLimitAt config), x ≤ coreEntryChurnCap config preset := by
    intro x member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨mid, ⟨slotRun, next, -, -, -, epochOk, head, updated⟩, -, ⟨toMid⟩⟩ := ledger.onRun i h
    unfold coreEntryLimitAt
    split
    -- The update's input is one that a run from genesis reaches, at its own epoch.
    · rename_i limit computed
      exact runCoreChurnWithin_of_run caps pq genesis (pre.append toMid) _
        ⟨mid, slotRun, next, ⟨.nil⟩, Nat.le_add_right _ _, epochOk, head, updated⟩ limit computed
    · exact Nat.zero_le _
  simpa using List.sum_le_length_nsmul _ _ each

/-- **The joint spend of a pin branch.**

The branch runs from a split that a run from genesis reaches, and ends by `depth` epochs after it.

It admits `A` and displaces `D` with `A + 2 * D <= 3 * o + depth * pinCoreChurn`.

Here `o` is `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem PinBranchUpdates.jointSpend_le (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} (pre : Run config checks g ⟨fork, split⟩)
    {updates : List (BeaconState preset fork)}
    (tie : PinBranchUpdates config checks pq split last updates) {depth : ℕ}
    (deep : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + depth) :
    coreAdmittedSum config pq updates + 2 * coreDisplacedSum config pq updates ≤
      3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + depth * pinCoreChurn config preset := by
  obtain ⟨mid, run, churn, ledger, -, midEpoch⟩ := tie
  have spent := ledger.spent
  have limits := ledger.limitSum_le_churnCap caps pq genesis pre
  -- The carry at the split is below three Electra caps.
  have opening : (split.coreEntryBalance pq).toNat ≤
      3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
    (pre.coreEntryWithin caps genesis).le pq
  -- One update per epoch from the split to the epoch before the branch's end.
  have lengthEq := ledger.length
  have lengthLe : updates.length ≤ depth := by omega
  have more := Nat.mul_le_mul_right (coreEntryChurnCap config preset) lengthLe
  rw [pinCoreChurn_eq_coreEntryChurnCap]
  omega

/-- A pin branch that ends by the epoch after the call's has its joint spend within the budget.

The budget is the pin's, at the pin's depth. -/
theorem pinBranch_jointSpend_le (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled last : BeaconState preset fork} (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (near : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {updates : List (BeaconState preset fork)}
    (tie : PinBranchUpdates config checks pq split last updates) :
    coreAdmittedSum config pq updates + 2 * coreDisplacedSum config pq updates ≤
      3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        pinDepth pulled fin * pinCoreChurn config preset := by
  have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitLe : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have depthEq : pinDepth pulled fin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  exact tie.jointSpend_le caps pq genesis (toFin.append fromFin) (by omega)

/-- A pin branch's weighed charge `a * A + b * D` is within the joint factor times the budget.

The branch ends by the epoch after the call's, and the budget is the pin's at its depth. -/
theorem pinBranch_weighted_le (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled last : BeaconState preset fork} (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (near : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {updates : List (BeaconState preset fork)}
    (tie : PinBranchUpdates config checks pq split last updates) (a b : ℕ) :
    a * coreAdmittedSum config pq updates + b * coreDisplacedSum config pq updates ≤
      jointFactor a b * (3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        pinDepth pulled fin * pinCoreChurn config preset) := by
  have bound := weighted_le_of_joint (kept := 0) (churn := 0) a b
    (pinBranch_jointSpend_le caps pq genesis toFin fromFin toPulled near tie)
  simp only [Nat.add_zero, Nat.sub_zero] at bound
  exact bound

/-! ## The two branches' input spends -/

/-- **The shallow pin's input spend is within 3 budgets.**

The call's branch ends at the call's state, and the counted branch by the epoch after it.

The separate caps give 5 budgets. -/
theorem pinInputSpend_shallow_le (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled counted : BeaconState preset fork} (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {updatesA updatesB : List (BeaconState preset fork)}
    (tieA : PinBranchUpdates config checks pq split pulled updatesA)
    (tieB : PinBranchUpdates config checks pq split counted updatesB) :
    pinInputSpend config pq shallowA countedB updatesA updatesB ≤
      3 * (3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        pinDepth pulled fin * pinCoreChurn config preset) := by
  have spendA := pinBranch_jointSpend_le caps pq genesis toFin fromFin toPulled (by omega) tieA
  have spendB := pinBranch_jointSpend_le caps pq genesis toFin fromFin toPulled near tieB
  exact (pinInputSpend_le_of_joint pq shallowA countedB spendA spendB).trans_eq
    (by rw [jointFactor_totals.1])

/-- **The deep pin's input spend is within 3 budgets.**

The branches end as in the shallow pin.

The separate caps give 6 budgets. -/
theorem pinInputSpend_deep_le (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled counted : BeaconState preset fork} (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {updatesA updatesB : List (BeaconState preset fork)}
    (tieA : PinBranchUpdates config checks pq split pulled updatesA)
    (tieB : PinBranchUpdates config checks pq split counted updatesB) :
    pinInputSpend config pq deepA countedB updatesA updatesB ≤
      3 * (3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        pinDepth pulled fin * pinCoreChurn config preset) := by
  have spendA := pinBranch_jointSpend_le caps pq genesis toFin fromFin toPulled (by omega) tieA
  have spendB := pinBranch_jointSpend_le caps pq genesis toFin fromFin toPulled near tieB
  exact (pinInputSpend_le_of_joint pq deepA countedB spendA spendB).trans_eq
    (by rw [jointFactor_totals.2.1])

end EthLib.Consensus.Models.Network
