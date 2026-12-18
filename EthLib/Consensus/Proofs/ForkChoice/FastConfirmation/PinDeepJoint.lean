module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepKeyPath
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound

/-!
# The deep PQ pin's drift and ledger bridge, jointly, from the run

Past depth 4 the drift and the deep ledger bridge weigh each key at the ends of the two branch runs.

Each set of the bridge prices a key once (`PinDeepKeyPath.keyBranch_le`).

So a key's weight at an end is its drift weight and the weights of the events still to come.

`PinDeepGeneric`'s per-end bounds hold on reached memberships.

So A's ends weigh `2 + riseExtraA d e` on rises and `4 + fallLastA d e` on falls.

B's ends weigh `3 + riseExtraB d e` on rises and `2 + fallLastB d e` on falls.

A branch's last update writes the current core of its last state.

So its end's falls weigh `1` more than the drift, not `3`: `6 * d - 19` in all (`fallsLast_eq`).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinDeepJoint

open Base Uint64 Models DirectSafety PinJointKeys PinDeepKeyPath

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The keys that the deep joint inequality weighs for one call.

They are the call's voters and cores, the counted quorum outside the voters and the counted core.

They also take the call's near-exit cohort and every key of a branch update's events. -/
def deepKeys (config : Config) (pq : .pq ≤ fork) (pulled counted fin : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updatesA updatesB : List (BeaconState preset fork)) :
    Finset ValidatorIndex :=
  voters ∪ (quorumVoters counted \ voters) ∪ coreSetAt counted pq (getCurrentEpoch counted) ∪
    coreSetAt pulled pq (getPreviousEpoch pulled) ∪ coreSetAt pulled pq (getCurrentEpoch pulled) ∪
    coreSetAt pulled pq (getCurrentEpoch pulled + 1) ∪
    ((Finset.range pulled.validators.data.size).filter
      fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat ∪
    (unionOf (fun x => updateWritten config pq x \ updateRead pq x) updatesA ∪
      unionOf (updateDisplaced config pq) updatesA ∪ unionOf (creditedAt pq) updatesA ∪
      unionOf (fun x => updateWritten config pq x \ updateRead pq x) updatesB ∪
      unionOf (updateDisplaced config pq) updatesB ∪ unionOf (creditedAt pq) updatesB)

/-- What a caller's end bounds give at each epoch end of one branch run.

At the end from `z` to `w`, the keys that `up` covers rise by at most `restPart` past their inflow.

They fall by at most `fallPart` beyond their due.

A key that `sel` selects there and `up` does not cover falls by at most its due.

`jointDrift_le_ends` selects the keys with a positive fall weight at the end's epoch. -/
def EndsCovered (config : Config) (checks : SignatureChecks) (fin : BeaconState preset .pq)
    (windowEnd : Epoch) (U : Finset ValidatorIndex)
    (up : ForkedBeaconState preset → ValidatorIndex → Bool)
    (restPart fallPart : BeaconState preset .pq → ReserveParts → ℕ)
    (inflow due : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (sel : ValidatorIndex → ℕ → Bool)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) : Prop :=
  ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
    run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      (∀ V ⊆ U, (∀ v ∈ V, up ⟨.pq, z⟩ v = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - inflow v ⟨.pq, z⟩ w) ≤
          restPart z (pinEndGainLoss config z fin windowEnd)) ∧
      (∀ C ⊆ U, (∀ v ∈ C, up ⟨.pq, z⟩ v = true) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat - due v ⟨.pq, z⟩ w) ≤
          fallPart z (pinEndGainLoss config z fin windowEnd)) ∧
      ∀ v ∈ U, sel v (getCurrentEpoch z).toNat = true → up ⟨.pq, z⟩ v = false →
        balanceAt z v.toNat ≤ effectiveAt w v.toNat + due v ⟨.pq, z⟩ w

/-- A key's fall weight on branch A at an end of epoch `E`.

It is minus its drift weight before the call's epoch.

It adds `2` while an admission is still to come, and `1` while a displacement is. -/
def fallWeightA (config : Config) (pq : .pq ≤ fork) (pulled : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) (E : ℕ) : ℤ :=
  -(if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
    ((2 : ℕ) : ℤ) * PinJoint.bit
      (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
    ((1 : ℕ) : ℤ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E)

/-- A key's fall weight on branch B at an end of epoch `E`.

It is minus its drift weight before the counted epoch.

It adds `1` while an admission is still to come, and `2` while a displacement is. -/
def fallWeightB (config : Config) (pq : .pq ≤ fork) (counted : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) (E : ℕ) : ℤ :=
  -(if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
    ((1 : ℕ) : ℤ) * PinJoint.bit
      (follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E) +
    ((2 : ℕ) : ℤ) * PinJoint.bit (follows (updateDisplaced config pq) updates v E)

/-- A key's rise weight on branch A at an end of epoch `E`.

It is its drift weight before the call's epoch, plus `3` while a credit is still to come. -/
def riseWeightA (pq : .pq ≤ fork) (pulled : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) (E : ℕ) : ℤ :=
  (if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
    ((3 : ℕ) : ℤ) * PinJoint.bit (follows (creditedAt pq) updates v E)

/-- A key's rise weight on branch B at an end of epoch `E`.

It is its drift weight before the counted epoch, plus `3` while a credit is still to come. -/
def riseWeightB (pq : .pq ≤ fork) (counted : BeaconState preset fork)
    (voters : Finset ValidatorIndex) (updates : List (BeaconState preset fork))
    (v : ValidatorIndex) (E : ℕ) : ℤ :=
  (if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
    ((3 : ℕ) : ℤ) * PinJoint.bit (follows (creditedAt pq) updates v E)

/-- A key's rise at an end that its end bound does not cover, else `0`. -/
def outsideRise (up : ForkedBeaconState preset → ValidatorIndex → Bool) (v : ValidatorIndex)
    (z w : ForkedBeaconState preset) : ℕ :=
  if up z v = false then effectiveAt w v.toNat - effectiveAt z v.toNat else 0

/-- **Past depth 4, one call's drift and deep bridge, jointly, at most its branches' ends.**

From PQ, take a split at or after the call's finalized state.

Each branch run's ends are weighted by `PinDeepGeneric`'s per-end bounds at depth `d`.

Each key's inflow and uncovered rise weigh at most `3` on A and `6` on B.

Its due weighs at most `7` on A and `5` on B.

The cohort's uplift weighs at most `11`. -/
theorem jointDrift_le_ends {g : ForkedBeaconState preset}
    {split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (toG : Run config checks g ⟨.pq, split⟩)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (pq : .pq ≤ Fork.pq) (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (cleanA : ∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false)
    {updatesA updatesB : List (BeaconState preset .pq)}
    {departedA slashedA departedB slashedB : Finset ValidatorIndex}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (creditsA : PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA)
    (creditsB : PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB)
    (windowEnd : Epoch) (up : ForkedBeaconState preset → ValidatorIndex → Bool)
    (restPart fallPart : BeaconState preset .pq → ReserveParts → ℕ)
    (inflow due : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (endsA : ∀ run : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩,
      EndsCovered config checks fin windowEnd
        (deepKeys config pq pulled counted fin voters updatesA updatesB) up restPart fallPart
        inflow due (fun v E => decide (0 < fallWeightA config pq pulled voters updatesA v E))
        run)
    (endsB : ∀ run : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩,
      EndsCovered config checks fin windowEnd
        (deepKeys config pq pulled counted fin voters updatesA updatesB) up restPart fallPart
        inflow due (fun v E => decide (0 < fallWeightB config pq counted voters updatesB v E))
        run) :
    ∃ (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
      (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart
              (fun e => 2 + PinDeepGeneric.riseExtraA (pinDepth pulled fin) e) runA +
            PinBranchDrift.runEndPartWeightedAt config fin windowEnd fallPart
              (fun e => 4 + fallLastA (pinDepth pulled fin) e) runA +
            PinBranchDrift.runEndPartWeightedAt config fin windowEnd restPart
              (fun e => 3 + PinDeepGeneric.riseExtraB (pinDepth pulled fin) e) runB +
            PinBranchDrift.runEndPartWeightedAt config fin windowEnd fallPart
              (fun e => 2 + fallLastB (pinDepth pulled fin) e) runB +
            11 * pinUplift split pulled fin : ℕ) : ℤ) +
        3 * runA.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters
          updatesA updatesB, ((inflow v z w +
            (if 0 < riseWeightA pq pulled voters updatesA v (getCurrentEpoch z.state).toNat then
              outsideRise up v z w else 0) : ℕ) : ℤ)) +
        6 * runB.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters
          updatesA updatesB, ((inflow v z w +
            (if 0 < riseWeightB pq counted voters updatesB v (getCurrentEpoch z.state).toNat then
              outsideRise up v z w else 0) : ℕ) : ℤ)) +
        7 * runA.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters
          updatesA updatesB, (due v z w : ℤ)) +
        5 * runB.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters
          updatesA updatesB, (due v z w : ℤ)) := by
  obtain ⟨runA, readA⟩ := PinJointRun.branch_witness pq branchA
  obtain ⟨runB, readB⟩ := PinJointRun.branch_witness pq branchB
  refine ⟨runA, runB, ?_⟩
  set d := pinDepth pulled fin with hd
  have depthNat : d = (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  have deep : (getCurrentEpoch pulled).toNat + 2 ≤ d + (getCurrentEpoch split).toNat := by
    omega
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
  let credS : BeaconState preset .pq → Finset ValidatorIndex := creditedAt pq
  let Kc := ((Finset.range pulled.validators.data.size).filter
    fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat
  let E := unionOf admS updatesA ∪ unionOf dispS updatesA ∪ unionOf credS updatesA ∪
    unionOf admS updatesB ∪ unionOf dispS updatesB ∪ unionOf credS updatesB
  set U := deepKeys config pq pulled counted fin voters updatesA updatesB with hU
  have hUeq : U = voters ∪ O ∪ Cc ∪ Pp ∪ Pc ∪ Pn ∪ Kc ∪ E := rfl
  have inU : ∀ {S : Finset ValidatorIndex}, S ⊆ voters ∪ O ∪ Cc ∪ Pp ∪ Pc ∪ Pn ∪ Kc ∪ E →
      S ⊆ U := fun h => hUeq ▸ h
  have hV : voters ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or]
  have hO' : O ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hC : Cc ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPp' : Pp ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPc' : Pc ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hPn' : Pn ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hK : Kc ⊆ U := inU fun v m => by simp only [Finset.mem_union, m, true_or, or_true]
  have hE : E ⊆ U := inU fun v m => by simp only [Finset.mem_union] at m ⊢; exact .inr m
  have inE : ∀ (S : BeaconState preset .pq → Finset ValidatorIndex) us,
      unionOf S us ⊆ E → ∀ x ∈ us, S x ⊆ U :=
    fun S us sub x member v inS => hE (sub (mem_unionOf member inS))
  have eA1 : unionOf admS updatesA ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inl (.inl (.inl m))))
  have eA2 : unionOf dispS updatesA ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inl (.inl (.inr m))))
  have eA3 : unionOf credS updatesA ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inl (.inr m)))
  have eB1 : unionOf admS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inl (.inr m))
  have eB2 : unionOf dispS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inl (.inr m)
  have eB3 : unionOf credS updatesB ⊆ E := fun v m => by
    simp only [E, Finset.mem_union]; exact .inr m
  -- The drift and the bridge, key by key.
  have identity := PinBranchDrift.drift_eq_sum_keys hV hO' hC hPp' hPc' hPn' p
    (fun v => balanceAt pulled v.toNat) (fun v => balanceAt counted v.toNat)
  have bridge := pinDeepLedgerBridge_le_setTerms pq p updatesA updatesB (departedA ∪ slashedA)
    (departedB ∪ slashedB) U (inE admS updatesA eA1) (inE admS updatesB eB1)
    (inE dispS updatesA eA2) (inE dispS updatesB eB2) (inE credS updatesA eA3)
    (inE credS updatesB eB3)
  -- Each key's drift and events on each branch, at its weighted ends and uplift.
  let u := fun v : ValidatorIndex => p v - balanceAt split v.toNat
  have priceEq : ∀ v, balanceAt split v.toNat + u v = p v := fun v =>
    Nat.add_sub_cancel' (PinBranchDrift.balanceAt_le_pinPrice split pulled fin v)
  have credClean : ∀ {last : BeaconState preset .pq} {us : List (BeaconState preset .pq)},
      PinBranchUpdates config checks pq split last us →
      (∀ v, PinRunHeld config checks pq split last v →
        (slashedFlagAt last v.toNat).getD false = false) →
      ∀ v, eventPrices credS us v ≠ [] → (slashedFlagAt last v.toNat).getD false = false := by
    intro last us branch clean v nonempty
    obtain ⟨q, rest, hq⟩ := List.exists_cons_of_ne_nil nonempty
    have qMem : q ∈ eventPrices credS us v := by rw [hq]; exact List.mem_cons_self
    obtain ⟨x, xMem, -⟩ := List.mem_map.mp qMem
    obtain ⟨member, inC⟩ := List.mem_filter.mp xMem
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp member
    exact clean v (branch.held_of_read toG i h (Finset.mem_filter.mp (of_decide_eq_true inC)).1)
  have once : ∀ {last : BeaconState preset .pq} {us : List (BeaconState preset .pq)},
      PinBranchUpdates config checks pq split last us →
      (∀ v, PinRunHeld config checks pq split last v →
        (slashedFlagAt last v.toNat).getD false = false) →
      ∀ v, (eventPrices credS us v).length ≤ 1 := by
    intro last us branch clean v
    by_cases empty : eventPrices credS us v = []
    · rw [empty]; simp
    · exact credited_once window genesis toG branch v (credClean branch clean v empty)
  have classified : ∀ {last : BeaconState preset .pq} {us : List (BeaconState preset .pq)}
      {dep sl : Finset ValidatorIndex},
      PinRunCreditsClassified config checks pq split last us dep sl →
      ∀ v, eventPrices credS us v ≠ [] → decide (v ∈ dep ∪ sl) = true := by
    intro last us dep sl credits v nonempty
    obtain ⟨q, rest, hq⟩ := List.exists_cons_of_ne_nil nonempty
    have qMem : q ∈ eventPrices credS us v := by rw [hq]; exact List.mem_cons_self
    obtain ⟨x, xMem, -⟩ := List.mem_map.mp qMem
    obtain ⟨member, inC⟩ := List.mem_filter.mp xMem
    obtain ⟨read, left⟩ := Finset.mem_filter.mp (of_decide_eq_true inC)
    rcases credits.1 x member v read left with m | m <;> simp [m]
  have keyA := fun v => keyBranch_le pq runA updatesA readA admS dispS credS
    (PinJointRun.wA pq pulled voters v) 2 1 3 v (u v) (decide (v ∈ departedA ∪ slashedA))
    (once branchA cleanA v) (classified creditsA v)
  have keyB := fun v => keyBranch_le pq runB updatesB readB admS dispS credS
    (PinJointRun.wB pq counted voters v) 1 2 3 v (u v) (decide (v ∈ departedB ∪ slashedB))
    (once branchB cleanB v) (classified creditsB v)
  -- Each branch's keys at its ends, with the per-end weights of `PinDeepGeneric`.
  have followsNonempty : ∀ {us : List (BeaconState preset .pq)} {v E},
      follows credS us v E = true → eventPrices credS us v ≠ [] := by
    intro us v E h empty
    obtain ⟨x, member, hx⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    have : (fun u => effectiveBalanceNat u v) x ∈ eventPrices credS us v :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨member, by simpa using hx.1⟩)
    rw [empty] at this
    simp at this
  have lowOf : ∀ {last : BeaconState preset .pq} (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
      {computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w},
      run.Contains (Step.slot computed) →
        (getCurrentEpoch split).toNat ≤ (getCurrentEpoch z).toNat := by
    intro last run z w computed member
    obtain ⟨pre, -, -⟩ := Run.contains_split run (Step.slot computed) member
    exact UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  let ρA := fun (v : ValidatorIndex) (E : ℕ) =>
    (if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
      ((3 : ℕ) : ℤ) * PinJoint.bit (follows credS updatesA v E)
  let φA := fun (v : ValidatorIndex) (E : ℕ) =>
    -(if E < (getCurrentEpoch pulled).toNat then PinJointRun.wA pq pulled voters v else 0) +
      ((2 : ℕ) : ℤ) * PinJoint.bit (follows admS updatesA v E) +
      ((1 : ℕ) : ℤ) * PinJoint.bit (follows dispS updatesA v E)
  let ρB := fun (v : ValidatorIndex) (E : ℕ) =>
    (if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
      ((3 : ℕ) : ℤ) * PinJoint.bit (follows credS updatesB v E)
  let φB := fun (v : ValidatorIndex) (E : ℕ) =>
    -(if E < (getCurrentEpoch counted).toNat then PinJointRun.wB pq counted voters v else 0) +
      ((1 : ℕ) : ℤ) * PinJoint.bit (follows admS updatesB v E) +
      ((2 : ℕ) : ℤ) * PinJoint.bit (follows dispS updatesB v E)
  have riseA : ∀ v E, (getCurrentEpoch split).toNat ≤ E →
      ρA v E ≤ ((2 + PinDeepGeneric.riseExtraA d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) :=
    fun v E low => deepRiseA_le window twoSlots genesis toG runA pq branchA voters voting v d E
      (fun h => credClean branchA cleanA v (followsNonempty h)) deep low
  have fallA : ∀ v E, (getCurrentEpoch split).toNat ≤ E →
      φA v E ≤ ((4 + fallLastA d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) :=
    fun v E low => deepFallALast_le window twoSlots toG runA pq branchA voters voting v d E deep low
  have riseB : ∀ v E, (getCurrentEpoch split).toNat ≤ E →
      ρB v E ≤ ((3 + PinDeepGeneric.riseExtraB d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) :=
    fun v E low => deepRiseB_le (pulled := pulled) pq branchB voters v d E near deep low
  have fallB : ∀ v E, (getCurrentEpoch split).toNat ≤ E →
      φB v E ≤ ((2 + fallLastB d (E - (getCurrentEpoch split).toNat) : ℕ) : ℤ) :=
    fun v E low => deepFallBLast_le (pulled := pulled) window twoSlots toG runB pq branchB voters
      v d E near deep low
  have endsA' := deepEnds_le runA U ρA φA (fun e => 2 + PinDeepGeneric.riseExtraA d e)
    (fun e => 4 + fallLastA d e) up restPart fallPart inflow due
    fun z w computed member crossing => by
      obtain ⟨riseH, fallH, noFall⟩ := endsA runA z w computed member crossing
      have low := lowOf runA member
      exact ⟨riseH, fallH, fun v inside =>
        ⟨fun pos out => noFall v inside (decide_eq_true pos) out, riseA v _ low,
          fallA v _ low⟩⟩
  have endsB' := deepEnds_le runB U ρB φB (fun e => 3 + PinDeepGeneric.riseExtraB d e)
    (fun e => 2 + fallLastB d e) up restPart fallPart inflow due
    fun z w computed member crossing => by
      obtain ⟨riseH, fallH, noFall⟩ := endsB runB z w computed member crossing
      have low := lowOf runB member
      exact ⟨riseH, fallH, fun v inside =>
        ⟨fun pos out => noFall v inside (decide_eq_true pos) out, riseB v _ low,
          fallB v _ low⟩⟩
  -- The inflow and uncovered rises at most `3` and `6` per key, the due at most `7` and `5`.
  have conv : ∀ {last : BeaconState preset .pq} (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      (ρ : ValidatorIndex → ℕ → ℤ) (M : ℕ)
      (a : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ),
      (∀ v E, (getCurrentEpoch split).toNat ≤ E → ρ v E ≤ M) →
      run.endAmount (fun z w => ∑ v ∈ U, max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        (a v z w : ℤ)) ≤ M * run.endAmount (fun z w => ∑ v ∈ U, (a v z w : ℤ)) := by
    intro last run ρ M a bound
    rw [Run.endAmount_sum, Run.endAmount_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    exact PinJointRun.endAmount_mul_le run (fun z => ρ v (getCurrentEpoch z.state).toNat) (a v)
      M fun z w low _ => max_le (bound v _ (UInt64.le_iff_toNat_le.mp low)) (by positivity)
  have outside : ∀ (ρ : ValidatorIndex → ℕ → ℤ), (fun z w => ∑ v ∈ U,
      max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        ((inflow v z w : ℤ) + (if up z v = false then keyRise v.toNat z w else 0))) =
      fun z w => ∑ v ∈ U, max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        ((inflow v z w + outsideRise up v z w : ℕ) : ℤ) := fun ρ => by
    funext z w
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [outsideRise, keyRise]
    split <;> push_cast <;> ring
  -- A key's uncovered rise counts only where its rise weight is positive.
  have gated : ∀ (ρ : ValidatorIndex → ℕ → ℤ), (fun z w => ∑ v ∈ U,
      max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        ((inflow v z w + outsideRise up v z w : ℕ) : ℤ)) =
      fun z w => ∑ v ∈ U, max (ρ v (getCurrentEpoch z.state).toNat) 0 *
        ((inflow v z w + (if 0 < ρ v (getCurrentEpoch z.state).toNat then
          outsideRise up v z w else 0) : ℕ) : ℤ) := fun ρ => by
    funext z w
    refine Finset.sum_congr rfl fun v _ => ?_
    split
    · rfl
    · rename_i nonpos
      rw [max_eq_right (not_lt.mp nonpos), zero_mul, zero_mul]
  rw [outside] at endsA' endsB'
  rw [gated ρA] at endsA'
  rw [gated ρB] at endsB'
  have inflowA := conv runA ρA 3 (fun v z w => inflow v z w +
      (if 0 < ρA v (getCurrentEpoch z.state).toNat then outsideRise up v z w else 0))
    fun v E low => by
      have := riseA v E low
      have : PinDeepGeneric.riseExtraA d (E - (getCurrentEpoch split).toNat) ≤ 1 := by
        unfold PinDeepGeneric.riseExtraA; split <;> omega
      push_cast at *; omega
  have inflowB := conv runB ρB 6 (fun v z w => inflow v z w +
      (if 0 < ρB v (getCurrentEpoch z.state).toNat then outsideRise up v z w else 0))
    fun v E low => by
      have := riseB v E low
      have : PinDeepGeneric.riseExtraB d (E - (getCurrentEpoch split).toNat) ≤ 3 := by
        unfold PinDeepGeneric.riseExtraB; split <;> omega
      push_cast at *; omega
  have dueA := conv runA φA 7 due fun v E low => by
      have := fallA v E low
      have : fallLastA d (E - (getCurrentEpoch split).toNat) ≤ 3 := by
        unfold fallLastA; split_ifs <;> omega
      push_cast at *; omega
  have dueB := conv runB φB 5 due fun v E low => by
      have := fallB v E low
      have : fallLastB d (E - (getCurrentEpoch split).toNat) ≤ 3 := by
        unfold fallLastB; split_ifs <;> omega
      push_cast at *; omega
  -- The uplift, at most `11` per unit of the cohort's.
  let upA := fun v : ValidatorIndex =>
    -PinJointRun.wA pq pulled voters v +
      ((2 : ℕ) : ℤ) * PinJoint.bit (eventPrices admS updatesA v != []) +
      ((1 : ℕ) : ℤ) * PinJoint.bit (eventPrices dispS updatesA v != []) -
      ((3 : ℕ) : ℤ) * PinJoint.bit (decide (v ∈ departedA ∪ slashedA))
  let upB := fun v : ValidatorIndex =>
    -PinJointRun.wB pq counted voters v +
      ((1 : ℕ) : ℤ) * PinJoint.bit (eventPrices admS updatesB v != []) +
      ((2 : ℕ) : ℤ) * PinJoint.bit (eventPrices dispS updatesB v != []) -
      ((3 : ℕ) : ℤ) * PinJoint.bit (decide (v ∈ departedB ∪ slashedB))
  have upl : ∑ v ∈ U, (upA v + upB v) * (u v : ℤ) ≤
      ((11 * pinUplift split pulled fin : ℕ) : ℤ) := by
    have farP := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
    have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
    have WNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have cohortOf : ∀ v, 0 < u v → pinCohortMember pulled fin v.toNat = true := by
      intro v positive
      by_contra outsideC
      simp only [u, p, pinPrice, outsideC, ↓reduceIte, Nat.sub_self] at positive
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
    have each : ∀ v ∈ U, (upA v + upB v) * (u v : ℤ) ≤ 11 * (u v : ℤ) := by
      intro v _
      rcases Nat.eq_zero_or_pos (u v) with zero | positive
      · simp [zero]
      refine Int.mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
      have next : decide (v ∈ Pn) = false := by simpa using notNext v positive
      have vc : (!decide (v ∈ voters) || decide (v ∈ Pc)) = true := by
        by_cases h : v ∈ voters
        · simp [h, voting h]
        · simp [h]
      have ov : (!decide (v ∈ O) || !decide (v ∈ voters)) = true := by
        by_cases h : v ∈ O
        · simp [h, (Finset.mem_sdiff.mp h).2]
        · simp [h]
      have bound := (PinDeepGeneric.uplift_le (decide (v ∈ Pp)) (decide (v ∈ Pc))
        (decide (v ∈ Pn)) (decide (v ∈ voters)) (decide (v ∈ O)) (decide (v ∈ Cc))
        (eventPrices admS updatesA v != []) (eventPrices dispS updatesA v != [])
        (decide (v ∈ departedA ∪ slashedA)) (eventPrices admS updatesB v != [])
        (eventPrices dispS updatesB v != []) (decide (v ∈ departedB ∪ slashedB)) vc ov).2 next
      simp only [PinDeepGeneric.uplift] at bound
      simp only [upA, upB, PinJointRun.wA, PinJointRun.wB]
      push_cast
      linarith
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
    exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast upliftLe) (by norm_num)
  -- Assemble, key by key.
  have keySum : ∀ v ∈ U,
      (PinBranchDrift.weightB (decide (v ∈ O)) (decide (v ∈ Cc)) *
          ((balanceAt counted v.toNat : ℤ) - p v) +
        PinBranchDrift.weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
          (decide (v ∈ voters)) * ((balanceAt pulled v.toNat : ℤ) - p v)) +
      (PinDeepGeneric.setTerm 1 (p v)
          (eventPrices (fun x => updateWritten config pq x \ updateRead pq x) updatesB v) +
        PinDeepGeneric.setTerm 2 (p v)
          (eventPrices (fun x => updateWritten config pq x \ updateRead pq x) updatesA v) +
        PinDeepGeneric.setTerm 2 (p v) (eventPrices (updateDisplaced config pq) updatesB v) +
        PinDeepGeneric.setTerm 1 (p v) (eventPrices (updateDisplaced config pq) updatesA v) +
        PinDeepGeneric.creditTerm 3 (p v) (eventPrices (creditedAt pq) updatesA v)
          (decide (v ∈ departedA ∪ slashedA)) +
        PinDeepGeneric.creditTerm 3 (p v) (eventPrices (creditedAt pq) updatesB v)
          (decide (v ∈ departedB ∪ slashedB))) ≤
      (runA.endAmount (fun z w => ρA v (getCurrentEpoch z.state).toNat * keyRise v.toNat z w +
          φA v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w) +
        runB.endAmount (fun z w => ρB v (getCurrentEpoch z.state).toNat * keyRise v.toNat z w +
          φB v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w)) +
        (upA v + upB v) * (u v : ℤ) := by
    intro v _
    have kA : PinJointRun.wA pq pulled voters v * ((balanceAt pulled v.toNat : ℤ) - (p v : ℤ)) +
        PinDeepGeneric.setTerm 2 (p v) (eventPrices admS updatesA v) +
        PinDeepGeneric.setTerm 1 (p v) (eventPrices dispS updatesA v) +
        PinDeepGeneric.creditTerm 3 (p v) (eventPrices credS updatesA v)
          (decide (v ∈ departedA ∪ slashedA)) ≤
        runA.endAmount (fun z w => ρA v (getCurrentEpoch z.state).toNat * keyRise v.toNat z w +
          φA v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w) + upA v * (u v : ℤ) := by
      have h := keyA v
      rw [priceEq v] at h
      exact h
    have kB : PinJointRun.wB pq counted voters v * ((balanceAt counted v.toNat : ℤ) - (p v : ℤ)) +
        PinDeepGeneric.setTerm 1 (p v) (eventPrices admS updatesB v) +
        PinDeepGeneric.setTerm 2 (p v) (eventPrices dispS updatesB v) +
        PinDeepGeneric.creditTerm 3 (p v) (eventPrices credS updatesB v)
          (decide (v ∈ departedB ∪ slashedB)) ≤
        runB.endAmount (fun z w => ρB v (getCurrentEpoch z.state).toNat * keyRise v.toNat z w +
          φB v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w) + upB v * (u v : ℤ) := by
      have h := keyB v
      rw [priceEq v] at h
      exact h
    simp only [PinJointRun.wA, PinJointRun.wB] at kA kB
    simp only [PinJointRun.weightA_eq, PinJointRun.weightB_eq]
    simp only [admS, dispS, credS] at kA kB
    linarith
  have sumKeys := Finset.sum_le_sum keySum
  have eA := Run.endAmount_sum U (fun v z w => ρA v (getCurrentEpoch z.state).toNat *
    keyRise v.toNat z w + φA v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w) runA
  have eB := Run.endAmount_sum U (fun v z w => ρB v (getCurrentEpoch z.state).toNat *
    keyRise v.toNat z w + φB v (getCurrentEpoch z.state).toNat * keyFall v.toNat z w) runB
  beta_reduce at eA eB
  simp only [Finset.sum_add_distrib] at sumKeys identity bridge
  have turnP : coreTurnoverAt p pulled pq =
      3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc) := rfl
  have turnB : pinTurnover pulled pq =
      3 * stake (fun v => balanceAt pulled v.toNat) (Pp \ Pc) +
        2 * stake (fun v => balanceAt pulled v.toNat) (Pc \ Pn) +
        stake (fun v => balanceAt pulled v.toNat) (Pn \ Pc) := rfl
  rw [turnP, turnB]
  -- The gates read the rise weights of the statement.
  have weightA : ∀ v E, ρA v E = riseWeightA pq pulled voters updatesA v E := fun _ _ => rfl
  have weightB : ∀ v E, ρB v E = riseWeightB pq counted voters updatesB v E := fun _ _ => rfl
  simp only [← weightA, ← weightB]
  simp only [Nat.cast_add, Nat.cast_ofNat] at identity endsA' endsB' inflowA inflowB dueA dueB ⊢
  linarith

/-! ## Where a positive fall weight comes from -/

/-- **A key with a positive fall weight on A has a reason in the call or in a later update.**

It is in one of the call's cores while the drift weight counts.

Otherwise an update at or after the end's epoch admits or displaces it. -/
theorem fallWeightA_pos {config : Config} {pq : .pq ≤ fork} {pulled : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {updates : List (BeaconState preset fork)}
    {v : ValidatorIndex} {E : ℕ} (pos : 0 < fallWeightA config pq pulled voters updates v E) :
    (E < (getCurrentEpoch pulled).toNat ∧
      (v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) ∨
        v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∨
        v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1))) ∨
      follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E = true ∨
      follows (updateDisplaced config pq) updates v E = true := by
  unfold fallWeightA PinJointRun.wA PinJoint.weightA PinJoint.bit at pos
  by_cases early : E < (getCurrentEpoch pulled).toNat
  · by_cases p : v ∈ coreSetAt pulled pq (getPreviousEpoch pulled)
    · exact .inl ⟨early, .inl p⟩
    by_cases c : v ∈ coreSetAt pulled pq (getCurrentEpoch pulled)
    · exact .inl ⟨early, .inr (.inl c)⟩
    by_cases n : v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1)
    · exact .inl ⟨early, .inr (.inr n)⟩
    refine .inr ?_
    simp only [early, ↓reduceIte, p, c, n, decide_false, Bool.false_and,
      Bool.false_eq_true] at pos
    cases a : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E <;>
      cases d : follows (updateDisplaced config pq) updates v E <;>
      cases voter : decide (v ∈ voters) <;> simp_all
  · refine .inr ?_
    simp only [early, ↓reduceIte] at pos
    cases a : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E <;>
      cases d : follows (updateDisplaced config pq) updates v E <;> simp_all

/-- **A key with a positive fall weight on B is in the counted core, or a later update moves it.**

It is in the counted current core while the drift weight counts.

Otherwise an update at or after the end's epoch admits or displaces it. -/
theorem fallWeightB_pos {config : Config} {pq : .pq ≤ fork} {counted : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {updates : List (BeaconState preset fork)}
    {v : ValidatorIndex} {E : ℕ} (pos : 0 < fallWeightB config pq counted voters updates v E) :
    (E < (getCurrentEpoch counted).toNat ∧
      v ∈ coreSetAt counted pq (getCurrentEpoch counted)) ∨
      follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E = true ∨
      follows (updateDisplaced config pq) updates v E = true := by
  unfold fallWeightB PinJointRun.wB PinJoint.weightB PinJoint.bit at pos
  by_cases early : E < (getCurrentEpoch counted).toNat
  · by_cases c : v ∈ coreSetAt counted pq (getCurrentEpoch counted)
    · exact .inl ⟨early, c⟩
    refine .inr ?_
    simp only [early, ↓reduceIte, c, decide_false] at pos
    cases a : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E <;>
      cases d : follows (updateDisplaced config pq) updates v E <;>
      cases o : decide (v ∈ quorumVoters counted \ voters) <;> simp_all
    omega
  · refine .inr ?_
    simp only [early, ↓reduceIte] at pos
    cases a : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E <;>
      cases d : follows (updateDisplaced config pq) updates v E <;> simp_all

/-- **A key active at the previous epoch and again later is active now.**

From PQ, take a run from `x` to `X` and a key active at `X` in an epoch `t` from `x`'s epoch on.

If it was active at `x`'s previous epoch, it is active at `x`'s epoch.

Its activation is assigned and kept, and an assigned exit is kept past `t`.

So a key that the run keeps active is upcoming at an end, or it pays nothing there. -/
theorem active_now_of_prev_of_later {x X : ForkedBeaconState preset}
    (holds : Invariant x.state) (run : Run config checks x X) (pq : .pq ≤ x.fork) {i : ℕ}
    {t : Epoch} (prev : isActiveAt x.state (getPreviousEpoch x.state) i = true)
    (later : isActiveAt X.state t i = true) (from_ : getCurrentEpoch x.state ≤ t) :
    isActiveAt x.state (getCurrentEpoch x.state) i = true := by
  obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp prev
  obtain ⟨w, read, activeW⟩ := isActiveAt_eq_true_iff.mp later
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active activeW
  have kept := Run.registryKept holds run (.inr (Nat.le_trans (by decide) pq))
  obtain ⟨w', read', life⟩ := kept.life.validators i v found
  rw [read, Option.some.injEq] at read'
  subst read'
  refine isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨UInt64.le_trans active.1 (getPreviousEpoch_le x.state), ?_⟩
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · -- The current epoch is below the sentinel, as the later epoch `t` is below the exit.
    rw [far]
    exact UInt64.lt_of_le_of_lt from_ (UInt64.lt_of_lt_of_le activeW.2 (by
      rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt_succ (w.exitEpoch.toNat_lt)))
  · rw [← life.exitEpoch far]
    exact UInt64.lt_of_le_of_lt from_ activeW.2

/-- **A key in a later core is active at the end's epoch, or was not active the epoch before.**

From PQ, take a run from `x` to `X` whose attesting sets are well formed at `X`.

A key in `X`'s core of an epoch `t` from `x`'s epoch on is active at `x`'s epoch.

Otherwise it was not active at `x`'s previous epoch, so the end of `x`'s epoch does not pay it. -/
theorem active_or_idle_of_core {x X : ForkedBeaconState preset} (holds : Invariant x.state)
    (run : Run config checks x X) (pq : .pq ≤ x.fork) (pqX : .pq ≤ X.fork)
    (wf : AttestingSetsWellFormed X.state) {v : ValidatorIndex} {t : Epoch}
    (member : v ∈ coreSetAt X.state pqX t) (from_ : getCurrentEpoch x.state ≤ t) :
    isActiveAt x.state (getCurrentEpoch x.state) v.toNat = true ∨
      isActiveAt x.state (getPreviousEpoch x.state) v.toNat = false := by
  cases prev : isActiveAt x.state (getPreviousEpoch x.state) v.toNat
  · exact .inr rfl
  · exact .inl (active_now_of_prev_of_later holds run pq prev
      (PinBranchDrift.active_of_coreSetAt pqX wf member) from_)

/-- An update of a branch admits or displaces a key at or after an epoch `E`.

Then the key is active at the branch's last state in an epoch after `E`.

An admitted key is in the next update's read core, or in the last state's core.

A displaced key is in the update's read core. -/
theorem active_later_of_follows (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (wf : AttestingSetsWellFormed last) {v : ValidatorIndex} {E : ℕ}
    (moved : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E = true ∨
      follows (updateDisplaced config pq) updates v E = true) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt last t v.toNat = true := by
  have lengthEq := branch.length_eq
  have lastBound := getCurrentEpoch_succ_lt_farFuture twoSlots last
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The epoch `split + k`, below the last state's, as an epoch.
  have epochOf : ∀ k, (getCurrentEpoch split).toNat + k ≤ (getCurrentEpoch last).toNat →
      ∃ t : Epoch, t.toNat = (getCurrentEpoch split).toNat + k := fun k le =>
    ⟨UInt64.ofNat ((getCurrentEpoch split).toNat + k), by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
  have spanOf : ∀ i, i < updates.length →
      (getCurrentEpoch split).toNat + i + 2 ≤ (getCurrentEpoch last).toNat := fun i h => by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; omega
  rcases moved with admitted | displaced
  · obtain ⟨x, member, hx⟩ := List.any_eq_true.mp admitted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
    have epochJ := branch.epoch_eq j h
    have written := (Finset.mem_sdiff.mp hx.1).1
    obtain ⟨t, tNat⟩ := epochOf (j + 2) (by have := spanOf j h; omega)
    refine ⟨t, by omega, ?_⟩
    by_cases inner : j + 1 < updates.length
    · -- The next update reads the core that this one writes.
      rw [← branch.read_succ j inner] at written
      exact branch.active_of_read window genesis pre (j + 1) inner written t (by omega)
    · -- The last update writes the last state's current core.
      rw [← branch.coreSetAt_eq_written_of_fresh window twoSlots pre j h t (by omega)
        (by rcases max_choice (getCurrentEpoch split).toNat
              ((getCurrentEpoch last).toNat - 1) with e | e <;>
            rw [e] at lengthEq <;> omega)] at written
      exact PinBranchDrift.active_of_coreSetAt pq wf written
  · obtain ⟨x, member, hx⟩ := List.any_eq_true.mp displaced
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
    have epochJ := branch.epoch_eq j h
    have read := (Finset.mem_filter.mp hx.1).1
    obtain ⟨t, tNat⟩ := epochOf (j + 1) (by have := spanOf j h; omega)
    exact ⟨t, by omega, branch.active_of_read window genesis pre j h read t (by omega)⟩

/-- **A key with a positive fall weight on A at an end is active there, or was idle before it.**

Take an end's input `z` on a run to the call's state, at an epoch `E` from the split's on.

The key's weight comes from a core of the call, or from a later update of branch A.

Either way it is active at the call's state in an epoch from `E` on.

So it is active at `E`, or it was not active at `E - 1` and the end does not pay it. -/
theorem active_or_idle_of_fallWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) (holds : Invariant z)
    (toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex}
    (pos : 0 < fallWeightA config pq pulled voters updates v (getCurrentEpoch z).toNat) :
    isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false := by
  -- An epoch from `E` on at which the call's state has the key active.
  obtain ⟨t, from_, later⟩ : ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧
      isActiveAt pulled t v.toNat = true := by
    rcases fallWeightA_pos pos with ⟨early, core⟩ | moved
    · have prevNat := getPreviousEpoch_toNat pulled
      have nextBound := getCurrentEpoch_succ_lt_farFuture twoSlots pulled
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rcases core with p | c | n
      · exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf p⟩
      · exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf c⟩
      · refine ⟨_, ?_, PinBranchDrift.active_of_coreSetAt pq wf n⟩
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact active_later_of_follows window twoSlots genesis pre branch wf moved
  cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
  · exact .inr rfl
  · exact .inl (active_now_of_prev_of_later holds toPulled (Nat.le_refl _) prev later
      (UInt64.le_iff_toNat_le.mpr from_))

/-- **A key with a positive fall weight on B at an end is active there, or was idle before it.**

Take an end's input `z` on a run to the counted state, at an epoch `E` from the split's on.

The key's weight comes from the counted core, or from a later update of branch B.

Either way it is active at the counted state in an epoch from `E` on. -/
theorem active_or_idle_of_fallWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) (holds : Invariant z)
    (toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex}
    (pos : 0 < fallWeightB config pq counted voters updates v (getCurrentEpoch z).toNat) :
    isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false := by
  obtain ⟨t, from_, later⟩ : ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧
      isActiveAt counted t v.toNat = true := by
    rcases fallWeightB_pos pos with ⟨early, core⟩ | moved
    · exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf core⟩
    · exact active_later_of_follows window twoSlots genesis pre branch wf moved
  cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
  · exact .inr rfl
  · exact .inl (active_now_of_prev_of_later holds toCounted (Nat.le_refl _) prev later
      (UInt64.le_iff_toNat_le.mpr from_))

/-- A key active at a state's epoch is upcoming there, for a window that reaches that epoch. -/
theorem pinUpcomingAt_of_active_now {state : BeaconState preset fork} {windowEnd : Epoch} {i : ℕ}
    (reach : getCurrentEpoch state ≤ windowEnd)
    (active : isActiveAt state (getCurrentEpoch state) i = true) :
    pinUpcomingAt state windowEnd i = true := by
  simp [pinUpcomingAt, reach, active]

/-- **A key with a positive fall weight on A at an end is upcoming there, or was idle before it.**

The window reaches the end's epoch. -/
theorem upcoming_or_idle_of_fallWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) (holds : Invariant z)
    (toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex} {windowEnd : Epoch} (reach : getCurrentEpoch z ≤ windowEnd)
    (pos : 0 < fallWeightA config pq pulled voters updates v (getCurrentEpoch z).toNat) :
    pinUpcomingAt z windowEnd v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false :=
  (active_or_idle_of_fallWeightA_pos window twoSlots genesis pre branch wf holds toPulled
    pos).imp_left (pinUpcomingAt_of_active_now reach)

/-- **A key with a positive fall weight on B at an end is upcoming there, or was idle before it.**

The window reaches the end's epoch. -/
theorem upcoming_or_idle_of_fallWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) (holds : Invariant z)
    (toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex} {windowEnd : Epoch} (reach : getCurrentEpoch z ≤ windowEnd)
    (pos : 0 < fallWeightB config pq counted voters updates v (getCurrentEpoch z).toNat) :
    pinUpcomingAt z windowEnd v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false :=
  (active_or_idle_of_fallWeightB_pos window twoSlots genesis pre branch wf holds toCounted
    pos).imp_left (pinUpcomingAt_of_active_now reach)

/-- **A key active later on a run exits after the run's first epoch.**

From PQ, a key active at `X` in an epoch `t` from `x`'s epoch on has its exit after `x`'s epoch.

An assigned exit at `x` is kept to `X`, where it is after `t`. -/
theorem exits_after_of_active_later {x X : ForkedBeaconState preset} (holds : Invariant x.state)
    (run : Run config checks x X) (pq : .pq ≤ x.fork) {i : ℕ} {t : Epoch} {v : Validator}
    (found : x.state.validators.data[i]? = some v)
    (later : isActiveAt X.state t i = true) (from_ : getCurrentEpoch x.state ≤ t) :
    getCurrentEpoch x.state < v.exitEpoch := by
  obtain ⟨w, read, activeW⟩ := isActiveAt_eq_true_iff.mp later
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
  have kept := Run.registryKept holds run (.inr (Nat.le_trans (by decide) pq))
  obtain ⟨w', read', life⟩ := kept.life.validators i v found
  rw [read, Option.some.injEq] at read'
  subst read'
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · rw [far]
    refine UInt64.lt_of_le_of_lt from_ (UInt64.lt_of_lt_of_le activeW.2 ?_)
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ (w.exitEpoch.toNat_lt)
  · rw [← life.exitEpoch far]
    exact UInt64.lt_of_le_of_lt from_ activeW.2

/-- A key that a branch update admits or displaces is held along the branch's run.

An admitted key is in the next update's read core, or in the last state's current core.

A displaced key is in its update's read core. -/
theorem held_of_follows (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    (toLast : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) {v : ValidatorIndex} {E : ℕ}
    (moved : follows (fun x => updateWritten config pq x \ updateRead pq x) updates v E = true ∨
      follows (updateDisplaced config pq) updates v E = true) :
    PinRunHeld config checks pq split last v := by
  have lengthEq := branch.length_eq
  rcases moved with admitted | displaced
  · obtain ⟨x, member, hx⟩ := List.any_eq_true.mp admitted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
    have written := (Finset.mem_sdiff.mp hx.1).1
    by_cases inner : j + 1 < updates.length
    · rw [← branch.read_succ j inner] at written
      exact branch.held_of_read pre (j + 1) inner written
    · -- The last update writes the last state's current core.
      have lastBound : (getCurrentEpoch last).toNat < 2 ^ 64 := UInt64.toNat_lt _
      have spread : (getCurrentEpoch split).toNat + j + 2 = (getCurrentEpoch last).toNat := by
        rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with
          e | e <;> rw [e] at lengthEq <;> omega
      rw [← branch.coreSetAt_eq_written_of_fresh window twoSlots pre j h (getCurrentEpoch last)
        (by omega) (by omega)] at written
      exact ⟨last, ⟨toLast⟩, ⟨.nil⟩,
        Finset.mem_union_left _ (Finset.mem_union_right _ written)⟩
  · obtain ⟨x, member, hx⟩ := List.any_eq_true.mp displaced
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
    exact branch.held_of_read pre j h (Finset.mem_filter.mp hx.1).1

/-- **A key with a positive fall weight on A is held along the run to the call's state.** -/
theorem held_of_fallWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} {split pulled : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex} {E : ℕ} (pos : 0 < fallWeightA config pq pulled voters updates v E) :
    PinRunHeld config checks pq split pulled v := by
  rcases fallWeightA_pos pos with ⟨-, core⟩ | moved
  · refine ⟨pulled, ⟨toPulled⟩, ⟨.nil⟩, ?_⟩
    simp only [heldCoreSets, Finset.mem_union]
    rcases core with p | c | n
    · exact .inl (.inl p)
    · exact .inl (.inr c)
    · exact .inr n
  · exact held_of_follows window twoSlots pre branch toPulled moved

/-- **A key with a positive fall weight on B is held along the run to the counted state.** -/
theorem held_of_fallWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} {split counted : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {voters : Finset ValidatorIndex} {v : ValidatorIndex} {E : ℕ}
    (pos : 0 < fallWeightB config pq counted voters updates v E) :
    PinRunHeld config checks pq split counted v := by
  rcases fallWeightB_pos pos with ⟨-, core⟩ | moved
  · exact ⟨counted, ⟨toCounted⟩, ⟨.nil⟩,
      Finset.mem_union_left _ (Finset.mem_union_right _ core)⟩
  · exact held_of_follows window twoSlots pre branch toCounted moved

/-- **A key with a positive rise weight on A is a voter, or a later update credits it.** -/
theorem riseWeightA_pos {pq : .pq ≤ fork} {pulled : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {updates : List (BeaconState preset fork)}
    {v : ValidatorIndex} {E : ℕ} (pos : 0 < riseWeightA pq pulled voters updates v E) :
    (E < (getCurrentEpoch pulled).toNat ∧ v ∈ voters) ∨
      follows (creditedAt pq) updates v E = true := by
  unfold riseWeightA PinJointRun.wA PinJoint.weightA PinJoint.bit at pos
  cases credit : follows (creditedAt pq) updates v E
  · refine .inl ?_
    by_cases early : E < (getCurrentEpoch pulled).toNat
    · refine ⟨early, ?_⟩
      by_contra out
      simp only [early, ↓reduceIte, out, decide_false, credit] at pos
      split_ifs at pos <;> omega
    · simp [early, credit] at pos
  · exact .inr rfl

/-- **A key with a positive rise weight on B is a counted voter, or a later update credits it.** -/
theorem riseWeightB_pos {pq : .pq ≤ fork} {counted : BeaconState preset fork}
    {voters : Finset ValidatorIndex} {updates : List (BeaconState preset fork)}
    {v : ValidatorIndex} {E : ℕ} (pos : 0 < riseWeightB pq counted voters updates v E) :
    (E < (getCurrentEpoch counted).toNat ∧ v ∈ quorumVoters counted \ voters) ∨
      follows (creditedAt pq) updates v E = true := by
  unfold riseWeightB PinJointRun.wB PinJoint.weightB PinJoint.bit at pos
  cases credit : follows (creditedAt pq) updates v E
  · refine .inl ?_
    by_cases early : E < (getCurrentEpoch counted).toNat
    · refine ⟨early, ?_⟩
      by_contra out
      simp only [early, ↓reduceIte, out, decide_false, credit] at pos
      split_ifs at pos <;> omega
    · simp [early, credit] at pos
  · exact .inr rfl

/-- **A key that a later update of a branch credits is active after the update's epoch.**

A credited key is in the update's read core, as a displaced key is. -/
theorem active_later_of_credited (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ fork}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
    (pre : Run config checks g ⟨fork, split⟩)
    (branch : PinBranchUpdates config checks pq split last updates)
    {v : ValidatorIndex} {E : ℕ} (credited : follows (creditedAt pq) updates v E = true) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt last t v.toNat = true := by
  have lengthEq := branch.length_eq
  have lastBound := getCurrentEpoch_succ_lt_farFuture twoSlots last
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  obtain ⟨x, member, hx⟩ := List.any_eq_true.mp credited
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
  have epochJ := branch.epoch_eq j h
  have read := (Finset.mem_filter.mp hx.1).1
  have span : (getCurrentEpoch split).toNat + j + 2 ≤ (getCurrentEpoch last).toNat := by
    rcases max_choice (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) with e | e
    · rw [e] at lengthEq; omega
    · rw [e] at lengthEq; omega
  let t : Epoch := UInt64.ofNat ((getCurrentEpoch split).toNat + (j + 1))
  have tNat : t.toNat = (getCurrentEpoch split).toNat + (j + 1) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨t, by omega, branch.active_of_read window genesis pre j h read t (by omega)⟩

/-- **A key with a positive rise weight on A at an end is active there, or was idle before it.**

Its weight comes from the call's voters, in its current core, or from a later credit on A.

Either way it is active at the call's state in an epoch from `E` on. -/
theorem active_or_idle_of_riseWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) (holds : Invariant z)
    (toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) {v : ValidatorIndex}
    (pos : 0 < riseWeightA pq pulled voters updates v (getCurrentEpoch z).toNat) :
    isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false := by
  obtain ⟨t, from_, later⟩ : ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧
      isActiveAt pulled t v.toNat = true := by
    rcases riseWeightA_pos pos with ⟨early, voter⟩ | credited
    · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf (voting voter)⟩
    · exact active_later_of_credited window twoSlots genesis pre branch credited
  cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
  · exact .inr rfl
  · exact .inl (active_now_of_prev_of_later holds toPulled (Nat.le_refl _) prev later
      (UInt64.le_iff_toNat_le.mpr from_))

/-- **A key with a positive rise weight on B at an end is active there, or was idle before it.**

Its weight comes from the counted quorum, or from a later credit on B.

The quorum lies in the counted state's current or previous core (`quorumVoters_subset_pq`).

Either way it is active at the counted state in an epoch from `E` on. -/
theorem active_or_idle_of_riseWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) (holds : Invariant z)
    (toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex}
    (pos : 0 < riseWeightB pq counted voters updates v (getCurrentEpoch z).toNat) :
    isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false := by
  obtain ⟨t, from_, later⟩ : ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧
      isActiveAt counted t v.toNat = true := by
    rcases riseWeightB_pos pos with ⟨early, voter⟩ | credited
    · rcases Finset.mem_union.mp (quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp voter).1)
        with current | previous
      · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf current⟩
      · have prevNat := getPreviousEpoch_toNat counted
        exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf previous⟩
    · exact active_later_of_credited window twoSlots genesis pre branch credited
  cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
  · exact .inr rfl
  · exact .inl (active_now_of_prev_of_later holds toCounted (Nat.le_refl _) prev later
      (UInt64.le_iff_toNat_le.mpr from_))

end EthLib.Consensus.Models.Network.PinDeepJoint
