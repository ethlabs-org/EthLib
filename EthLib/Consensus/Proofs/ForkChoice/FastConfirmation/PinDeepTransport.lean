module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointInflow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepEnds
import EthLib.Consensus.Proofs.StakeFall.Window
import EthLib.Consensus.Proofs.Transition.IneligibleRewardsPq
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepCarry

/-!
# The end transport past depth 4

This is a piece of the deep pin producer (pq-orbit-swarm task 350, part 2).

The deep end bounds charge each end its kept rise and falls at its own fixed epoch.

`PinDeepEndsTransport` bounds those parts by the call's, so the weighted ends meet the call.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run's weighted deep end parts are at most the call's, weight by weight.**

At each epoch end of the run, the end's own kept rise and falls are at most the call's parts.

So each weighted sum is at most the call's part times the weights of the epochs the run crosses. -/
theorem runDeepEndParts_le_call (fin : BeaconState preset .pq) (windowEnd : Epoch)
    (callParts : ReserveParts) (wRise wFall : ℕ → ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        (pinEndGainLoss config z fin (activityFixedEpoch z)).keptRise ≤ callParts.keptRise ∧
          (pinEndGainLoss config z fin (activityFixedEpoch z)).falls ≤ callParts.falls) :
    PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepRestPart config fin) wRise
        run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wRise k) * callParts.keptRise ∧
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin) wFall
        run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wFall k) * callParts.falls :=
  ⟨PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wRise _ run
      fun z u computed member crossing => (bound z u computed member crossing).1,
    PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wFall _ run
      fun z u computed member crossing => (bound z u computed member crossing).2⟩

/-- A step's departure charge reads the key's effective balance at the step's input. -/
theorem _root_.EthLib.Consensus.Step.departureCharge_amount {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {c : DirectSafety.DepartureCharge}
    (member : c ∈ step.departureCharges) : c.amount = effectiveAt x c.index := by
  unfold Step.departureCharges at member
  obtain ⟨⟨v, i⟩, inList, hit⟩ := List.mem_filterMap.mp member
  rw [List.mem_zipIdx_iff_getElem?] at inList
  dsimp only at hit inList
  cases found : y.state.validators.data[i]? with
  | none => rw [found] at hit; cases hit
  | some next =>
    rw [found] at hit
    dsimp only at hit
    split at hit
    · rw [Option.some.injEq] at hit
      subst hit
      simp [effectiveAt, ← Array.getElem?_toList, inList]
    · cases hit

/-- A key's fall at a step that ends an epoch, while its exit is not yet assigned at the input. -/
def _root_.EthLib.Consensus.Step.keyEndFallOpen (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : ℕ :=
  if (x.state.validators.data[i]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) then step.keyEndFall i
  else 0

/-- A key's falls at a run's epoch ends while its exit is not yet assigned. -/
def _root_.EthLib.Consensus.Run.keyEndFallOpen (i : ℕ) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => pre.keyEndFallOpen i + step.keyEndFallOpen i

/-- From PQ, a key charged after a run falls along it by at most its falls with no exit.

A charge later means that its exit is not assigned at any state of the run. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_le_keyEndFallOpen
    {x m : ForkedBeaconState preset} (pre : Run config checks x m) (pq : .pq ≤ x.fork) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks m y)
      {c : DirectSafety.DepartureCharge}, c ∈ tail.departureCharges →
      effectiveAt x c.index - effectiveAt m c.index ≤ pre.keyEndFallOpen c.index := by
  induction pre with
  | nil => intro _ _ _ _; simp
  | @snoc u middle pre' step ih =>
    intro y tail c member
    have later : c ∈ ((Run.nil.snoc step).append tail).departureCharges := by
      rw [Run.departureCharges_append]
      exact List.mem_append_right _ member
    have before := ih _ later
    -- The exit is not assigned at `u`: a charge comes later.
    have open_ : (u.state.validators.data[c.index]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) := by
      cases found : u.state.validators.data[c.index]? with
      | none => rfl
      | some v =>
        simp only [Option.all_some, beq_iff_eq]
        by_contra assigned
        exact ((Run.nil.snoc step).append tail).departure_charge_ne_of_assigned c.index v found
          assigned c later rfl
    have uPq : .pq ≤ u.fork := Nat.le_trans pq (fork_le_of_chainSteps pre'.chainSteps)
    have stepFall := (Run.nil.snoc step).effectiveAt_sub_le_keyEndFall uPq c.index
    simp only [Run.keyEndFall, Nat.zero_add] at stepFall
    simp only [Run.keyEndFallOpen, Step.keyEndFallOpen, open_, ↓reduceIte]
    omega

/-- **From PQ, a departure booked along a run reads at least the start, less the falls before it.**

Only the key's falls while its exit is not yet assigned count. -/
theorem _root_.EthLib.Consensus.Run.departureCharge_amount_ge_open {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {c : DirectSafety.DepartureCharge}
    (member : c ∈ run.departureCharges) :
    effectiveAt x c.index - run.keyEndFallOpen c.index ≤ c.amount := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle after pre step ih =>
    simp only [Run.departureCharges, List.mem_append] at member
    simp only [Run.keyEndFallOpen]
    rcases member with early | here
    · have := ih early
      omega
    · rw [step.departureCharge_amount here]
      have := pre.effectiveAt_sub_le_keyEndFallOpen pq (Run.nil.snoc step)
        (by simpa [Run.departureCharges] using here)
      omega

/-- **From PQ, repricing the bookings after the split costs at most those keys' falls before them.**

Outside the cohort a key's price is its effective balance at the split.

Each booking reads at least that, less the key's end falls while its exit is not assigned. -/
theorem repricing_le_keyEndFallOpen {split last pulled fin : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (post : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false)
    (charged : PinPostBooked config checks run post booked) :
    stake (pinPrice split pulled fin) post - stake booked post ≤
      ∑ v ∈ post, run.keyEndFallOpen v.toNat := by
  unfold stake
  have each : ∀ v ∈ post, pinPrice split pulled fin v ≤ booked v + run.keyEndFallOpen v.toNat := by
    intro v member
    obtain ⟨c, inRun, index, amount⟩ := charged v member
    have ge := run.departureCharge_amount_ge_open (Nat.le_refl _) inRun
    rw [index, amount] at ge
    have price : pinPrice split pulled fin v = effectiveAt ⟨.pq, split⟩ v.toNat := by
      simp [pinPrice, outside v member, balanceAt, effectiveAt]
    omega
  have := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib] at this
  omega

/-- **From PQ, the repricing of the due keys' bookings is at most their caps at the call.**

A due key's repricing is at most its price at the split, its effective balance there.

That is at most its cap at the split, and caps only rise along the run to the call. -/
theorem repricing_due_le_pinDueCaps {g : ForkedBeaconState preset}
    {split pulled fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (toSplit : Run config checks g ⟨.pq, split⟩)
    (toPulled : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false) :
    ∑ v ∈ post with pinDueMember pulled fin v.toNat = true,
        (pinPrice split pulled fin v - booked v) ≤ pinDueCaps pulled fin := by
  -- Each due key's repricing is at most its cap at the call.
  have each : ∀ v ∈ post, pinPrice split pulled fin v - booked v ≤
      PinTerms.capAt ⟨.pq, pulled⟩ v.toNat := by
    intro v member
    have price : pinPrice split pulled fin v = effectiveAt ⟨.pq, split⟩ v.toNat := by
      simp [pinPrice, outside v member, balanceAt, effectiveAt]
    have atSplit := effectiveAt_le_capAt_of_run genesis toSplit caps v.toNat
    have rises := StakeFall.capAt_mono toPulled caps v.toNat
    have same : StakeFall.capAt ⟨.pq, pulled⟩ v.toNat = PinTerms.capAt ⟨.pq, pulled⟩ v.toNat := rfl
    have sameSplit : capAt ⟨.pq, split⟩ v.toNat = StakeFall.capAt ⟨.pq, split⟩ v.toNat := rfl
    omega
  -- Off the registry at the call the cap is `0`, so only its due positions count.
  calc ∑ v ∈ post with pinDueMember pulled fin v.toNat = true,
        (pinPrice split pulled fin v - booked v)
      ≤ ∑ v ∈ post with pinDueMember pulled fin v.toNat = true,
          PinTerms.capAt ⟨.pq, pulled⟩ v.toNat :=
        Finset.sum_le_sum fun v member => each v (Finset.mem_filter.mp member).1
    _ = ∑ i ∈ (post.filter fun v => pinDueMember pulled fin v.toNat = true).image UInt64.toNat,
          PinTerms.capAt ⟨.pq, pulled⟩ i := by
        rw [Finset.sum_image fun a _ b _ eq => UInt64.toNat_inj.mp eq]
    _ ≤ pinDueCaps pulled fin := by
        unfold pinDueCaps
        rw [← Finset.sum_filter_add_sum_filter_not _ (· < pulled.validators.data.size)]
        have outer : ∑ i ∈ ((post.filter fun v => pinDueMember pulled fin v.toNat = true).image
            UInt64.toNat).filter (fun i => ¬ i < pulled.validators.data.size),
            PinTerms.capAt ⟨.pq, pulled⟩ i = 0 :=
          Finset.sum_eq_zero fun i member => by
            have far := (Finset.mem_filter.mp member).2
            simp [PinTerms.capAt, Array.getElem?_eq_none (Nat.le_of_not_lt far)]
        rw [outer, Nat.add_zero]
        refine Finset.sum_le_sum_of_subset fun i member => ?_
        obtain ⟨inImage, inside⟩ := Finset.mem_filter.mp member
        obtain ⟨v, inPost, rfl⟩ := Finset.mem_image.mp inImage
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside,
          (Finset.mem_filter.mp inPost).2⟩

/-- **A key that is not a due member, yet unslashed and not exited at `fin`, has nothing due.**

Outside the cohort, unslashed and exiting later, a key with a partial due in the window is due.

So the queue at `fin` holds no partial of it due by the call's next epoch. -/
theorem dueAmount_eq_zero_of_not_dueMember {pulled fin : BeaconState preset .pq}
    {v : ValidatorIndex} (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false) {w : Validator}
    (found : fin.validators.data[v.toNat]? = some w) (clean : w.slashed = false)
    (live : getCurrentEpoch fin < w.exitEpoch) :
    PinPartialQueue.dueAmount ((getCurrentEpoch pulled).toNat + 1) v
      (fin.pendingPartialWithdrawals (by decide)).data.toList = 0 := by
  unfold PinPartialQueue.dueAmount
  have empty : ((fin.pendingPartialWithdrawals (by decide)).data.toList.filter fun x =>
      x.validatorIndex = v ∧ x.withdrawableEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro x member hit
    simp only [decide_eq_true_eq] at hit
    apply Bool.false_ne_true
    rw [← notDue]
    simp only [pinDueMember, outside, found, clean, live, Bool.not_false, Bool.true_and,
      Option.any_some, decide_true, Bool.and_true, Bool.and_self]
    simp only [pinPartialsDue, show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte,
      List.any_eq_true, List.mem_filter, decide_eq_true_eq, beq_iff_eq]
    exact ⟨x, ⟨member, hit.2⟩, by rw [hit.1]⟩
  rw [empty]
  rfl

/-- **From `fin`, the queue pays nothing by the call's next epoch to a key that is not due.**

Within the withdrawal delay the run pays at most what `fin`'s queue has due by then.

For such a key that is nothing. -/
theorem _root_.EthLib.Consensus.Run.pinPartialPaid_eq_zero_of_not_dueMember
    {pulled fin : BeaconState preset .pq} {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {v : ValidatorIndex} (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false) {w : Validator}
    (found : fin.validators.data[v.toNat]? = some w) (clean : w.slashed = false)
    (live : getCurrentEpoch fin < w.exitEpoch) :
    run.pinPartialPaid v = 0 :=
  Nat.le_zero.mp ((run.pinPartialPaid_le_due_of_pq (Nat.le_refl _) _ short endpoint v).trans_eq
    (dueAmount_eq_zero_of_not_dueMember notDue outside found clean live))

/-- **A pass of deltas with no penalty at `i` records no fall at `i`.**

Each step records a reward, which `penaltyFall` ignores, and a penalty at one index.

That penalty is `0` at `i`, and a penalty elsewhere keeps the balance at `i`. -/
theorem replayDeltas_penaltyFall_zero {fork : Fork} (source : DirectSafety.BalanceSource)
    (deltas : Array Gwei × Array Gwei) {i : ℕ} (zero : deltas.2.getD i 0 = 0)
    {pre post : DirectSafety.BalanceReplay preset fork}
    (held : ∀ e ∈ pre.2, StakeFall.penaltyFall i e = 0)
    (ok : DirectSafety.replayDeltas source deltas pre = .ok post) :
    ∀ e ∈ post.2, StakeFall.penaltyFall i e = 0 := by
  unfold DirectSafety.replayDeltas at ok
  refine foldlM_ok_invariant (fun r : DirectSafety.BalanceReplay preset fork =>
      ∀ e ∈ r.2, StakeFall.penaltyFall i e = 0) (fun r k r' prior step => ?_) held ok
  simp only [bind_ok_iff] at step
  obtain ⟨index, indexOk, mid, rewardOk, penaltyOk⟩ := step
  have indexNat : index.toNat = k := by
    cases h : Uint64.ofNatChecked k with
    | error err => simp [liftAccessor, liftArith, Except.mapError, h] at indexOk
    | ok a =>
      simp only [liftAccessor, liftArith, Except.mapError, h, Except.ok.injEq] at indexOk
      subst indexOk
      exact (Uint64.ofNatChecked_ok_iff.mp h).2
  simp only [DirectSafety.recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at rewardOk penaltyOk
  obtain ⟨_, -, s1, s1Ok, rfl⟩ := rewardOk
  obtain ⟨_, -, s2, s2Ok, rfl⟩ := penaltyOk
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (old | rfl) | rfl
  · exact prior e old
  · simp [StakeFall.penaltyFall]
  · simp only [StakeFall.penaltyFall]
    split
    · have down := actualBalanceAt_decreaseBalance (liftAccessor_ok.mp s2Ok) i
      by_cases here : k = i
      · subst here
        rw [zero] at down
        simp only [indexNat, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero] at down
        omega
      · simp only [indexNat, here, ↓reduceIte, Nat.sub_zero] at down
        omega
    · rfl

/-- **From PQ, the replay of the rewards records no fall at a position that is not eligible.**

Its flag deltas and its inactivity deltas hold no penalty there, and scaling keeps that. -/
theorem replayRewards_penaltyFall_zero_pq {fork : Fork} (pq : .pq ≤ fork)
    {pre post : DirectSafety.BalanceReplay preset fork} (indexable : pre.1.RegistryIndexable)
    {i : ℕ} (inside : i < pre.1.validators.data.size)
    (ineligible : eligibleAtPosition pre.1 pre.1.validators.data[i] i = false)
    (held : ∀ e ∈ pre.2, StakeFall.penaltyFall i e = 0)
    (ok : DirectSafety.replayRewards (config := config) pre = .ok post) :
    ∀ e ∈ post.2, StakeFall.penaltyFall i e = 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  unfold DirectSafety.replayRewards at ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact held
  rename_i genesis
  obtain ⟨ordinary, ordinaryOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨inactivity, inactivityOk, rest⟩ := bind_ok_iff.mp rest
  dsimp only at rest
  obtain ⟨scaled, scaledOk, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨mid, midOk, lastOk⟩ := bind_ok_iff.mp rest
  -- Each pass of flag deltas holds no penalty at the position.
  have rawZero : ∀ d ∈ ordinary, d.1.getD i 0 = 0 ∧ d.2.getD i 0 = 0 := by
    intro d member
    simp only [rewardPasses, genesis, altair, ↓reduceIte, ↓reduceDIte] at ordinaryOk
    obtain ⟨flag, _, computed⟩ := mapM_ok_mem ordinaryOk _ member
    obtain ⟨_, _, _, _, _, _, _, _, entries⟩ := getFlagIndexDeltas_getD indexable computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact empty tested.symm
  have scaledZero : ∀ d ∈ scaled, d.2.getD i 0 = 0 := by
    intro d member
    obtain ⟨source, sourceIn, computed⟩ := mapM_ok_mem scaledOk _ member
    exact (scaleOrbitDeltas_getD_zero pq computed (rawZero source sourceIn).1
      (rawZero source sourceIn).2).2
  have midHeld := foldlM_ok_invariant_of_mem (fun r : DirectSafety.BalanceReplay preset fork =>
      ∀ e ∈ r.2, StakeFall.penaltyFall i e = 0)
    (fun r d r' member prior step => replayDeltas_penaltyFall_zero _ d (scaledZero d member)
      prior step) held midOk
  have inactivityZero : inactivity.2.getD i 0 = 0 := by
    obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
      inactivityOk
    obtain ⟨eligible, tested, -, penalty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact penalty (.inl tested.symm)
  exact replayDeltas_penaltyFall_zero _ inactivity inactivityZero midHeld lastOk

/-- **From Electra, the slashings keep the balance of a validator that is not slashed.**

Only a slashed validator owes the delayed penalty. -/
theorem processSlashings_balance_of_unslashed {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) {i : ℕ} {v : Validator}
    (found : s.validators.data[i]? = some v) (clean : v.slashed = false) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
  obtain ⟨_, _, -, -, each⟩ := processSlashings_balances_of_electra electra indexable ok
  obtain ⟨w, readW, after⟩ := (each i).1 (Array.getElem?_eq_some_iff.mp found).1
  rw [found, Option.some.injEq] at readW
  subst readW
  have notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) v := fun due => by
    have flag := due.1
    rw [clean] at flag
    exact Bool.false_ne_true flag
  simp only [notDue, ↓reduceIte, Option.map_id'] at after
  simp only [actualBalanceAt, after]

/-- **A slashing lowers no balance but the slashed key's, at every fork.**

It debits the slashed key, and credits the proposer and the whistleblower.

From Gloas it also cancels the proposer's pending builder payments, which hold no balance. -/
theorem slashValidator_balance_ge_of_ne {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) {i : ℕ}
    (other : index.toNat ≠ i) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  obtain ⟨run, final⟩ := slashValidator_ok ok
  obtain ⟨v, found, _⟩ := initiateValidatorExit_ok run.exitedOk
  have exited := (effectiveBalance_initiateValidatorExit found run.exitedOk).1
  have marked : run.marked.balances = s.balances := by
    obtain ⟨_, put⟩ := setValidator_ok run.markedOk
    rw [put]
    exact exited
  have down := actualBalanceAt_decreaseBalance run.loweredOk i
  simp only [other, ↓reduceIte, Nat.sub_zero] at down
  have one := actualBalanceAt_increaseBalance run.raisedOk i
  have two := actualBalanceAt_increaseBalance run.lastOk i
  have resultBal : actualBalanceAt ⟨fork, run.result⟩ i = actualBalanceAt ⟨fork, run.last⟩ i := by
    unfold SlashValidatorRun.result
    split <;> rfl
  have start : actualBalanceAt ⟨fork, { run.marked with slashings := run.slashings }⟩ i =
      actualBalanceAt ⟨fork, s⟩ i := by
    simp only [actualBalanceAt, marked]
  rw [final, resultBal]
  rw [start] at down
  omega

/-- A slashing that leaves position `i` unslashed did not slash it, so it lowered no balance there.

It also leaves the flag at `i` as it was. -/
theorem slashValidator_of_unslashed_after {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) {i : ℕ}
    (clean : (slashedFlagAt t i).getD false = false) :
    (slashedFlagAt s i).getD false = false ∧
      actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  obtain ⟨flag, others⟩ := slashValidator_slashedFlag ok
  have other : index.toNat ≠ i := by
    rintro rfl
    cases read : getValidator t index with
    | error e => simp [slashedFlag, read, Except.map] at flag
    | ok v =>
      have marked : v.slashed = true := by
        simpa [slashedFlag, read, Except.map] using flag
      rw [slashedFlagAt, getValidator_eq_ok_iff.mp read] at clean
      simp [marked] at clean
  exact ⟨by rw [← others i (Ne.symm other)]; exact clean,
    slashValidator_balance_ge_of_ne ok other⟩

/-- **A fold of slashings that leaves position `i` unslashed lowers no balance there.** -/
theorem slashIfSlashable_fold_of_unslashed {fork : Fork} {i : ℕ} :
    ∀ (xs : List ValidatorIndex) (st r : BeaconState preset fork × Bool),
      xs.foldlM (slashIfSlashable config) st = .ok r →
      (slashedFlagAt r.1 i).getD false = false →
      (slashedFlagAt st.1 i).getD false = false ∧
        actualBalanceAt ⟨fork, st.1⟩ i ≤ actualBalanceAt ⟨fork, r.1⟩ i
  | [], st, r, ok, clean => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨clean, Nat.le_refl _⟩
  | x :: xs, st, r, ok, clean => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    obtain ⟨cleanMid, upper⟩ := slashIfSlashable_fold_of_unslashed xs mid r rest clean
    obtain ⟨st0, any⟩ := st
    simp only [slashIfSlashable, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨v, -, step⟩ := step
    split at step
    · obtain ⟨t, slashed, done⟩ := bind_ok_iff.mp step
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      obtain ⟨cleanSt, lower⟩ := slashValidator_of_unslashed_after (liftAccessor_ok.mp slashed)
        cleanMid
      exact ⟨cleanSt, Nat.le_trans lower upper⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at step
      subst step
      exact ⟨cleanMid, upper⟩

/-- A proposer slashing that leaves position `i` unslashed lowers no balance there. -/
theorem processProposerSlashing_of_unslashed_after {fork : Fork} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks s slashing = .ok t) {i : ℕ}
    (clean : (slashedFlagAt t i).getD false = false) :
    (slashedFlagAt s i).getD false = false ∧
      actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i :=
  slashValidator_of_unslashed_after (slashValidator_of_processProposerSlashing ok) clean

/-- An attester slashing that leaves position `i` unslashed lowers no balance there. -/
theorem processAttesterSlashing_of_unslashed_after {fork : Fork} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s slashing = .ok t) {i : ℕ}
    (clean : (slashedFlagAt t i).getD false = false) :
    (slashedFlagAt s i).getD false = false ∧
      actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i :=
  slashIfSlashable_fold_of_unslashed _ (s, false) (t, true)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok) clean

/-- A step with a frame keeps a slashed flag set, so a key unslashed after it was unslashed before.
-/
theorem _root_.EthLib.Consensus.Frame.clean_before {fork : Fork}
    {s t : BeaconState preset fork} (frame : Frame s t) {i : ℕ}
    (clean : (slashedFlagAt t i).getD false = false) :
    (slashedFlagAt s i).getD false = false := by
  cases atS : s.validators.data[i]? with
  | none => simp [slashedFlagAt, atS]
  | some old =>
    have inside := (Array.getElem?_eq_some_iff.mp atS).1
    have atT := Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside frame.registryGrows)
    rw [slashedFlagAt, atT] at clean
    simp only [Option.map_some, Option.getD_some] at clean
    cases flag : old.slashed
    · simp [slashedFlagAt, atS, flag]
    · have := frame.slashed i old _ atS atT flag
      rw [clean] at this
      cases this

/-- While a key stays unslashed, no recorded penalty, inactivity or slashing event lowered it. -/
def NoPenaltyFallWhileClean {fork : Fork} (i : ℕ) (r : DirectSafety.BalanceReplay preset fork) :
    Prop :=
  (slashedFlagAt r.1 i).getD false = false → ∀ e ∈ r.2, StakeFall.penaltyFall i e = 0

/-- A carried pass with a frame keeps `NoPenaltyFallWhileClean`. -/
theorem NoPenaltyFallWhileClean.carry {fork : Fork} {i : ℕ}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : DirectSafety.BalanceReplay preset fork}
    (frame : ∀ t, action pre.1 = .ok t → Frame pre.1 t)
    (held : NoPenaltyFallWhileClean i pre) (ok : DirectSafety.carryBalance action pre = .ok post) :
    NoPenaltyFallWhileClean i post := by
  simp only [DirectSafety.carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨t, actionOk, rfl⟩ := ok
  exact fun clean => held ((frame t actionOk).clean_before clean)

/-- A recorded pass with a frame keeps `NoPenaltyFallWhileClean`.

A penalty-type pass must lower no balance of a key it leaves unslashed. -/
theorem NoPenaltyFallWhileClean.record {fork : Fork} {i : ℕ}
    {source : DirectSafety.BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (ℕ × ℕ)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : DirectSafety.BalanceReplay preset fork}
    (frame : ∀ t, action pre.1 = .ok t → Frame pre.1 t)
    (gentle : ∀ t, action pre.1 = .ok t →
      (source = .penalties ∨ source = .inactivity ∨ source = .slashings) →
      (slashedFlagAt t i).getD false = false →
      actualBalanceAt ⟨fork, pre.1⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i)
    (held : NoPenaltyFallWhileClean i pre)
    (ok : DirectSafety.recordBalance source limits action pre = .ok post) :
    NoPenaltyFallWhileClean i post := by
  simp only [DirectSafety.recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, -, t, actionOk, rfl⟩ := ok
  intro clean e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with old | rfl
  · exact held ((frame t actionOk).clean_before clean) e old
  · simp only [StakeFall.penaltyFall]
    split
    · rename_i penaltyType
      have := gentle t actionOk penaltyType clean
      omega
    · rfl

/-- **From PQ, a block's replay lowers no key it leaves unslashed at a penalty-type event.**

Before its slashings the replay records no penalty-type event at all.

Its slashings lower no key they leave unslashed, and its attestations keep the slashed flags. -/
theorem gloasBlockBalanceReplay_noPenaltyFallWhileClean {fork : Fork} (pq : .pq ≤ fork)
    {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {post : DirectSafety.BalanceReplay preset fork}
    (replayed : DirectSafety.gloasBlockBalanceReplay (config := config) (checks := checks) gloas
      engine s block = .ok post) (i : ℕ) :
    NoPenaltyFallWhileClean i post := by
  simp only [DirectSafety.gloasBlockBalanceReplay, bind_ok_iff] at replayed
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, revealed, revealedOk, voted,
    votedOk, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, rest⟩ := replayed
  -- Before the slashings each event is of a source that `penaltyFall` ignores.
  let Q : DirectSafety.BalanceReplay preset fork → Prop := fun r =>
    ∀ e ∈ r.2, StakeFall.penaltyFall i e = 0
  have carry : ∀ {action : BeaconState preset fork →
      Except TransitionError (BeaconState preset fork)}
      {a b : DirectSafety.BalanceReplay preset fork}, Q a →
      DirectSafety.carryBalance action a = .ok b → Q b := by
    intro action a b held ok
    simp only [DirectSafety.carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact held
  have paidFree : Q paid := fun e member => by
    rcases DirectSafety.parentBalanceReplay_sources paidOk e member with old | excess
    · simp at old
    · simp [StakeFall.penaltyFall, excess]
  have headedFree := carry paidFree headedOk
  have executedFree : Q executed := by
    simp only [DirectSafety.recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at executedOk
    obtain ⟨_, -, _, -, rfl⟩ := executedOk
    intro e member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact headedFree e old
    · simp [StakeFall.penaltyFall]
  have revealedFree := carry executedFree revealedOk
  have votedFree : Q voted := by
    split at votedOk
    · exact carry revealedFree votedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      exact votedOk ▸ revealedFree
  -- From the slashings on, the invariant reads the flag at the current state.
  have startHeld : NoPenaltyFallWhileClean i voted := fun _ => votedFree
  have proposedHeld : NoPenaltyFallWhileClean i proposed :=
    foldlM_ok_invariant (fun r => NoPenaltyFallWhileClean i r)
      (fun r sl r' prior ok => NoPenaltyFallWhileClean.record
        (fun t okT => (frame_processProposerSlashing okT).toFrame)
        (fun t okT _ clean => (processProposerSlashing_of_unslashed_after okT clean).2)
        prior ok) startHeld proposedOk
  have slashedHeld : NoPenaltyFallWhileClean i slashed :=
    foldlM_ok_invariant (fun r => NoPenaltyFallWhileClean i r)
      (fun r sl r' prior ok => NoPenaltyFallWhileClean.record
        (fun t okT => (frame_processAttesterSlashing okT).toFrame)
        (fun t okT _ clean => (processAttesterSlashing_of_unslashed_after okT clean).2)
        prior ok) proposedHeld slashedOk
  have attestedHeld : NoPenaltyFallWhileClean i attested :=
    foldlM_ok_invariant (fun r => NoPenaltyFallWhileClean i r)
      (fun r att r' prior ok => NoPenaltyFallWhileClean.record
        (fun t okT => frame_processAttestation okT)
        (fun t _ source => by rcases source with h | h | h <;> cases h)
        prior ok) slashedHeld attestedOk
  -- From PQ the block ends with its attestations.
  split at rest
  · rename_i before
    exact absurd pq (Nat.not_le.mpr (Nat.lt_of_lt_of_le before (by decide)))
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact rest ▸ attestedHeld

/-- A key unslashed at the end of a persistence was unslashed at its start. -/
theorem _root_.EthLib.Consensus.SlashedPersistence.clean_before {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} (kept : SlashedPersistence s t)
    {i : ℕ} (clean : (slashedFlagAt t i).getD false = false) :
    (slashedFlagAt s i).getD false = false := by
  cases atS : s.validators.data[i]? with
  | none => simp [slashedFlagAt, atS]
  | some old =>
    cases flag : old.slashed
    · simp [slashedFlagAt, atS, flag]
    · obtain ⟨w, atT, marked⟩ := kept i old atS flag
      simp [slashedFlagAt, atT, marked] at clean

/-- **From PQ, a block step lowers no key it leaves unslashed at a penalty-type event.** -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_block_noPenaltyFall {fork : Fork}
    (pq : .pq ≤ fork) {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) {i : ℕ}
    (clean : (slashedFlagAt t i).getD false = false) :
    ∀ e ∈ events, StakeFall.penaltyFall i e = 0 :=
  gloasBlockBalanceReplay_noPenaltyFallWhileClean pq
    (Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) replayed) i clean

/-- **A slot inside an epoch records no penalty-type event.**

Its only events are those of the fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot_inside_noPenaltyFall
    {x y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks x = .ok y)
    (inside : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (i : ℕ) : ∀ e ∈ events, StakeFall.penaltyFall i e = 0 := by
  obtain ⟨_, _, crossings, -, -, -, crossingOk, kept | boundary⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  · intro e member
    have crossed := DirectSafety.upgradeBalanceReplay_crossing crossingOk e (kept.2 ▸ member)
    simp [StakeFall.penaltyFall, crossed]
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, next, sum, -, last, -⟩ := boundary
    have atNat := congrArg UInt64.toNat last
    rw [UInt64.toNat_mod, sum] at atNat
    exact absurd atNat inside

/-- **From PQ, a run inside one epoch lowers no key unslashed at its end by a penalty-type event.**

Its blocks lower no key they leave unslashed, and its slots record only fork-upgrade events.

A key unslashed at the end was unslashed after each step, since no step clears a slashed flag. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_noPenaltyFall_of_same_epoch
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (high : ℕ)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    {i : ℕ} (clean : (slashedFlagAt y.state i).getD false = false) :
    ∀ e ∈ events, StakeFall.penaltyFall i e = 0 := by
  induction run generalizing events with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    simp [← replayed]
  | @snoc middle last pre step ih =>
    have midEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (same ▸ step.chainStep.currentEpoch_le)
        (currentEpoch_le_of_chainSteps pre.chainSteps)
    have midFork : middle.fork = x.fork := pre.fork_eq_of_same_epoch midEpoch
    have midClean := step.slashedPersistence.clean_before clean
    -- Each event of the step itself lowers no key that the step leaves unslashed.
    have stepFree : ∀ stepEvents, step.balanceEvents = .ok stepEvents →
        ∀ e ∈ stepEvents, StakeFall.penaltyFall i e = 0 := by
      cases step with
      | block engine signed due ok =>
        exact fun _ stepOk => Step.balanceEvents_block_noPenaltyFall
          (by rw [← midFork] at pq; exact pq) stepOk clean
      | slot ok =>
        intro _ stepOk
        refine Step.balanceEvents_slot_inside_noPenaltyFall ok ?_ stepOk i
        -- The slot after the step is in the same epoch, so it does not start one.
        have succ := (advanceSlotAcross_cases ok).1
        have eq := congrArg UInt64.toNat (same.trans midEpoch.symm)
        simp only [getCurrentEpoch_toNat] at eq
        have after := Nat.mod_add_div last.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
        have before := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
        rw [eq, succ] at after
        omega
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have priorFree := ih midEpoch priorOk midClean
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨stepEvents, stepOk, rfl⟩ := rest
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact priorFree e old
      · exact stepFree stepEvents stepOk e new
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      exact rest ▸ priorFree

/-- **From PQ, an in-epoch run charges nothing to a key it leaves unslashed and the queue skips.**

No penalty-type event lowers it.

The queue payments it records are at most what the run counts, which is nothing. -/
theorem _root_.EthLib.Consensus.Run.charged_eq_zero_of_same_epoch
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (high : ℕ)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    {v : ValidatorIndex} (clean : (slashedFlagAt y.state v.toNat).getD false = false)
    (unpaid : run.pinPartialPaid v = 0) :
    StakeFall.charged v.toNat events = 0 := by
  have penalties := run.balanceEvents_noPenaltyFall_of_same_epoch pq same high replayed clean
  have paid := run.partialPaid_le_pinPartialPaid_of_same_epoch pq same high replayed v.toNat
  rw [UInt64.ofNat_toNat, unpaid] at paid
  have onlyPaid : events.map (fun e => StakeFall.penaltyFall v.toNat e +
      StakeFall.partialPaid v.toNat e) = events.map (StakeFall.partialPaid v.toNat) :=
    List.map_congr_left fun e member => by rw [penalties e member, Nat.zero_add]
  unfold StakeFall.charged
  rw [onlyPaid]
  omega

/-- **From PQ, an idle key that is not due keeps its effective balance across the end's crossing.**

The run from `fin` pays it nothing from the queue, so neither does the epoch before the crossing.

Unslashed at the end, it takes no penalty-type fall either, so the epoch charges it nothing. -/
theorem effectiveAt_le_at_crossing_of_idle_notDue {g R z z' : ForkedBeaconState preset}
    {pulled fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (fromFin : Run config checks ⟨.pq, fin⟩ R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false) {w : Validator}
    (foundFin : fin.validators.data[v.toNat]? = some w) (cleanFin : w.slashed = false)
    (liveFin : getCurrentEpoch fin < w.exitEpoch)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    effectiveAt z v.toNat ≤ effectiveAt z' v.toNat := by
  have whole := (fromFin.append pre).pinPartialPaid_eq_zero_of_not_dueMember short endpoint
    notDue outside foundFin cleanFin liveFin
  rw [Run.pinPartialPaid_append] at whole
  have clean : (slashedFlagAt z.state v.toNat).getD false = false := by
    simp [slashedFlagAt, found, unslashed]
  exact effectiveAt_le_at_crossing_of_idle_uncharged genesis history pre pq caps hysteresis same
    ok within next bands withdrawDelay delays lookahead found exits unslashed capped idle cappedR
    replayed (pre.charged_eq_zero_of_same_epoch pq same _ replayed clean (by omega))

/-- A slot that does not lower a key's effective balance records no end fall for it. -/
theorem _root_.EthLib.Consensus.Step.keyEndFall_slot_eq_zero_of_le {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z') {i : ℕ}
    (kept : effectiveAt z i ≤ effectiveAt z' i) :
    (Step.slot ok).keyEndFall i = 0 := by
  simp only [Step.keyEndFall]
  split <;> omega

/-- **A key that exits later and is not upcoming at the fixed epoch was idle the epoch before.**

Active then, it would be active now, since it exits later, and so upcoming. -/
theorem isActiveAt_previous_eq_false_of_not_upcoming {fork : Fork} (z : BeaconState preset fork)
    {i : ℕ} {v : Validator} (found : z.validators.data[i]? = some v)
    (live : getCurrentEpoch z < v.exitEpoch)
    (notUp : pinUpcomingAt z (activityFixedEpoch z) i = false) :
    isActiveAt z (getPreviousEpoch z) i = false := by
  cases prev : isActiveAt z (getPreviousEpoch z) i with
  | false => rfl
  | true =>
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_true, decide_eq_true_eq] at prev
    have now : isActiveAt z (getCurrentEpoch z) i = true := by
      simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt64.le_trans prev.1 (getPreviousEpoch_le z), live⟩
    have up : pinUpcomingAt z (activityFixedEpoch z) i = true := by
      simp [pinUpcomingAt, getCurrentEpoch_le_activityFixedEpoch, now]
    rw [notUp] at up
    cases up

/-- **From PQ, unslashed keys fall at an end by at most its fall part, if only upcoming ones fall.**

The upcoming keys fall by at most the end's falls, read at its own fixed epoch.

The others keep their effective balance across the end. -/
theorem endFall_le_deepFallPart {g z' : ForkedBeaconState preset} {z fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok z')
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z).toNat + 1)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (keys : Finset ValidatorIndex) (parts : ReserveParts)
    (clean : ∀ v ∈ keys,
      ((z'.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false)
    (kept : ∀ v ∈ keys, pinUpcomingAt z (activityFixedEpoch z) v.toNat = false →
      effectiveAt ⟨.pq, z⟩ v.toNat ≤ effectiveAt z' v.toNat) :
    ∑ v ∈ keys, (effectiveAt ⟨.pq, z⟩ v.toNat - effectiveAt z' v.toNat) ≤
      deepFallPart config fin z parts := by
  rw [← Finset.sum_filter_add_sum_filter_not keys
    (fun v => pinUpcomingAt z (activityFixedEpoch z) v.toNat = true)]
  have idle : ∑ v ∈ keys.filter (fun v => ¬pinUpcomingAt z (activityFixedEpoch z) v.toNat = true),
      (effectiveAt ⟨.pq, z⟩ v.toNat - effectiveAt z' v.toNat) = 0 :=
    Finset.sum_eq_zero fun v member => by
      obtain ⟨inKeys, notUp⟩ := Finset.mem_filter.mp member
      exact Nat.sub_eq_zero_of_le (kept v inKeys (by simpa using notUp))
  rw [idle, Nat.add_zero]
  exact PinBranchDrift.pinEndFall_le_falls (Nat.le_refl _) genesis history ok .nil rfl next
    within bands withdrawDelay caps window delays (fun v member => (Finset.mem_filter.mp member).2)
    (fun v member => clean v (Finset.mem_filter.mp member).1)

/-- **From PQ, keys' open falls along a run are at most its end parts, when each end's are.**

Each epoch end of the run bounds the keys' falls there by its part, read at its input. -/
theorem _root_.EthLib.Consensus.Run.sum_keyEndFallOpen_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (fin : BeaconState preset .pq)
    (windowEnd : Epoch) (part : BeaconState preset .pq → ReserveParts → ℕ)
    (keys : Finset ValidatorIndex)
    (bound : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ keys, (Step.slot computed).keyEndFallOpen v.toNat ≤
          part z (pinEndGainLoss config z fin windowEnd)) :
    ∑ v ∈ keys, run.keyEndFallOpen v.toNat ≤
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd part (fun _ => 1) run := by
  induction run with
  | nil => simp [Run.keyEndFallOpen, PinBranchDrift.runEndPartWeightedAt]
  | @snoc middle last pre step ih =>
    have before := ih fun z u computed member crossing =>
      bound z u computed (.earlier member step) crossing
    -- PQ is the last fork, so every state of the run is at PQ.
    have midPq : middle.fork = .pq := by
      have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      generalize middle.fork = f at late
      cases f <;> first | rfl | exact absurd late (by decide)
    have one : ∑ v ∈ keys, step.keyEndFallOpen v.toNat ≤
        PinBranchDrift.stepEndPartWeightedAt config fin windowEnd part (fun _ => 1)
          (getCurrentEpoch x.state).toNat step := by
      cases step with
      | block => simp [Step.keyEndFallOpen, Step.keyEndFall]
      | slot ok =>
        obtain ⟨f, st⟩ := middle
        dsimp only at midPq
        subst midPq
        simp only [PinBranchDrift.stepEndPartWeightedAt, ↓reduceDIte, cast_eq, Nat.one_mul]
        split
        · rename_i crossing
          exact bound st last ok (.last pre (Step.slot ok)) crossing
        · rename_i inside
          simp [Step.keyEndFallOpen, Step.keyEndFall, inside]
    simp only [Run.keyEndFallOpen, Finset.sum_add_distrib, PinBranchDrift.runEndPartWeightedAt]
    omega

/-- **From PQ, repricing the bookings after the split costs at most the run's deep fall parts.**

Each booking reads at least its key's price, less the key's falls while its exit is open.

At each end those falls are at most the end's deep fall part, so the run's parts bound them. -/
theorem repricing_le_deepFallParts {split last pulled fin : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (windowEnd : Epoch)
    (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false)
    (charged : PinPostBooked config checks run post booked)
    (ends : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ post, (Step.slot computed).keyEndFallOpen v.toNat ≤
          deepFallPart config fin z (pinEndGainLoss config z fin windowEnd)) :
    stake (pinPrice split pulled fin) post - stake booked post ≤
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin)
        (fun _ => 1) run :=
  (repricing_le_keyEndFallOpen run post booked outside charged).trans
    (run.sum_keyEndFallOpen_le (Nat.le_refl _) fin windowEnd _ post ends)

/-- At a slot, keys' open falls are the falls of the keys whose exit is open at its input. -/
theorem _root_.EthLib.Consensus.Step.sum_keyEndFallOpen_slot_le {z u : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks z = .ok u) (keys : Finset ValidatorIndex) :
    ∑ v ∈ keys, (Step.slot computed).keyEndFallOpen v.toNat ≤
      ∑ v ∈ keys.filter (fun v =>
          (z.state.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true),
        (effectiveAt z v.toNat - effectiveAt u v.toNat) := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [Step.keyEndFallOpen, Step.keyEndFall]
  split <;> (try split) <;> omega

/-- **From PQ, keys' open falls at an end are at most its deep fall part.**

Only the keys whose exit is open at the end's input count.

Those are unslashed after it, and the ones not upcoming keep their effective balance. -/
theorem sum_keyEndFallOpen_le_deepFallPart {g u : ForkedBeaconState preset}
    {z fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, z⟩)
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u)
    (next : (getCurrentEpoch u.state).toNat = (getCurrentEpoch z).toNat + 1)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (keys : Finset ValidatorIndex) (parts : ReserveParts)
    (clean : ∀ v ∈ keys,
      (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true →
        ((u.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false)
    (kept : ∀ v ∈ keys,
      (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true →
        pinUpcomingAt z (activityFixedEpoch z) v.toNat = false →
          effectiveAt ⟨.pq, z⟩ v.toNat ≤ effectiveAt u v.toNat) :
    ∑ v ∈ keys, (Step.slot computed).keyEndFallOpen v.toNat ≤
      deepFallPart config fin z parts :=
  (Step.sum_keyEndFallOpen_slot_le computed keys).trans
    (endFall_le_deepFallPart genesis history computed next within bands withdrawDelay caps
      window delays _ parts
      (fun v member => clean v (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2)
      (fun v member => kept v (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2))

/-- **From PQ, a key not upcoming at an end and not due keeps its effective balance across it.**

Exiting later, it was idle in the epoch before, so the idle case applies. -/
theorem effectiveAt_le_at_crossing_of_notUpcoming_notDue {g R z z' : ForkedBeaconState preset}
    {pulled fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (fromFin : Run config checks ⟨.pq, fin⟩ R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (notUp : pinUpcomingAt z.state (activityFixedEpoch z.state) v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false) {w : Validator}
    (foundFin : fin.validators.data[v.toNat]? = some w) (cleanFin : w.slashed = false)
    (liveFin : getCurrentEpoch fin < w.exitEpoch)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    effectiveAt z v.toNat ≤ effectiveAt z' v.toNat :=
  effectiveAt_le_at_crossing_of_idle_notDue genesis history fromFin pre pq caps hysteresis same ok
    within next bands withdrawDelay delays lookahead found exits unslashed capped
    (isActiveAt_previous_eq_false_of_not_upcoming z.state found exits notUp) cappedR short
    endpoint notDue outside foundFin cleanFin liveFin replayed

/-- **The counted branch crosses at most `d - 1` epochs after the split, at depth `d`.**

The split is at or after `fin`, and the counted state is at most one epoch after the call. -/
theorem counted_sub_split_le_depth {split pulled counted fin : BeaconState preset .pq}
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat ≤ pinDepth pulled fin - 1 := by
  have depthNat : pinDepth pulled fin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  omega

/-- **From PQ, at the end of `fin`'s own epoch, a key falls by at most its balance at `fin`.**

Effective balances do not move inside an epoch, so the end's input reads `fin`'s. -/
theorem endFall_le_balanceAt_fin {fin : BeaconState preset .pq} {z z' : ForkedBeaconState preset}
    (fromFin : Run config checks ⟨.pq, fin⟩ z)
    (same : getCurrentEpoch z.state = getCurrentEpoch fin) (i : ℕ) :
    effectiveAt z i - effectiveAt z' i ≤ balanceAt fin i := by
  rw [PinBranchDrift.effectiveAt_of_same_epoch fromFin (Nat.le_refl _) same i]
  exact Nat.sub_le _ _

/-- **From PQ, keys' open falls along a run fit its end parts, plus one extra at one epoch's end.**

The end of epoch `e0` may exceed its part by `extra`; a run crosses that end at most once. -/
theorem _root_.EthLib.Consensus.Run.sum_keyEndFallOpen_le_extra {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (fin : BeaconState preset .pq)
    (windowEnd : Epoch) (part : BeaconState preset .pq → ReserveParts → ℕ)
    (keys : Finset ValidatorIndex) (e0 : Epoch) (extra : ℕ)
    (bound : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ keys, (Step.slot computed).keyEndFallOpen v.toNat ≤
          part z (pinEndGainLoss config z fin windowEnd) +
            (if getCurrentEpoch z = e0 then extra else 0)) :
    ∑ v ∈ keys, run.keyEndFallOpen v.toNat ≤
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd part (fun _ => 1) run +
        (if e0 < getCurrentEpoch y.state then extra else 0) := by
  induction run with
  | nil => simp [Run.keyEndFallOpen, PinBranchDrift.runEndPartWeightedAt]
  | @snoc middle last pre step ih =>
    have before := ih fun z u computed member crossing =>
      bound z u computed (.earlier member step) crossing
    have midPq : middle.fork = .pq := by
      have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      generalize middle.fork = f at late
      cases f <;> first | rfl | exact absurd late (by decide)
    have forward := currentEpoch_le_of_chainSteps (.single step.chainStep)
    -- Once past `e0`, the run stays past it.
    have mono : (if e0 < getCurrentEpoch middle.state then extra else 0) ≤
        (if e0 < getCurrentEpoch last.state then extra else 0) := by
      split
      · rename_i past
        simp [UInt64.lt_of_lt_of_le past forward]
      · exact Nat.zero_le _
    -- The step adds its part, and the extra only at the end of `e0`, which leaves `e0` behind.
    have one : ∑ v ∈ keys, step.keyEndFallOpen v.toNat +
        (if e0 < getCurrentEpoch middle.state then extra else 0) ≤
        PinBranchDrift.stepEndPartWeightedAt config fin windowEnd part (fun _ => 1)
          (getCurrentEpoch x.state).toNat step +
          (if e0 < getCurrentEpoch last.state then extra else 0) := by
      cases step with
      | block =>
        simp only [Step.keyEndFallOpen, Step.keyEndFall, ite_self, Finset.sum_const_zero,
          Nat.zero_add, PinBranchDrift.stepEndPartWeightedAt]
        exact mono
      | slot ok =>
        obtain ⟨f, st⟩ := middle
        dsimp only at midPq
        subst midPq
        dsimp only at mono ⊢
        simp only [PinBranchDrift.stepEndPartWeightedAt, ↓reduceDIte, cast_eq, Nat.one_mul]
        by_cases crossing : getCurrentEpoch st < getCurrentEpoch last.state
        · simp only [crossing, ↓reduceIte]
          have here := bound st last ok (.last pre (Step.slot ok)) crossing
          by_cases at0 : getCurrentEpoch st = e0
          · have past : e0 < getCurrentEpoch last.state := at0 ▸ crossing
            have notYet : ¬ e0 < getCurrentEpoch st := by rw [at0]; exact UInt64.lt_irrefl _
            simp only [notYet, past, ↓reduceIte]
            simp only [at0, ↓reduceIte] at here
            omega
          · simp only [at0, ↓reduceIte, Nat.add_zero] at here
            omega
        · simp only [crossing, ↓reduceIte]
          have zero : ∑ v ∈ keys, (Step.slot ok).keyEndFallOpen v.toNat = 0 :=
            Finset.sum_eq_zero fun v _ => by
              simp only [Step.keyEndFallOpen, Step.keyEndFall]
              split <;> simp_all
          omega
    simp only [Run.keyEndFallOpen, Finset.sum_add_distrib, PinBranchDrift.runEndPartWeightedAt]
    omega

/-- **From PQ, the repricing of the post-split bookings fits the due caps and the deep fall parts.**

The due keys' repricing is at most their caps at the call.

Each other key reprices by at most its open falls.

The run's ends bound those, with one extra at the end of epoch `e0`. -/
theorem repricing_le_due_add_deepFallParts {g : ForkedBeaconState preset}
    {split last pulled fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (toSplit : Run config checks g ⟨.pq, split⟩)
    (toPulled : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (windowEnd e0 : Epoch) (extra : ℕ)
    (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false)
    (charged : PinPostBooked config checks run post booked)
    (ends : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ post with pinDueMember pulled fin v.toNat = false,
            (Step.slot computed).keyEndFallOpen v.toNat ≤
          deepFallPart config fin z (pinEndGainLoss config z fin windowEnd) +
            (if getCurrentEpoch z = e0 then extra else 0)) :
    stake (pinPrice split pulled fin) post - stake booked post ≤
      pinDueCaps pulled fin +
        PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin)
          (fun _ => 1) run + extra := by
  -- Each key reprices by at most its open falls.
  have each : ∀ v ∈ post,
      pinPrice split pulled fin v - booked v ≤ run.keyEndFallOpen v.toNat := by
    intro v member
    obtain ⟨c, inRun, index, amount⟩ := charged v member
    have ge := run.departureCharge_amount_ge_open (Nat.le_refl _) inRun
    rw [index, amount] at ge
    have price : pinPrice split pulled fin v = effectiveAt ⟨.pq, split⟩ v.toNat := by
      simp [pinPrice, outside v member, balanceAt, effectiveAt]
    omega
  have total : stake (pinPrice split pulled fin) post - stake booked post ≤
      ∑ v ∈ post, (pinPrice split pulled fin v - booked v) := by
    unfold stake
    have := Finset.sum_le_sum (s := post) fun v (_ : v ∈ post) =>
      show pinPrice split pulled fin v ≤ (pinPrice split pulled fin v - booked v) + booked v by
        omega
    rw [Finset.sum_add_distrib] at this
    omega
  rw [← Finset.sum_filter_add_sum_filter_not post
    (fun v => pinDueMember pulled fin v.toNat = true)] at total
  have due := repricing_due_le_pinDueCaps genesis caps toSplit toPulled post booked outside
  have rest : ∑ v ∈ post with ¬pinDueMember pulled fin v.toNat = true,
      (pinPrice split pulled fin v - booked v) ≤
        PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin)
          (fun _ => 1) run + extra := by
    refine (Finset.sum_le_sum fun v member => each v (Finset.mem_filter.mp member).1).trans ?_
    have lifted := run.sum_keyEndFallOpen_le_extra (Nat.le_refl _) fin windowEnd
      (deepFallPart config fin) (post.filter fun v => pinDueMember pulled fin v.toNat = false)
      e0 extra ends
    have same : (post.filter fun v => ¬pinDueMember pulled fin v.toNat = true) =
        post.filter fun v => pinDueMember pulled fin v.toNat = false := by
      simp
    rw [same]
    split at lifted <;> omega
  omega

/-- **From PQ, an in-epoch run's idle due for a key unslashed at its end fits its queue payments.**

The run charges the key only its queue payments, which `Run.pinPartialPaid` bounds.

A charged epoch adds the downward band and one increment; an unpaid one has no idle due. -/
theorem _root_.EthLib.Consensus.Run.idleDue_le_pinPartialPaid {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (high : ℕ)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    {v : ValidatorIndex} (clean : (slashedFlagAt y.state v.toNat).getD false = false) :
    idleDue events v.toNat ≤ if run.pinPartialPaid v = 0 then 0 else
      run.pinPartialPaid v + preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have penalties := run.balanceEvents_noPenaltyFall_of_same_epoch pq same high replayed clean
  have paid := run.partialPaid_le_pinPartialPaid_of_same_epoch pq same high replayed v.toNat
  rw [UInt64.ofNat_toNat] at paid
  have onlyPaid : events.map (fun e => StakeFall.penaltyFall v.toNat e +
      StakeFall.partialPaid v.toNat e) = events.map (StakeFall.partialPaid v.toNat) :=
    List.map_congr_left fun e member => by rw [penalties e member, Nat.zero_add]
  have chargedLe : StakeFall.charged v.toNat events ≤ run.pinPartialPaid v := by
    unfold StakeFall.charged
    rw [onlyPaid]
    exact paid
  unfold idleDue
  split <;> split <;> omega

/-- A key's queue payments since a run's last epoch crossing, or since its start if none. -/
noncomputable def _root_.EthLib.Consensus.Run.lastEpochPaid {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ValidatorIndex → ℕ
  | _, .nil, _ => 0
  | _, .snoc (middle := m) (last := l) pre step, v =>
    if getCurrentEpoch m.state < getCurrentEpoch l.state then 0
    else pre.lastEpochPaid v + (Run.nil.snoc step).pinPartialPaid v

/-- **A run's payments since its last crossing are at most its payments.**

After a crossing slot, they are the payments of the segment from that slot's output. -/
theorem _root_.EthLib.Consensus.Run.lastEpochPaid_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (v : ValidatorIndex) :
    run.lastEpochPaid v ≤ run.pinPartialPaid v := by
  induction run with
  | nil => simp [Run.lastEpochPaid]
  | @snoc middle last pre step ih =>
    have split := Run.pinPartialPaid_append pre (Run.nil.snoc step) v
    simp only [Run.append] at split
    simp only [Run.lastEpochPaid]
    split <;> omega

/-- **A run's payments since its last crossing are its last segment's.**

With no crossing they are the run's own payments. -/
theorem _root_.EthLib.Consensus.Run.lastEpochPaid_segment {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (getCurrentEpoch y.state = getCurrentEpoch x.state ∧
        ∀ v, run.lastEpochPaid v = run.pinPartialPaid v) ∨
      ∃ (m0 m : ForkedBeaconState preset) (r0 : Run config checks x m0)
        (_ : advanceSlotAcross config checks m0 = .ok m) (seg : Run config checks m y),
        getCurrentEpoch m0.state < getCurrentEpoch m.state ∧
          getCurrentEpoch y.state = getCurrentEpoch m.state ∧
          ∀ v, run.lastEpochPaid v = seg.pinPartialPaid v ∧
            run.pinPartialPaid v = r0.pinPartialPaid v + seg.pinPartialPaid v := by
  induction run with
  | nil => exact .inl ⟨rfl, fun v => by simp [Run.lastEpochPaid, Run.pinPartialPaid_nil]⟩
  | @snoc middle last pre step ih =>
    have split : ∀ v, (pre.snoc step).pinPartialPaid v =
        pre.pinPartialPaid v + (Run.nil.snoc step).pinPartialPaid v := fun v => by
      have := Run.pinPartialPaid_append pre (Run.nil.snoc step) v
      simpa only [Run.append] using this
    by_cases cross : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing cross
      refine .inr ⟨middle, last, pre, ok, .nil, cross, rfl, fun v => ⟨?_, ?_⟩⟩
      · simp [Run.lastEpochPaid, cross, Run.pinPartialPaid_nil]
      · rw [split v, Run.pinPartialPaid_slot ok v, Run.pinPartialPaid_nil]
    · have sameE : getCurrentEpoch last.state = getCurrentEpoch middle.state :=
        UInt64.le_antisymm (UInt64.not_lt.mp cross)
          (currentEpoch_le_of_chainSteps (.single step.chainStep))
      have last' : ∀ v, (pre.snoc step).lastEpochPaid v =
          pre.lastEpochPaid v + (Run.nil.snoc step).pinPartialPaid v := fun v => by
        simp [Run.lastEpochPaid, cross]
      rcases ih with ⟨first, whole⟩ | ⟨m0, m, r0, ok, seg, crossed, segE, paid⟩
      · exact .inl ⟨sameE.trans first, fun v => by rw [last' v, whole v, split v]⟩
      · refine .inr ⟨m0, m, r0, ok, seg.snoc step, crossed, sameE.trans segE, fun v => ?_⟩
        have segSplit := Run.pinPartialPaid_append seg (Run.nil.snoc step) v
        simp only [Run.append] at segSplit
        obtain ⟨lastEq, paidEq⟩ := paid v
        exact ⟨by rw [last' v, lastEq, segSplit], by rw [split v, paidEq, segSplit, Nat.add_assoc]⟩

/-- A slot that crosses an epoch lands on the first slot of the next epoch. -/
theorem _root_.EthLib.Consensus.slot_mod_eq_zero_of_crossing {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    (cross : getCurrentEpoch x.state < getCurrentEpoch y.state) :
    y.state.slot % preset.SLOTS_PER_EPOCH = 0 := by
  have moved := (advanceSlotAcross_cases ok).1
  have more := UInt64.lt_iff_toNat_lt.mp cross
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, moved, Nat.succ_div] at more
  have divides : preset.SLOTS_PER_EPOCH.toNat ∣ y.state.slot.toNat := by
    by_contra outside
    rw [moved] at outside
    simp [outside] at more
  exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, Nat.mod_eq_zero_of_dvd divides]; rfl)

/-- **From PQ, after `fin`'s epoch, an idle key falls at an end by at most its epoch's payments.**

The end's epoch starts after a crossing slot of the run from `fin`.

The key falls by its idle due there: 0 if the epoch paid it nothing.

Otherwise it is the payments, the band and one increment. -/
theorem endFall_le_lastEpochPaid {g z z' : ForkedBeaconState preset}
    {fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩) (W : Run config checks ⟨.pq, fin⟩ z)
    (ok : advanceSlotAcross config checks z = .ok z')
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (later : getCurrentEpoch fin < getCurrentEpoch z.state) (within : z.state.RegistryWithinLimit)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) :
    effectiveAt z v.toNat - effectiveAt z' v.toNat ≤ if W.lastEpochPaid v = 0 then 0 else
      W.lastEpochPaid v + preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  rcases W.lastEpochPaid_segment with ⟨sameE, -⟩ | ⟨m0, m, r0, okm, seg, crossed, segE, paid⟩
  · exact absurd (sameE ▸ later) (UInt64.lt_irrefl _)
  have toM : Run config checks g m := (history.append r0).snoc (.slot okm)
  have mPq : .pq ≤ m.fork := fork_le_of_chainSteps ((Run.nil : Run config checks
    ⟨.pq, fin⟩ ⟨.pq, fin⟩).append (r0.snoc (.slot okm))).chainSteps
  have banded := hysteresis_of_run_slot genesis bands caps activation (history.append r0) okm
    (slot_mod_eq_zero_of_crossing okm crossed)
  obtain ⟨events, replayed⟩ := seg.balanceEvents_ok_any_fork (getCurrentEpoch m.state).toNat
  have historyZ : Run config checks g z := toM.append seg
  have fall := effectiveAt_le_at_crossing_of_idle genesis toM seg mPq caps banded segE ok within
    next bands withdrawDelay delays lookahead found exits unslashed
    (capped_of_run genesis historyZ caps found) idle
    (effectiveAt_le_capAt_of_run genesis toM caps _) replayed
  have clean : (slashedFlagAt z.state v.toNat).getD false = false := by
    simp [slashedFlagAt, found, unslashed]
  have due := seg.idleDue_le_pinPartialPaid mPq segE _ replayed clean
  rw [← (paid v).1] at due
  have fallEff : effectiveAt z v.toNat ≤ effectiveAt z' v.toNat + idleDue events v.toNat := fall
  split at due <;> split <;> omega

/-- An amount read at each step of a run that crosses an epoch, summed, in `ℕ`.

Only a slot crosses an epoch (`Step.eq_slot_of_crossing`). -/
def _root_.EthLib.Consensus.Run.crossSum
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc (middle := m) (last := l) pre _ =>
    pre.crossSum f + if getCurrentEpoch m.state < getCurrentEpoch l.state then f m l else 0

/-- **Per-end bounds by the payments since the last crossing sum to the run's payments.**

Each end adds at most its epoch's payments, plus `K` when they are not 0.

So the ends add at most the run's payments and `K` per end, and nothing if the run pays nothing. -/
theorem _root_.EthLib.Consensus.Run.crossSum_le_pinPartialPaid {x y : ForkedBeaconState preset}
    (W : Run config checks x y) (v : ValidatorIndex) (K : ℕ)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (bound : ∀ {m m' : ForkedBeaconState preset} (pre : Run config checks x m)
      (_ : advanceSlotAcross config checks m = .ok m'),
      getCurrentEpoch m.state < getCurrentEpoch m'.state →
        f m m' ≤ if pre.lastEpochPaid v = 0 then 0 else pre.lastEpochPaid v + K) :
    W.crossSum f + W.lastEpochPaid v ≤
      if W.pinPartialPaid v = 0 then 0 else W.pinPartialPaid v + K * W.crossSum (fun _ _ => 1) := by
  induction W with
  | nil => simp [Run.crossSum, Run.lastEpochPaid, Run.pinPartialPaid_nil]
  | @snoc middle last pre step ih =>
    have lastLe := pre.lastEpochPaid_le v
    have split : (pre.snoc step).pinPartialPaid v =
        pre.pinPartialPaid v + (Run.nil.snoc step).pinPartialPaid v := by
      have := Run.pinPartialPaid_append pre (Run.nil.snoc step) v
      simpa only [Run.append] using this
    by_cases cross : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing cross
      have here := bound pre ok cross
      simp only [Run.crossSum, Run.lastEpochPaid, cross, ↓reduceIte, Nat.add_zero, split,
        Run.pinPartialPaid_slot ok v]
      rw [Nat.mul_add, Nat.mul_one]
      split at ih <;> split at here <;> split <;> omega
    · simp only [Run.crossSum, Run.lastEpochPaid, cross, ↓reduceIte, Nat.add_zero, split]
      split at ih <;> split <;> omega

/-- A run's crossing sums add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.crossSum_append
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (tail : Run config checks m y) :
    (pre.append tail).crossSum f = pre.crossSum f + tail.crossSum f := by
  induction tail with
  | nil => simp [Run.append, Run.crossSum]
  | snoc tail step ih => simp only [Run.append, Run.crossSum, ih, Nat.add_assoc]

/-- A run crosses at most as many epochs as its epoch rises. -/
theorem _root_.EthLib.Consensus.Run.crossSum_one_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.crossSum (fun _ _ => 1) ≤
      (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat := by
  induction run with
  | nil => simp [Run.crossSum]
  | @snoc middle last pre step ih =>
    have first := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have forward := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    simp only [Run.crossSum]
    split
    · rename_i cross
      have := UInt64.lt_iff_toNat_lt.mp cross
      omega
    · omega

open Classical in
/-- A key's fall at an end after `fin`'s epoch, where it is idle, unslashed and exits later.

Elsewhere it is `0`. -/
noncomputable def finIdleFall (fin : BeaconState preset .pq) (v : ValidatorIndex)
    (z z' : ForkedBeaconState preset) : ℕ :=
  if getCurrentEpoch fin < getCurrentEpoch z.state ∧ z.state.RegistryWithinLimit ∧
      isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false ∧
      ∃ old, z.state.validators.data[v.toNat]? = some old ∧
        getCurrentEpoch z.state < old.exitEpoch ∧ old.slashed = false
  then effectiveAt z v.toNat - effectiveAt z' v.toNat else 0

/-- **From PQ, a key's gated idle falls on a run from `fin` fit its payments and a band per end.**

Each end falls by at most its epoch's idle due (`endFall_le_lastEpochPaid`).

They sum to the run's payments and the band and increment per end, or to 0 if it pays nothing. -/
theorem finIdleFall_crossSum_le {g y : ForkedBeaconState preset} {fin : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩) (W : Run config checks ⟨.pq, fin⟩ y)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (v : ValidatorIndex) :
    W.crossSum (finIdleFall fin v) ≤ if W.pinPartialPaid v = 0 then 0 else
      W.pinPartialPaid v + (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        W.crossSum (fun _ _ => 1) := by
  have total := W.crossSum_le_pinPartialPaid v
    (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (finIdleFall fin v)
    fun {m m'} pre ok cross => by
      unfold finIdleFall
      split
      · rename_i gate
        obtain ⟨later, within, idle, old, found, exits, unslashed⟩ := gate
        have next : (getCurrentEpoch m'.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
          have := (Step.slot ok).chainStep.epoch_le_succ
          have := UInt64.lt_iff_toNat_lt.mp cross
          omega
        have := endFall_le_lastEpochPaid genesis history pre ok next later within bands caps
          activation withdrawDelay delays lookahead found exits unslashed idle
        split at this <;> split <;> omega
      · exact Nat.zero_le _
  split <;> split at total <;> omega

/-- The queue's amount due for a key by the call's next epoch is `pinPartialDueAmount`. -/
theorem dueAmount_eq_pinPartialDueAmount (pulled fin : BeaconState preset .pq)
    (v : ValidatorIndex) :
    PinPartialQueue.dueAmount ((getCurrentEpoch pulled).toNat + 1) v
        (fin.pendingPartialWithdrawals (by decide)).data.toList =
      pinPartialDueAmount pulled fin v.toNat := by
  unfold PinPartialQueue.dueAmount pinPartialDueAmount pinPartialsDue
  simp only [show Fork.pectra ≤ Fork.pq from by decide, ↓reduceDIte, List.filter_filter]
  congr 2

/-- **From PQ, a key's gated idle falls from `fin` fit its due amount and a band per epoch.**

Within the withdrawal delay the run pays it at most its due amount at `fin`.

A key with no due amount is never paid, so it falls by nothing. -/
theorem finIdleFall_crossSum_le_due {g : ForkedBeaconState preset}
    {pulled fin last : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩) (W : Run config checks ⟨.pq, fin⟩ ⟨.pq, last⟩)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (v : ValidatorIndex) :
    W.crossSum (finIdleFall fin v) ≤
      if pinPartialDueAmount pulled fin v.toNat = 0 then 0 else
        pinPartialDueAmount pulled fin v.toNat +
          (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
            ((getCurrentEpoch last).toNat - (getCurrentEpoch fin).toNat) := by
  have total := finIdleFall_crossSum_le genesis history W bands caps activation withdrawDelay
    delays lookahead v
  have paid := W.pinPartialPaid_le_due_of_pq (Nat.le_refl _) _ short endpoint v
  rw [dueAmount_eq_pinPartialDueAmount] at paid
  have count := W.crossSum_one_le
  have scaled := Nat.mul_le_mul_left
    (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) count
  dsimp only at count scaled paid
  split <;> split at total <;> omega

/-- A key past `fin`'s registry has no partial due, since every queued partial names a member. -/
theorem pinPartialDueAmount_eq_zero_of_ge {pulled fin : BeaconState preset .pq}
    (inside : PartialWithdrawalsInside fin) {i : ℕ} (far : fin.validators.data.size ≤ i) :
    pinPartialDueAmount pulled fin i = 0 := by
  unfold pinPartialDueAmount pinPartialsDue
  simp only [show Fork.pectra ≤ Fork.pq from by decide, ↓reduceDIte]
  refine List.sum_eq_zero fun n mem => ?_
  obtain ⟨w, member, rfl⟩ := List.mem_map.mp mem
  obtain ⟨member, hit⟩ := List.mem_filter.mp member
  obtain ⟨queued, -⟩ := List.mem_filter.mp member
  have within := inside (by decide) w (Array.mem_toList_iff.mp queued)
  simp only [decide_eq_true_eq] at hit
  omega

/-- **Per-key bounds that vanish without a due amount sum to the due amounts and counts.**

A key with a due amount is a member of the call's registry, and keys are distinct. -/
theorem sum_le_pinDueAmounts {pulled fin : BeaconState preset .pq}
    (inside : PartialWithdrawalsInside fin)
    (grows : fin.validators.data.size ≤ pulled.validators.data.size)
    (keys : Finset ValidatorIndex) (b : ℕ) (f : ValidatorIndex → ℕ)
    (each : ∀ v ∈ keys, f v ≤ if pinPartialDueAmount pulled fin v.toNat = 0 then 0 else
      pinPartialDueAmount pulled fin v.toNat + b) :
    ∑ v ∈ keys, f v ≤ pinDueAmounts pulled fin + b * pinDueCount pulled fin := by
  let g : ℕ → ℕ := fun i =>
    if pinPartialDueAmount pulled fin i = 0 then 0 else pinPartialDueAmount pulled fin i + b
  have step : ∑ v ∈ keys, f v ≤ ∑ i ∈ keys.image UInt64.toNat, g i := by
    rw [Finset.sum_image fun a _ c _ eq => UInt64.toNat_inj.mp eq]
    exact Finset.sum_le_sum each
  have inRange : ∑ i ∈ keys.image UInt64.toNat, g i ≤
      ∑ i ∈ Finset.range pulled.validators.data.size, g i := by
    rw [← Finset.sum_filter_add_sum_filter_not (keys.image UInt64.toNat)
      (· < pulled.validators.data.size)]
    have outside : ∑ i ∈ (keys.image UInt64.toNat).filter
        (fun i => ¬ i < pulled.validators.data.size), g i = 0 :=
      Finset.sum_eq_zero fun i member => by
        have far := Nat.le_of_not_lt (Finset.mem_filter.mp member).2
        simp [g, pinPartialDueAmount_eq_zero_of_ge inside (Nat.le_trans grows far)]
    rw [outside, Nat.add_zero]
    exact Finset.sum_le_sum_of_subset fun i member =>
      Finset.mem_range.mpr (Finset.mem_filter.mp member).2
  have split : ∑ i ∈ Finset.range pulled.validators.data.size, g i =
      pinDueAmounts pulled fin + b * pinDueCount pulled fin := by
    unfold pinDueAmounts pinDueCount
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    split <;> simp_all
  omega

open PinDeepJoint in
/-- **A key with a positive fall weight on A at an epoch is active at the call later.**

Its weight comes from a core of the call, or from a later update of branch A. -/
theorem activeLater_of_fallWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex} {E : ℕ}
    (pos : 0 < fallWeightA config pq pulled voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt pulled t v.toNat = true := by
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

open PinDeepJoint in
/-- **A key with a positive fall weight on B at an epoch is active at the counted state later.**
-/
theorem activeLater_of_fallWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) {voters : Finset ValidatorIndex}
    {v : ValidatorIndex} {E : ℕ}
    (pos : 0 < fallWeightB config pq counted voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt counted t v.toNat = true := by
  rcases fallWeightB_pos pos with ⟨early, core⟩ | moved
  · exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf core⟩
  · exact active_later_of_follows window twoSlots genesis pre branch wf moved

open PinDeepJoint in
/-- **From PQ, a present, unslashed key that `deepUp` misses and that is active later was idle.**

Active the epoch before, it would be active now, so upcoming, and `deepUp` would cover it.

Active later, it exits after the end's epoch. -/
theorem idle_exits_of_missed {z : BeaconState preset .pq} {X : ForkedBeaconState preset}
    (holds : Invariant z) (run : Run config checks ⟨.pq, z⟩ X) {v : ValidatorIndex}
    {old : Validator} (found : z.validators.data[v.toNat]? = some old)
    (unslashed : old.slashed = false) (missed : deepUp ⟨.pq, z⟩ v = false)
    {t : Epoch} (later : isActiveAt X.state t v.toNat = true) (from_ : getCurrentEpoch z ≤ t) :
    isActiveAt z (getPreviousEpoch z) v.toNat = false ∧ getCurrentEpoch z < old.exitEpoch := by
  refine ⟨?_, exits_after_of_active_later holds run (Nat.le_refl _) found later from_⟩
  cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
  · rfl
  · have now := active_now_of_prev_of_later holds run (Nat.le_refl _) prev later from_
    have up := pinUpcomingAt_of_active_now (getCurrentEpoch_le_activityFixedEpoch z) now
    rw [deepUp_pq] at missed
    simp [up, slashedFlagAt, found, unslashed] at missed

open Classical in
/-- A missed key's fall at an end, where it was idle, is unslashed and exits later.

The registry there must be within its limit; elsewhere it is `0`. -/
noncomputable def gatedIdleFall (v : ValidatorIndex) (z w : ForkedBeaconState preset) : ℕ :=
  if deepUp z v = false ∧ z.state.RegistryWithinLimit ∧
      isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false ∧
      ∃ old, z.state.validators.data[v.toNat]? = some old ∧
        getCurrentEpoch z.state < old.exitEpoch ∧ old.slashed = false
  then effectiveAt z v.toNat - effectiveAt w v.toNat else 0

open PinDeepJoint in
/-- **The deep producer's choice covers every end of a branch run, with the gated due.**

A selected key is active at the branch's last state later, and unslashed there.

So a selected key that `deepUp` misses was idle, exits later and is unslashed at the end.

Its gated due is then its own fall. -/
theorem endsCovered_deep_gated {g : ForkedBeaconState preset}
    {b split last fin : BeaconState preset .pq} {fixedEnd : Epoch}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : fixedEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (within : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      full.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        z.RegistryWithinLimit) (windowEnd : Epoch)
    (U : Finset ValidatorIndex) (sel : ValidatorIndex → ℕ → Bool)
    (selFacts : ∀ v ∈ U, ∀ E, sel v E = true →
      (∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt last t v.toNat = true) ∧
        (slashedFlagAt last v.toNat).getD false = false) :
    EndsCovered config checks fin windowEnd U deepUp (deepRestPart config fin)
      (deepFallPart config fin) (fun _ _ _ => 0) gatedIdleFall sel full := by
  intro z w computed member cross
  obtain ⟨rise, fall, -⟩ := endsCovered_deep (fixedEnd := fixedEnd) genesis bands withdrawDelay
    caps activation window delays toB toSplit hysteresis startSlot splitEpoch fixed full within
    windowEnd U sel z w computed member cross
  refine ⟨rise, fun C sub covered => (Finset.sum_le_sum fun v inC => ?_).trans
    (fall C sub covered), fun v inU selected out => ?_⟩
  · have zero : idleFall deepUp v ⟨.pq, z⟩ w = 0 := by simp [idleFall, covered v inC]
    omega
  · obtain ⟨pre, post, -⟩ := Run.contains_split full (Step.slot computed) member
    cases found : z.validators.data[v.toNat]? with
    | none => simp [balanceAt, found]
    | some old =>
      obtain ⟨⟨t, from_, later⟩, cleanLast⟩ := selFacts v inU _ selected
      have runZ : Run config checks ⟨.pq, z⟩ ⟨.pq, last⟩ :=
        (Run.nil.snoc (Step.slot computed)).append post
      have cleanZ := runZ.slashedPersistence.clean_before cleanLast
      have unslashed : old.slashed = false := by
        simpa [slashedFlagAt, found] using cleanZ
      have holds : Invariant z := Run.invariant genesis.invariant ((toB.append toSplit).append pre)
      obtain ⟨idle, exits⟩ := idle_exits_of_missed holds runZ found unslashed out later
        (UInt64.le_iff_toNat_le.mpr from_)
      have gate : gatedIdleFall v ⟨.pq, z⟩ w =
          effectiveAt ⟨.pq, z⟩ v.toNat - effectiveAt w v.toNat := by
        unfold gatedIdleFall
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨out, within z w computed member cross, idle,
          old, found, exits, unslashed⟩)
      rw [gate]
      simp only [balanceAt, effectiveAt] at *
      omega

/-- A run's end amounts of a natural amount are its crossing sum. -/
theorem _root_.EthLib.Consensus.Run.endAmount_eq_crossSum {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.endAmount (fun z w => (f z w : ℤ)) = (run.crossSum f : ℤ) := by
  induction run with
  | nil => simp [Run.endAmount, Run.crossSum]
  | @snoc middle last pre step ih =>
    simp only [Run.endAmount, Run.crossSum, ih, Nat.cast_add]
    congr 1
    cases step with
    | slot ok => simp only [Step.endAmount]; split <;> simp
    | block engine signed due ok =>
      simp only [Step.endAmount]
      split
      · rename_i cross
        obtain ⟨_, eq⟩ := (Step.block engine signed due ok).eq_slot_of_crossing cross
        cases eq
      · simp

/-- After `fin`'s epoch, a key's gated idle fall at an end is at most its fall that `fin` gates. -/
theorem gatedIdleFall_le_finIdleFall {fin : BeaconState preset .pq} {v : ValidatorIndex}
    {z w : ForkedBeaconState preset} (later : getCurrentEpoch fin < getCurrentEpoch z.state) :
    gatedIdleFall v z w ≤ finIdleFall fin v z w := by
  unfold gatedIdleFall finIdleFall
  split
  · rename_i gate
    have both := And.intro later gate.2
    simp only [both, true_and, ↓reduceIte, le_refl]
  · exact Nat.zero_le _

/-- **A key gated idle at an end in `fin`'s own epoch is a finalized idle key of `fin`.**

Registry lifecycle keeps its activation, so it was idle at `fin`'s previous epoch too.

Its exit at `fin` is either kept or far in the future, and slashing persists. -/
theorem pinFinIdleMember_of_gate {fin : BeaconState preset .pq} {z : ForkedBeaconState preset}
    (fromFin : Run config checks ⟨.pq, fin⟩ z)
    (same : getCurrentEpoch z.state = getCurrentEpoch fin) {i : ℕ}
    (idle : isActiveAt z.state (getPreviousEpoch z.state) i = false) {old : Validator}
    (found : z.state.validators.data[i]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false) :
    i < fin.validators.data.size ∧ pinFinIdleMember fin fin i = true := by
  have size := PinBranchDrift.size_of_same_epoch fromFin (Nat.le_refl _) same
  have lt : i < fin.validators.data.size := by
    rw [← size]
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨a, finFound⟩ : ∃ a, fin.validators.data[i]? = some a :=
    ⟨_, Array.getElem?_eq_getElem lt⟩
  have kept := Run.registryKept_of_sides fromFin (.inr (show Fork.izar ≤ Fork.pq by decide))
  obtain ⟨w, read, life⟩ := kept.life.validators i a finFound
  rw [found, Option.some.injEq] at read
  subst read
  -- Slashing persists along the run, so the key is unslashed at `fin`.
  have clean : a.slashed = false := by
    cases flag : a.slashed
    · rfl
    · obtain ⟨u, r, marked⟩ := fromFin.slashedPersistence i a finFound flag
      rw [found, Option.some.injEq] at r
      subst r
      simp [unslashed] at marked
  have prev : getPreviousEpoch z.state = getPreviousEpoch fin := by
    unfold getPreviousEpoch
    rw [same]
  have below : old.exitEpoch ≤ FAR_FUTURE_EPOCH := by
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ old.exitEpoch.toNat_lt
  -- An activation at or before `fin`'s previous epoch is kept, so the key was idle at `fin` too.
  have idleFin : isActiveAt fin (getPreviousEpoch fin) i = false := by
    cases act : isActiveAt fin (getPreviousEpoch fin) i
    · rfl
    · obtain ⟨b, fb, active⟩ := isActiveAt_eq_true_iff.mp act
      rw [finFound, Option.some.injEq] at fb
      subst fb
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      have set : a.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        intro far
        have top : getPreviousEpoch fin < FAR_FUTURE_EPOCH :=
          UInt64.lt_of_lt_of_le active.2 (by
            rw [UInt64.le_iff_toNat_le]
            exact Nat.le_of_lt_succ a.exitEpoch.toNat_lt)
        rw [far] at active
        exact absurd active.1 (UInt64.not_le.mpr top)
      have sameAct := life.activationEpoch set
      have now : isActiveAt z.state (getPreviousEpoch z.state) i = true := by
        refine isActiveAt_eq_true_iff.mpr ⟨old, found, ?_⟩
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
        rw [sameAct, prev]
        exact ⟨active.1, UInt64.lt_of_le_of_lt (prev ▸ getPreviousEpoch_le z.state) exits⟩
      rw [idle] at now
      exact absurd now (by decide)
  -- The exit at `fin` is kept from `z`, or far in the future.
  have exitFin : getCurrentEpoch fin < a.exitEpoch := by
    by_cases far : a.exitEpoch = FAR_FUTURE_EPOCH
    · rw [far, ← same]
      exact UInt64.lt_of_lt_of_le exits below
    · rw [← life.exitEpoch far, ← same]
      exact exits
  refine ⟨lt, ?_⟩
  simp [pinFinIdleMember, idleFin, finFound, clean, exitFin]

/-- **From PQ, the gated falls at an end in `fin`'s own epoch fit `pinFinIdleFalls`.**

Each gated key is an idle key of `fin` (`pinFinIdleMember_of_gate`).

Its fall there is at most its balance at `fin` (`endFall_le_balanceAt_fin`).

Keys are distinct. -/
theorem sum_gatedIdleFall_le_pinFinIdleFalls {fin state : BeaconState preset .pq}
    {z w : ForkedBeaconState preset} (fromFin : Run config checks ⟨.pq, fin⟩ z)
    (same : getCurrentEpoch z.state = getCurrentEpoch fin) (keys : Finset ValidatorIndex) :
    ∑ v ∈ keys, gatedIdleFall v z w ≤ pinFinIdleFalls state fin := by
  let g : ℕ → ℕ := fun i =>
    if i < fin.validators.data.size ∧ pinFinIdleMember state fin i = true then balanceAt fin i
    else 0
  have each : ∀ v ∈ keys, gatedIdleFall v z w ≤ g v.toNat := by
    intro v _
    unfold gatedIdleFall
    split
    · rename_i gate
      obtain ⟨_, _, idle, old, found, exits, clean⟩ := gate
      have member := pinFinIdleMember_of_gate fromFin same idle found exits clean
      have fits := endFall_le_balanceAt_fin (z' := w) fromFin same v.toNat
      -- The idle test reads only the finalized state.
      have idleKey : pinFinIdleMember state fin v.toNat = true := member.2
      simp only [g, member.1, idleKey, and_self, ↓reduceIte]
      exact fits
    · exact Nat.zero_le _
  have step : ∑ v ∈ keys, gatedIdleFall v z w ≤ ∑ i ∈ keys.image UInt64.toNat, g i := by
    rw [Finset.sum_image fun a _ c _ eq => UInt64.toNat_inj.mp eq]
    exact Finset.sum_le_sum each
  have inRange : ∑ i ∈ keys.image UInt64.toNat, g i ≤
      ∑ i ∈ Finset.range fin.validators.data.size, g i := by
    rw [← Finset.sum_filter_add_sum_filter_not (keys.image UInt64.toNat)
      (· < fin.validators.data.size)]
    have outside : ∑ i ∈ (keys.image UInt64.toNat).filter
        (fun i => ¬ i < fin.validators.data.size), g i = 0 :=
      Finset.sum_eq_zero fun i member => by
        simp [g, (Finset.mem_filter.mp member).2]
    rw [outside, Nat.add_zero]
    exact Finset.sum_le_sum_of_subset fun i member =>
      Finset.mem_range.mpr (Finset.mem_filter.mp member).2
  have whole : ∑ i ∈ Finset.range fin.validators.data.size, g i = pinFinIdleFalls state fin := by
    unfold pinFinIdleFalls
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i inside => ?_
    simp [g, Finset.mem_range.mp inside]
  omega

/-- A run's crossing sum of a sum over keys is the sum of the keys' crossing sums. -/
theorem _root_.EthLib.Consensus.Run.crossSum_sum {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (keys : Finset ValidatorIndex)
    (f : ValidatorIndex → ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.crossSum (fun z w => ∑ v ∈ keys, f v z w) = ∑ v ∈ keys, run.crossSum (f v) := by
  induction run with
  | nil => simp [Run.crossSum]
  | snoc pre _ ih =>
    simp only [Run.crossSum, ih, Finset.sum_add_distrib]
    split <;> simp

/-- **A run's crossing sum fits another's, plus one extra at the end of one epoch.**

The end of epoch `e0` may exceed the other amount by `extra`.

A run crosses that end at most once. -/
theorem _root_.EthLib.Consensus.Run.crossSum_le_extra {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (F G : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (e0 : Epoch) (extra : ℕ)
    (bound : ∀ {m l : ForkedBeaconState preset}, Run config checks x m → Step config checks m l →
      getCurrentEpoch m.state < getCurrentEpoch l.state →
        F m l ≤ G m l + if getCurrentEpoch m.state = e0 then extra else 0) :
    run.crossSum F ≤ run.crossSum G + if e0 < getCurrentEpoch y.state then extra else 0 := by
  induction run with
  | nil => simp [Run.crossSum]
  | @snoc middle last pre step ih =>
    have before := ih
    have forward := currentEpoch_le_of_chainSteps (.single step.chainStep)
    simp only [Run.crossSum]
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · have here := bound pre step crossing
      simp only [crossing, ↓reduceIte]
      by_cases at0 : getCurrentEpoch middle.state = e0
      · have past : e0 < getCurrentEpoch last.state := at0 ▸ crossing
        have notYet : ¬ e0 < getCurrentEpoch middle.state := by
          rw [at0]; exact UInt64.lt_irrefl _
        simp only [notYet, ↓reduceIte, Nat.add_zero] at before
        simp only [at0, ↓reduceIte] at here
        simp only [past, ↓reduceIte]
        omega
      · simp only [at0, ↓reduceIte, Nat.add_zero] at here
        have mono : (if e0 < getCurrentEpoch middle.state then extra else 0) ≤
            (if e0 < getCurrentEpoch last.state then extra else 0) := by
          split
          · rename_i past
            simp [UInt64.lt_of_lt_of_le past forward]
          · exact Nat.zero_le _
        omega
    · simp only [crossing, ↓reduceIte, Nat.add_zero]
      have mono : (if e0 < getCurrentEpoch middle.state then extra else 0) ≤
          (if e0 < getCurrentEpoch last.state then extra else 0) := by
        split
        · rename_i past
          simp [UInt64.lt_of_lt_of_le past forward]
        · exact Nat.zero_le _
      omega

/-- **From PQ, the gated dues along a run after `fin` fit `fin`'s idle falls and the keys' sums.**

The end of `fin`'s own epoch fits `pinFinIdleFalls` (`sum_gatedIdleFall_le_pinFinIdleFalls`).

Each later end fits the keys' falls that `fin` gates (`gatedIdleFall_le_finIdleFall`).

Those are crossing sums of the run from `fin`. -/
theorem gated_endAmount_le_crossSum {fin state : BeaconState preset .pq}
    {x y : ForkedBeaconState preset} (fromFin : Run config checks ⟨.pq, fin⟩ x)
    (run : Run config checks x y) (keys : Finset ValidatorIndex) :
    run.endAmount (fun z w => ∑ v ∈ keys, ((gatedIdleFall v z w : ℕ) : ℤ)) ≤
      (pinFinIdleFalls state fin : ℤ) +
        ∑ v ∈ keys, ((fromFin.append run).crossSum (finIdleFall fin v) : ℤ) := by
  have cast :
      (fun (z w : ForkedBeaconState preset) => ∑ v ∈ keys, ((gatedIdleFall v z w : ℕ) : ℤ)) =
      fun z w => ((∑ v ∈ keys, gatedIdleFall v z w : ℕ) : ℤ) := by
    funext z w
    push_cast
    rfl
  rw [cast, Run.endAmount_eq_crossSum]
  have split := run.crossSum_le_extra (fun z w => ∑ v ∈ keys, gatedIdleFall v z w)
    (fun z w => ∑ v ∈ keys, finIdleFall fin v z w) (getCurrentEpoch fin)
    (pinFinIdleFalls state fin) fun {m l} pre _ _ => by
      have reach := fromFin.append pre
      have after : getCurrentEpoch fin ≤ getCurrentEpoch m.state :=
        currentEpoch_le_of_chainSteps reach.chainSteps
      by_cases at0 : getCurrentEpoch m.state = getCurrentEpoch fin
      · simp only [at0, ↓reduceIte]
        exact Nat.le_add_left_of_le (sum_gatedIdleFall_le_pinFinIdleFalls reach at0 keys)
      · have later : getCurrentEpoch fin < getCurrentEpoch m.state :=
          UInt64.lt_of_le_of_ne after (Ne.symm at0)
        simp only [at0, ↓reduceIte, Nat.add_zero]
        exact Finset.sum_le_sum fun v _ => gatedIdleFall_le_finIdleFall later
  have whole : run.crossSum (fun z w => ∑ v ∈ keys, finIdleFall fin v z w) ≤
      ∑ v ∈ keys, (fromFin.append run).crossSum (finIdleFall fin v) := by
    rw [Run.crossSum_sum]
    exact Finset.sum_le_sum fun v _ => by
      rw [Run.crossSum_append]
      exact Nat.le_add_left _ _
  have capped : (if getCurrentEpoch fin < getCurrentEpoch y.state then pinFinIdleFalls state fin
      else 0) ≤ pinFinIdleFalls state fin := by
    split <;> simp
  push_cast [← Nat.cast_sum]
  exact_mod_cast (by omega : run.crossSum (fun z w => ∑ v ∈ keys, gatedIdleFall v z w) ≤
    pinFinIdleFalls state fin + ∑ v ∈ keys, (fromFin.append run).crossSum (finIdleFall fin v))

open PinDeepJoint in
/-- **A key that branch A selects at an epoch is active at the call later, and unslashed there.**

Its positive fall weight gives a later activity (`activeLater_of_fallWeightA_pos`).

It also gives a held key (`held_of_fallWeightA_pos`), which `cleanA` leaves unslashed. -/
theorem selFacts_of_fallWeightA (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (toPulled : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (wf : AttestingSetsWellFormed pulled) {voters : Finset ValidatorIndex}
    (cleanA : ∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false)
    (U : Finset ValidatorIndex) :
    ∀ v ∈ U, ∀ E, decide (0 < fallWeightA config pq pulled voters updates v E) = true →
      (∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt pulled t v.toNat = true) ∧
        (slashedFlagAt pulled v.toNat).getD false = false := by
  intro v _ E chosen
  have pos := of_decide_eq_true chosen
  exact ⟨activeLater_of_fallWeightA_pos window twoSlots genesis pre branch wf pos,
    cleanA v (held_of_fallWeightA_pos window twoSlots pre branch toPulled pos)⟩

open PinDeepJoint in
/-- **A key that branch B selects at an epoch is active at the count later, and unslashed there.**

Its positive fall weight gives a later activity (`activeLater_of_fallWeightB_pos`).

It also gives a held key (`held_of_fallWeightB_pos`), which `cleanB` leaves unslashed. -/
theorem selFacts_of_fallWeightB (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (toCounted : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (wf : AttestingSetsWellFormed counted) {voters : Finset ValidatorIndex}
    (cleanB : ∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false)
    (U : Finset ValidatorIndex) :
    ∀ v ∈ U, ∀ E, decide (0 < fallWeightB config pq counted voters updates v E) = true →
      (∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt counted t v.toNat = true) ∧
        (slashedFlagAt counted v.toNat).getD false = false := by
  intro v _ E chosen
  have pos := of_decide_eq_true chosen
  exact ⟨activeLater_of_fallWeightB_pos window twoSlots genesis pre branch wf pos,
    cleanB v (held_of_fallWeightB_pos window twoSlots pre branch toCounted pos)⟩

/-- **From PQ, the gated dues along a branch run fit the allowance's due and idle terms.**

The end of `fin`'s own epoch fits `pinFinIdleFalls` (`gated_endAmount_le_crossSum`).

Each key's later ends fit its due amount and a band per end (`finIdleFall_crossSum_le_due`).

A branch run ends within one epoch after the call.

So it has at most `pinDepth - 1` ends after `fin`.

The keys' dues sum to `pinDueAmounts` and a band per due key (`sum_le_pinDueAmounts`). -/
theorem gated_endAmount_le_due {g : ForkedBeaconState preset}
    {pulled fin split last state : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩)
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (inside : PartialWithdrawalsInside fin)
    (grows : fin.validators.data.size ≤ pulled.validators.data.size)
    (keys : Finset ValidatorIndex) :
    run.endAmount (fun z w => ∑ v ∈ keys, ((gatedIdleFall v z w : ℕ) : ℤ)) ≤
      ((pinFinIdleFalls state fin + pinDueAmounts pulled fin +
        (pinDepth pulled fin - 1) *
          (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
            pinDueCount pulled fin : ℕ) : ℤ) := by
  have bridge := gated_endAmount_le_crossSum (state := state) fromFin run keys
  set b := (pinDepth pulled fin - 1) *
    (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) with hb
  -- A branch run's ends after `fin` number at most `pinDepth - 1`.
  have ends :
      (getCurrentEpoch last).toNat - (getCurrentEpoch fin).toNat ≤ pinDepth pulled fin - 1 := by
    unfold pinDepth
    omega
  have each : ∀ v ∈ keys, (fromFin.append run).crossSum (finIdleFall fin v) ≤
      if pinPartialDueAmount pulled fin v.toNat = 0 then 0 else
        pinPartialDueAmount pulled fin v.toNat + b := by
    intro v _
    have one := finIdleFall_crossSum_le_due genesis history (fromFin.append run) bands caps
      activation withdrawDelay delays lookahead short endpoint v
    have widen : (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        ((getCurrentEpoch last).toNat - (getCurrentEpoch fin).toNat) ≤ b := by
      rw [hb, Nat.mul_comm (pinDepth pulled fin - 1)]
      exact Nat.mul_le_mul_left _ ends
    split at one
    · rename_i none
      simp only [none, ↓reduceIte]
      exact one
    · rename_i some
      simp only [some, ↓reduceIte]
      omega
  have sum := sum_le_pinDueAmounts inside grows keys b _ each
  have sumZ : (∑ v ∈ keys, (fromFin.append run).crossSum (finIdleFall fin v) : ℤ) ≤
      ((pinDueAmounts pulled fin + b * pinDueCount pulled fin : ℕ) : ℤ) := by
    exact_mod_cast sum
  push_cast at bridge sumZ ⊢
  linarith

/-- A step that stays in its epoch keeps the deposit carry: blocks keep it, and so do slots. -/
theorem _root_.EthLib.Consensus.Step.fundingCarry_of_same_epoch {m l : ForkedBeaconState preset}
    (step : Step config checks m l) (same : getCurrentEpoch l.state = getCurrentEpoch m.state) :
    fundingCarry l = fundingCarry m := by
  refine Run.induction_of_same_epoch (fun z _ => fundingCarry z = fundingCarry m) rfl ?_ ?_
    ((Run.nil (config := config) (checks := checks) (first := m)).snoc step) same
  · intro _ _ _ _ _ _ ok _ prior
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have kept := depositCarry_processBlock run.processedOk
    simp only [fundingCarry, ApplySignedBlockRun.result, kept] at prior ⊢
    exact prior
  · intro middle _ cached _ _ _ lastEq cachedOk _ prior
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior

/-- **From the carry's per-end bound, a run's end amounts telescope through the carry.**

Each end adds at most its other amount and the churn `C`, less the carry it leaves.

The steps inside an epoch keep the carry, so the run pays its first carry and `C` per end. -/
theorem _root_.EthLib.Consensus.Run.crossSum_add_carry_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (F G : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (C : ℕ)
    (bound : ∀ {m l : ForkedBeaconState preset}, Run config checks x m → Step config checks m l →
      getCurrentEpoch m.state < getCurrentEpoch l.state →
        F m l + fundingCarry l ≤ G m l + fundingCarry m + C) :
    run.crossSum F + fundingCarry y ≤
      run.crossSum G + fundingCarry x + C * run.crossSum (fun _ _ => 1) := by
  induction run with
  | nil => simp [Run.crossSum]
  | @snoc middle last pre step ih =>
    have before := ih
    simp only [Run.crossSum]
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · have here := bound pre step crossing
      simp only [crossing, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      omega
    · have forward := currentEpoch_le_of_chainSteps (.single step.chainStep)
      have same : getCurrentEpoch last.state = getCurrentEpoch middle.state :=
        UInt64.le_antisymm (UInt64.not_lt.mp crossing) forward
      have kept := step.fundingCarry_of_same_epoch same
      simp only [crossing, ↓reduceIte, Nat.add_zero]
      omega

open PinDeepJoint in
/-- **From PQ, an end's gated outside rise and the carry it leaves fit its slack, carry and churn.**

It is `gatedOutsideRise_le_carry` at an end that a run from genesis reaches.

The queue's sources have assigned exits there, and the end moves the epoch on by one. -/
theorem gatedOutsideRise_end_le_carry {g w : ForkedBeaconState preset}
    {z : BeaconState preset .pq} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1)
    (U : Finset ValidatorIndex) (ρ : ValidatorIndex → ℤ)
    (activeOrIdle : ∀ v ∈ U, 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (held : ∀ v ∈ U, ∀ old, z.validators.data[v.toNat]? = some old →
      old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1) :
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq := by
  dsimp only
  have next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1 := by
    have step := (Step.slot ok).chainStep.epoch_le_succ
    have cross := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at step
    omega
  have sources : ∀ (electra : .pectra ≤ Fork.pq),
      ∀ c ∈ (z.pendingConsolidations electra).data.toList,
        ∃ u, z.validators.data[c.sourceIndex.toNat]? = some u ∧ u.exitEpoch ≠ FAR_FUTURE_EPOCH :=
    fun electra c member => by
      obtain ⟨u, read, -, -, set⟩ :=
        (history.pendingConsolidation_invariant genesis electra delay fun _ => delays).2 c member
      exact ⟨u, read, set⟩
  have bound := gatedOutsideRise_le_carry genesis history ok delay next lookahead sources room U ρ
    activeOrIdle held
  simp only [fundingCarry, show Fork.pectra ≤ Fork.pq from by decide, ↓reduceDIte] at bound ⊢
  omega

/-- **From PQ, a block raises no balance of a slashed validator.**

A block raises a balance only at its proposer (`processBlock_balance_rise_le`).

The header rejects a slashed proposer, and the parent payload keeps a slashed validator slashed. -/
theorem processBlock_slashed_balance {fork : Fork} (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (sets : AttestingSetsWellFormed s) (matched : BalancesMatch s)
    (ok : processBlock config checks engine s block = .ok t) {i : ℕ} {old : Validator}
    (found : s.validators.data[i]? = some old) (flag : old.slashed = true) :
    actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
  obtain ⟨credit, -, rise⟩ := processBlock_balance_rise_le pq apart sets matched ok
  have bound := rise i
  obtain ⟨parented, headed, -, -, -, parentOk, headedOk, -⟩ :=
    processBlock_steps (Nat.le_trans (by decide) pq) ok
  have frame := frame_processParentExecutionPayload parentOk
  have other : i ≠ block.proposerIndex.toNat := by
    intro same
    simp only [processBlockHeader, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at headedOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, validator, validatorOk, _, clean, -⟩ :=
      headedOk
    have read := getValidator_eq_ok_iff.mp validatorOk
    rw [← same] at read
    have marked := frame.slashed i old validator found read flag
    rw [clean] at marked
    exact Bool.false_ne_true marked
  simpa [other] using bound

/-- **From PQ, a run inside one epoch raises no balance of a key inactive in that epoch.**

A block raises a balance only at its active proposer (`processBlock_inactive_balance`).

The key's activity in the epoch is kept along the run.

A slot inside the epoch keeps balances. -/
theorem _root_.EthLib.Consensus.Run.balance_le_of_inactive_same_epoch
    {g x y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {i : ℕ}
    (inactive : isActiveAt x.state (getCurrentEpoch x.state) i = false) :
    actualBalanceAt y i ≤ actualBalanceAt x i := by
  refine Run.induction_of_same_epoch
    (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      actualBalanceAt z i ≤ actualBalanceAt x i) (fun _ => Nat.le_refl _) ?_ ?_ tail same same
  · intro f s t engine signed _ ok pre prior epochT
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, ApplySignedBlockRun.result, processBlock_slot run.processedOk]
    have pqS : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have reach := history.append pre
    have kept := activeKept_of_chainSteps_of_pq pre.chainSteps (Nat.le_trans (by decide) pq)
    have inactiveS : isActiveAt s (getCurrentEpoch s) i = false := by
      rw [epochS, kept _ (getCurrentEpoch_le_activityFixedEpoch _) i]
      exact inactive
    have rise := processBlock_inactive_balance pqS apart
      (Run.attestingSetsWellFormed lookahead pre wf)
      (reach.invariant genesis.invariant).balancesMatch
      (Run.lookaheadActive lookahead genesis reach) run.processedOk inactiveS
    exact Nat.le_trans rise (prior epochS)
  · intro middle _ cached _ _ _ lastEq cachedOk epochLast prior epochT
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (epochLast ▸ epochT)

/-- **From PQ, a run inside one epoch raises no balance of a missed key.**

A missed key is slashed, or inactive in the epoch.

A slashed key stays slashed, and no block credits it (`processBlock_slashed_balance`).

An inactive key stays inactive in the epoch, and no block credits it either. -/
theorem _root_.EthLib.Consensus.Run.balance_le_of_missed_same_epoch
    {g x y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {i : ℕ}
    (missed : isActiveAt x.state (getCurrentEpoch x.state) i = false ∨
      ∃ old, x.state.validators.data[i]? = some old ∧ old.slashed = true) :
    actualBalanceAt y i ≤ actualBalanceAt x i := by
  rcases missed with inactive | ⟨old, found, flag⟩
  · exact Run.balance_le_of_inactive_same_epoch genesis history pq lookahead apart wf tail same
      inactive
  refine Run.induction_of_same_epoch
    (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      actualBalanceAt z i ≤ actualBalanceAt x i) (fun _ => Nat.le_refl _) ?_ ?_ tail same same
  · intro f s t engine signed _ ok pre prior epochT
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, ApplySignedBlockRun.result, processBlock_slot run.processedOk]
    have pqS : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have reach := history.append pre
    obtain ⟨u, read, marked⟩ := pre.slashedPersistence i old found flag
    have rise := processBlock_slashed_balance pqS apart
      (Run.attestingSetsWellFormed lookahead pre wf)
      (reach.invariant genesis.invariant).balancesMatch run.processedOk read marked
    exact Nat.le_trans rise (prior epochS)
  · intro middle _ cached _ _ _ lastEq cachedOk epochLast prior epochT
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (epochLast ▸ epochT)

/-- **From PQ, a missed key's slack at a state inside an epoch is below the upward band.**

The epoch starts at `b`, whose balances keep their bands (`Hysteresis`).

Below its cap at `b`, the key's balance there is at most its effective balance and the band.

Along the epoch its balance does not rise (`Run.balance_le_of_missed_same_epoch`).

Its effective balance stays (`PinBranchDrift.effectiveAt_of_same_epoch`). -/
theorem slack_le_upwardBand_of_missed {g b z : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g b) (pq : .pq ≤ b.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed b.state) (held : Hysteresis b.state)
    (tail : Run config checks b z) (same : getCurrentEpoch z.state = getCurrentEpoch b.state)
    {i : ℕ} (missed : isActiveAt b.state (getCurrentEpoch b.state) i = false ∨
      ∃ old, b.state.validators.data[i]? = some old ∧ old.slashed = true)
    (below : effectiveAt b i < capAt b i) :
    actualBalanceAt z i - effectiveAt z i ≤ preset.upwardBand := by
  have balance := Run.balance_le_of_missed_same_epoch genesis history pq lookahead apart wf tail
    same missed
  have effective := PinBranchDrift.effectiveAt_of_same_epoch tail pq same i
  have band := StakeFall.actualBalanceAt_le_of_hysteresis held
    (history.invariant genesis.invariant).balancesMatch below
  omega

/-- The proposer and its balance gain at a block step whose input is in epoch `e`. -/
noncomputable def _root_.EthLib.Consensus.Step.epochBlock (e : Epoch) :
    {m l : ForkedBeaconState preset} → Step config checks m l → List (ℕ × ℕ)
  | ⟨f, s⟩, ⟨_, t⟩, .block _ signed _ _ =>
    if getCurrentEpoch s = e then
      [(signed.message.proposerIndex.toNat,
        actualBalanceAt ⟨f, t⟩ signed.message.proposerIndex.toNat -
          actualBalanceAt ⟨f, s⟩ signed.message.proposerIndex.toNat)]
    else []
  | _, _, .slot _ => []

/-- The proposer and its balance gain at each block of a run whose input is in epoch `e`. -/
noncomputable def _root_.EthLib.Consensus.Run.epochBlocks {x : ForkedBeaconState preset}
    (e : Epoch) : {y : ForkedBeaconState preset} → Run config checks x y → List (ℕ × ℕ)
  | _, .nil => []
  | _, .snoc pre step => pre.epochBlocks e ++ step.epochBlock e

/-- A run's proposers and gains in an epoch add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.epochBlocks_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (post : Run config checks m y) (e : Epoch) :
    (pre.append post).epochBlocks e = pre.epochBlocks e ++ post.epochBlocks e := by
  induction post with
  | nil => simp [Run.append, Run.epochBlocks]
  | snoc _ step ih =>
    change (_ : Run config checks _ _).epochBlocks e ++ step.epochBlock e = _
    rw [ih, Run.epochBlocks, List.append_assoc]

/-- A run that ends before an epoch has no blocks in it. -/
theorem _root_.EthLib.Consensus.Run.epochBlocks_eq_nil_of_lt {x y : ForkedBeaconState preset}
    (run : Run config checks x y) {e : Epoch} (before : getCurrentEpoch y.state < e) :
    run.epochBlocks e = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have forward := currentEpoch_le_of_chainSteps (.single step.chainStep)
    have early := UInt64.lt_of_le_of_lt forward before
    simp only [Run.epochBlocks, ih early, List.nil_append]
    cases step with
    | block =>
      have other : ¬ getCurrentEpoch _ = e := fun same => by
        rw [same] at early
        exact UInt64.lt_irrefl e early
      simp [Step.epochBlock, other]
    | slot => rfl

/-- **A run's blocks in its last epoch are those after the slot that enters that epoch.**

The run starts in an earlier epoch, so it crosses into its last epoch at one slot (`cross_split`).

The part before that slot ends in an earlier epoch and has no blocks in the last one. -/
theorem _root_.EthLib.Consensus.Run.epochBlocks_eq_of_cross {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (earlier : getCurrentEpoch x.state < getCurrentEpoch y.state) :
    ∃ (z n : ForkedBeaconState preset) (pre : Run config checks x z)
      (ok : advanceSlotAcross config checks z = .ok n) (rest : Run config checks n y),
      run = (pre.snoc (Step.slot ok)).append rest ∧
      getCurrentEpoch z.state < getCurrentEpoch n.state ∧
      getCurrentEpoch n.state = getCurrentEpoch y.state ∧
      run.epochBlocks (getCurrentEpoch y.state) = rest.epochBlocks (getCurrentEpoch y.state) := by
  have gap := UInt64.lt_iff_toNat_lt.mp earlier
  obtain ⟨z, n, pre, ok, rest, split, below, entered⟩ :=
    run.cross_split ((getCurrentEpoch y.state).toNat - 1) (by omega) (by omega)
  have sameN : getCurrentEpoch n.state = getCurrentEpoch y.state :=
    UInt64.toNat_inj.mp (by omega)
  have beforeZ : getCurrentEpoch z.state < getCurrentEpoch y.state :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨z, n, pre, ok, rest, split, UInt64.lt_iff_toNat_lt.mpr (by omega), sameN, ?_⟩
  rw [split, Run.epochBlocks_append]
  simp [Run.epochBlocks, Step.epochBlock, pre.epochBlocks_eq_nil_of_lt beforeZ]

/-- **The charge of a run for keys slashed after proposing in an end's epoch.**

At each end, with input `z` at epoch `e`, it takes the run's proposers in `e` slashed at `z`.

The header rejects a slashed proposer, so each of them was slashed within `e` after proposing.

Each one adds `upwardBand` and its gains from the run's blocks in `e`.

It is `0` when no key is newly slashed in any end's epoch, as on the capped row.

It stays observed: a priced bound would also need a bound on the whistleblower share. -/
noncomputable def _root_.EthLib.Consensus.Run.slashedProposerCharge {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc (middle := m) (last := l) pre _ =>
    pre.slashedProposerCharge +
      if getCurrentEpoch m.state < getCurrentEpoch l.state then
        let blocks := pre.epochBlocks (getCurrentEpoch m.state)
        ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt m.state i).getD false = true,
          (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum)
      else 0


/-- **Per-end bounds with a slashed-proposer summand sum to the run's charge.**

At each end, `F` and its carry fit `G`, the end's summand of the charge, the carry and `C`.

The steps inside an epoch keep the carry, as in `Run.crossSum_add_carry_le`. -/
theorem _root_.EthLib.Consensus.Run.crossSum_add_carry_le_charged
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (F G : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) (C : ℕ)
    (bound : ∀ {m l : ForkedBeaconState preset} (pre : Run config checks x m),
      Step config checks m l → Run config checks l y →
        getCurrentEpoch m.state < getCurrentEpoch l.state →
        let blocks := pre.epochBlocks (getCurrentEpoch m.state)
        F m l + fundingCarry l ≤ G m l +
          ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt m.state i).getD false = true,
            (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum) +
          fundingCarry m + C) :
    run.crossSum F + fundingCarry y ≤
      run.crossSum G + run.slashedProposerCharge + fundingCarry x +
        C * run.crossSum (fun _ _ => 1) := by
  induction run with
  | nil => simp [Run.crossSum, Run.slashedProposerCharge]
  | @snoc middle last pre step ih =>
    have before := ih fun pre' step' post crossing' => bound pre' step' (post.snoc step) crossing'
    simp only [Run.crossSum, Run.slashedProposerCharge]
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · have here := bound pre step .nil crossing
      dsimp only at here
      simp only [crossing, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      omega
    · have forward := currentEpoch_le_of_chainSteps (.single step.chainStep)
      have same : getCurrentEpoch last.state = getCurrentEpoch middle.state :=
        UInt64.le_antisymm (UInt64.not_lt.mp crossing) forward
      have kept := step.fundingCarry_of_same_epoch same
      simp only [crossing, ↓reduceIte, Nat.add_zero]
      omega


/-- **Slack that funded keys and a charge cover sums to a band per funded key, plus the charge.**

Each key of `M` is charged in `P` at the band and `g`, or has slack within the band `b`.

A key of the second kind is in `K` or in `T`, so those keys number at most `K.card + T.card`. -/
theorem sum_slack_le_of_cover {α : Type} [DecidableEq α] (M K T P : Finset α) (f g : α → ℕ)
    (b : ℕ) (each : ∀ v ∈ M, v ∈ P ∨ (f v ≤ b ∧ (v ∈ K ∨ v ∈ T)))
    (charged : ∀ v ∈ P, f v ≤ b + g v) :
    ∑ v ∈ M, f v ≤ b * (K.card + T.card) + ∑ v ∈ P, (b + g v) := by
  rw [← Finset.sum_filter_add_sum_filter_not M (· ∈ P)]
  have inP : ∑ v ∈ M.filter (· ∈ P), f v ≤ ∑ v ∈ P, (b + g v) :=
    (Finset.sum_le_sum fun v member => charged v (Finset.mem_filter.mp member).2).trans
      (Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2)
  have outP : ∑ v ∈ M.filter (· ∉ P), f v ≤ b * (K.card + T.card) := by
    have cover : M.filter (· ∉ P) ⊆ K ∪ T := fun v member => by
      obtain ⟨inM, notP⟩ := Finset.mem_filter.mp member
      rcases each v inM with charge | ⟨-, funded⟩
      · exact absurd charge notP
      · exact Finset.mem_union.mpr funded
    have within : ∑ v ∈ M.filter (· ∉ P), f v ≤ ∑ v ∈ M.filter (· ∉ P), b :=
      Finset.sum_le_sum fun v member => by
        obtain ⟨inM, notP⟩ := Finset.mem_filter.mp member
        rcases each v inM with charge | ⟨slack, -⟩
        · exact absurd charge notP
        · exact slack
    rw [Finset.sum_const, smul_eq_mul] at within
    have card := (Finset.card_le_card cover).trans (Finset.card_union_le K T)
    calc ∑ v ∈ M.filter (· ∉ P), f v ≤ (M.filter (· ∉ P)).card * b := within
      _ ≤ (K.card + T.card) * b := Nat.mul_le_mul_right _ card
      _ = b * (K.card + T.card) := Nat.mul_comm _ _
  omega


/-- **From PQ, a run inside one epoch raises no balance of a key that proposes none of its blocks.**

A block raises a balance only at its proposer (`processBlock_balance_rise_le`).

The run's proposers in the epoch are those of `Run.epochBlocks`, and a slot keeps balances. -/
theorem _root_.EthLib.Consensus.Run.balance_le_of_not_proposer_same_epoch
    {g x y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {i : ℕ}
    (quiet : ∀ q ∈ tail.epochBlocks (getCurrentEpoch x.state), q.1 ≠ i) :
    actualBalanceAt y i ≤ actualBalanceAt x i := by
  refine Run.induction_of_same_epoch
    (fun z pre => getCurrentEpoch z.state = getCurrentEpoch x.state →
      (∀ q ∈ pre.epochBlocks (getCurrentEpoch x.state), q.1 ≠ i) →
      actualBalanceAt z i ≤ actualBalanceAt x i) (fun _ _ => Nat.le_refl _) ?_ ?_ tail same same
    quiet
  · intro f s t engine signed due ok pre prior epochT quietT
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [← epochT]
      simp only [getCurrentEpoch, ApplySignedBlockRun.result, processBlock_slot run.processedOk]
    have quietPre : ∀ q ∈ pre.epochBlocks (getCurrentEpoch x.state), q.1 ≠ i :=
      fun q member => quietT q (by simp [Run.epochBlocks, Step.epochBlock, member])
    have notProposer : signed.message.proposerIndex.toNat ≠ i := by
      exact quietT (signed.message.proposerIndex.toNat,
        actualBalanceAt ⟨f, t⟩ signed.message.proposerIndex.toNat -
          actualBalanceAt ⟨f, s⟩ signed.message.proposerIndex.toNat)
        (by simp [Run.epochBlocks, Step.epochBlock, epochS])
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have pqS : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have reach := history.append pre
    obtain ⟨credit, -, rise⟩ := processBlock_balance_rise_le pqS apart
      (Run.attestingSetsWellFormed lookahead pre wf)
      (reach.invariant genesis.invariant).balancesMatch run.processedOk
    have bound := rise i
    simp only [Ne.symm notProposer, ↓reduceIte, Nat.add_zero] at bound
    exact Nat.le_trans bound (prior epochS quietPre)
  · intro middle _ cached _ _ _ lastEq cachedOk epochLast prior epochT quietT
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (epochLast ▸ epochT)
      (fun q member => quietT q (by simp [Run.epochBlocks, Step.epochBlock, member]))


/-- **From PQ, a key inactive in the epoch proposes none of the run's blocks in it.**

Each block's proposer is the one its input state reads, which is active there (`proposer_active`).

The key's activity in the epoch is kept along the run. -/
theorem _root_.EthLib.Consensus.Run.not_proposer_of_inactive_same_epoch
    {g x y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (tail : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    {i : ℕ} (inactive : isActiveAt x.state (getCurrentEpoch x.state) i = false) :
    ∀ q ∈ tail.epochBlocks (getCurrentEpoch x.state), q.1 ≠ i := by
  refine Run.induction_of_same_epoch
    (fun z pre => getCurrentEpoch z.state = getCurrentEpoch x.state →
      ∀ q ∈ pre.epochBlocks (getCurrentEpoch x.state), q.1 ≠ i)
    (fun _ q member => by simp [Run.epochBlocks] at member) ?_ ?_ tail same same
  · intro f s t engine signed due ok pre prior epochT q member
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, ApplySignedBlockRun.result, processBlock_slot run.processedOk]
    simp only [Run.epochBlocks, Step.epochBlock, epochS, ↓reduceIte, List.mem_append,
      List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact prior epochS q earlier
    · have pqS : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have reach := history.append pre
      have active := (Run.lookaheadActive lookahead genesis reach).proposer_active
        (processBlock_proposer (Nat.le_trans (by decide) pqS) run.processedOk)
      have kept := activeKept_of_chainSteps_of_pq pre.chainSteps
        (Nat.le_trans (by decide) pq)
      have inactiveS : isActiveAt s (getCurrentEpoch s) i = false := by
        rw [epochS, kept _ (getCurrentEpoch_le_activityFixedEpoch _) i]
        exact inactive
      intro named
      dsimp only at named active
      rw [named, inactiveS] at active
      exact Bool.false_ne_true active
  · intro middle _ cached _ _ _ lastEq cachedOk epochLast prior epochT q member
    subst lastEq
    exact prior (epochLast ▸ epochT) q (by simpa [Run.epochBlocks, Step.epochBlock] using member)


/-- **From PQ, inside one epoch a key's balance rises by at most its own blocks' gains.**

A block raises a balance only at its proposer (`processBlock_balance_rise_le`).

`Run.epochBlocks` records each block's proposer and its gain, and a slot keeps balances. -/
theorem _root_.EthLib.Consensus.Run.balance_le_add_epochGains
    {g x y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (i : ℕ) :
    actualBalanceAt y i ≤ actualBalanceAt x i +
      (((tail.epochBlocks (getCurrentEpoch x.state)).filter (·.1 = i)).map (·.2)).sum := by
  refine Run.induction_of_same_epoch
    (fun z pre => getCurrentEpoch z.state = getCurrentEpoch x.state →
      actualBalanceAt z i ≤ actualBalanceAt x i +
        (((pre.epochBlocks (getCurrentEpoch x.state)).filter (·.1 = i)).map (·.2)).sum)
    (fun _ => Nat.le_add_right _ _) ?_ ?_ tail same same
  · intro f s t engine signed due ok pre prior epochT
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [← epochT]
      simp only [getCurrentEpoch, ApplySignedBlockRun.result, processBlock_slot run.processedOk]
    have before := prior epochS
    simp only [Run.epochBlocks, Step.epochBlock, epochS, ↓reduceIte, List.filter_append,
      List.map_append, List.sum_append]
    by_cases mine : signed.message.proposerIndex.toNat = i
    · subst mine
      simp only [decide_true, List.filter_cons_of_pos, List.filter_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have pqS : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have reach := history.append pre
      obtain ⟨credit, -, rise⟩ := processBlock_balance_rise_le pqS apart
        (Run.attestingSetsWellFormed lookahead pre wf)
        (reach.invariant genesis.invariant).balancesMatch run.processedOk
      have bound := rise i
      simp only [Ne.symm mine, ↓reduceIte, Nat.add_zero] at bound
      simp only [mine, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      exact Nat.le_trans bound before
  · intro middle _ cached _ _ _ lastEq cachedOk epochLast prior epochT
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    simp only [Run.epochBlocks, Step.epochBlock, List.append_nil]
    exact prior (epochLast ▸ epochT)

/-- **From PQ, a key proposing none of an epoch's blocks keeps its slack under the upward band.**

The epoch starts at `b`, whose balances keep their bands (`Hysteresis`).

Below its cap at `b`, the key's balance there is at most its effective balance and the band.

Along the epoch its balance does not rise (`Run.balance_le_of_not_proposer_same_epoch`).

Its effective balance stays (`PinBranchDrift.effectiveAt_of_same_epoch`). -/
theorem slack_le_upwardBand_of_not_proposer {g b z : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g b) (pq : .pq ≤ b.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed b.state) (held : Hysteresis b.state)
    (tail : Run config checks b z) (same : getCurrentEpoch z.state = getCurrentEpoch b.state)
    {i : ℕ} (quiet : ∀ q ∈ tail.epochBlocks (getCurrentEpoch b.state), q.1 ≠ i)
    (below : effectiveAt b i < capAt b i) :
    actualBalanceAt z i - effectiveAt z i ≤ preset.upwardBand := by
  have balance := Run.balance_le_of_not_proposer_same_epoch genesis history pq lookahead apart wf
    tail same quiet
  have effective := PinBranchDrift.effectiveAt_of_same_epoch tail pq same i
  have band := StakeFall.actualBalanceAt_le_of_hysteresis held
    (history.invariant genesis.invariant).balancesMatch below
  omega


/-- **`PinBranchDrift.boundary_of_run`, with the slot step that crosses into the epoch.**

The first state `b` of the last epoch is the output of a slot step from a state the run passes.

So `b` comes before every block of its epoch. -/
theorem boundary_crossing_of_run {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset) :
    ∀ {x : ForkedBeaconState preset}, Run config checks g x → .pq ≤ x.fork →
      config.PQ_FORK_EPOCH < getCurrentEpoch x.state →
      ∃ b : BeaconState preset x.fork, b.slot % preset.SLOTS_PER_EPOCH = 0 ∧
        getCurrentEpoch b = getCurrentEpoch x.state ∧ Hysteresis b ∧
        (∃ (z : ForkedBeaconState preset), advanceSlotAcross config checks z = .ok ⟨x.fork, b⟩ ∧
          Nonempty (Run config checks g z)) ∧
        Nonempty (Run config checks g ⟨x.fork, b⟩) ∧
          Nonempty (Run config checks ⟨x.fork, b⟩ x) := by
  intro x run
  induction run with
  | nil =>
    intro pq _
    exact absurd (Nat.lt_of_lt_of_le genesis.before (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  | @snoc middle last pre step ih =>
    intro pq settled
    cases step with
    | slot ok =>
      by_cases first : last.state.slot % preset.SLOTS_PER_EPOCH = 0
      · exact ⟨last.state, first, rfl,
          hysteresis_of_run_slot genesis bands caps activation pre ok first,
          ⟨middle, ok, ⟨pre⟩⟩, ⟨pre.snoc (.slot ok)⟩, ⟨.nil⟩⟩
      · have next := (advanceSlotAcross_cases ok).1
        have notFirst : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ middle.state.slot.toNat + 1 := by
          rw [Nat.dvd_iff_mod_eq_zero, ← next]
          intro zero
          exact first (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, zero, UInt64.toNat_zero]))
        have same : getCurrentEpoch last.state = getCurrentEpoch middle.state := by
          apply UInt64.toNat_inj.mp
          rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, next, Nat.succ_div]
          simp [notFirst]
        obtain ⟨_, _, -, kept⟩ := advanceSlotAcross_of_same_epoch ok same
        have keptFork : last.fork = middle.fork := by rw [kept]
        obtain ⟨b, slotB, epoch, banded, crossing, toB, ⟨rest⟩⟩ :=
          ih (keptFork ▸ pq) (same ▸ settled)
        have extended := rest.snoc (.slot ok)
        have epochLast := epoch.trans same.symm
        subst kept
        exact ⟨b, slotB, epochLast, banded, crossing, toB, ⟨extended⟩⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have kept := processBlock_slot blockRun.processedOk
      obtain ⟨b, slotB, epoch, banded, crossing, toB, ⟨rest⟩⟩ :=
        ih pq (by simpa only [getCurrentEpoch, kept] using settled)
      exact ⟨b, slotB, epoch.trans (by simp only [getCurrentEpoch, kept]), banded, crossing, toB,
        ⟨rest.snoc (.block engine signed due ok)⟩⟩

/-- **The first state of an epoch, with its boundary facts.**

`b` is at the epoch's first slot and keeps its bands (`Hysteresis`).

A run from genesis reaches it, and it is the output of the slot step into its epoch.

So it comes before every block of the epoch.

`boundary_crossing_of_run` provides it. -/
def PinEpochStart {fork : Fork} (g : ForkedBeaconState preset) (b : BeaconState preset fork) :
    Prop :=
  b.slot % preset.SLOTS_PER_EPOCH = 0 ∧ Hysteresis b ∧
    (∃ (z : ForkedBeaconState preset), advanceSlotAcross config checks z = .ok ⟨fork, b⟩ ∧
      Nonempty (Run config checks g z)) ∧
    Nonempty (Run config checks g ⟨fork, b⟩)

open PinDeepJoint in
/-- **Part 2b's named hypothesis: the outside rise of the two branch runs fits its terms.**

The deep joint bound charges the outside rise of `deepUp` at `3` on branch A and `6` on branch B.

It is at most the departed rise, `3 + 6` times the carry at `fin`, and the charged consolidations.

It adds one upward band per charged consolidation entry.

It adds `3 + 6` times the slashed-proposer charge, read from `b`, the start of the split's epoch.

So the blocks of that epoch before the split count too.

`b` carries its boundary facts (`PinEpochStart`), which C2's band lemma needs at `b`.

The producer gets them from `boundary_crossing_of_run` on the run from genesis to the split.

B's last end can process a source withdrawable at the call's next epoch (obligation (a)).

So A's three shares read the cutoff at the call, and B's six read it at `counted`.

C2 proves it from per-end premises (`pinDeepOutsideRiseWithin_of_ends`); task 517 takes it. -/
def PinDeepOutsideRiseWithin {fork : Fork} (pq : .pq ≤ fork) (g : ForkedBeaconState preset)
    (b split pulled counted fin : BeaconState preset fork) (voters : Finset ValidatorIndex)
    (updatesA updatesB : List (BeaconState preset fork))
    (toSplit : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : Prop :=
  PinEpochStart (config := config) (checks := checks) g b →
    getCurrentEpoch b = getCurrentEpoch split →
  3 * runA.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters updatesA
      updatesB, (((if 0 < riseWeightA pq pulled voters updatesA v (getCurrentEpoch z.state).toNat
        then outsideRise deepUp v z w else 0) : ℕ) : ℤ)) +
    6 * runB.endAmount (fun z w => ∑ v ∈ deepKeys config pq pulled counted fin voters updatesA
      updatesB, (((if 0 < riseWeightB pq counted voters updatesB v (getCurrentEpoch z.state).toNat
        then outsideRise deepUp v z w else 0) : ℕ) : ℤ)) ≤
    ((pinDepartedRise config preset (pinDepth pulled fin) + (3 + 6) * pinDepositCarry fin +
      3 * (pinConsolidationInflow 1 pulled fin +
        preset.upwardBand * pinInflowEntryCount pulled fin) +
      6 * (pinConsolidationInflowAt (getCurrentEpoch counted) 1 fin +
        preset.upwardBand * pinInflowEntryCountAt (getCurrentEpoch counted) fin) +
      (3 + 6) * ((toSplit.append runA).slashedProposerCharge +
        (toSplit.append runB).slashedProposerCharge) : ℕ) : ℤ)


/-- **From PQ, a risen key's slack at an end is the band and its own gains, or it was funded.**

The epoch starts at `b`, which keeps its bands, and the key is below its cap there.

Its slack at the end's input `z` is at most the band and the gains of its blocks in the epoch.

A key that proposed none of them has slack within the band.

If its effective balance passes the band at the end, its credit `c` or inflow `n` is positive. -/
theorem risen_slack_cases {g b z : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g b) (pq : .pq ≤ b.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed b.state) (held : Hysteresis b.state)
    (tail : Run config checks b z) (same : getCurrentEpoch z.state = getCurrentEpoch b.state)
    {i : ℕ} (below : effectiveAt b i < capAt b i) {c n : ℕ}
    (threshold : effectiveAt z i + preset.upwardBand < actualBalanceAt z i + c + n) :
    actualBalanceAt z i - effectiveAt z i ≤ preset.upwardBand +
        (((tail.epochBlocks (getCurrentEpoch b.state)).filter (·.1 = i)).map (·.2)).sum ∧
      ((∀ q ∈ tail.epochBlocks (getCurrentEpoch b.state), q.1 ≠ i) →
        actualBalanceAt z i - effectiveAt z i ≤ preset.upwardBand ∧ 0 < c + n) := by
  have effective := PinBranchDrift.effectiveAt_of_same_epoch tail pq same i
  have band := StakeFall.actualBalanceAt_le_of_hysteresis held
    (history.invariant genesis.invariant).balancesMatch below
  have gains := Run.balance_le_add_epochGains genesis history pq lookahead apart wf tail same i
  refine ⟨by omega, fun quiet => ?_⟩
  have slack := slack_le_upwardBand_of_not_proposer genesis history pq lookahead apart wf held tail
    same quiet below
  exact ⟨slack, by omega⟩

/-- **From PQ, a slot keeps the cap of each position of its first state's registry.**

The epoch keeps every withdrawal credential, and from PQ no upgrade runs.

It is `capAt_of_slot` of `HonestCoreQuorumRiseFall`, which this layer cannot import. -/
theorem capAt_advanceSlotAcross_of_pq {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork) {i : ℕ}
    (inside : i < m.state.validators.data.size) : capAt n i = capAt m i := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pq upgraded
  have found : m.state.validators.data[i]? = some m.state.validators.data[i] :=
    Array.getElem?_eq_getElem inside
  obtain ⟨w, read, sameW⟩ : ∃ w, advanced.validators.data[i]? = some w ∧
      w.withdrawalCredentials = m.state.validators.data[i].withdrawalCredentials := by
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rcases epochIfLast_cases run.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
    · have altair : .altair ≤ m.fork := Nat.le_trans (by decide) pq
      rw [cachedEq, processEpoch_of_altair altair] at epochOk
      exact processEpochAltair_credentials epochOk found
    · rw [AdvanceSlotRun.result, same, cachedEq]
      exact ⟨_, found, rfl⟩
  simp only [capAt, read, found, Option.map_some, Option.getD_some,
    withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, hasCompoundingWithdrawalCredential,
    isCompoundingWithdrawalCredential, sameW]
  rfl

/-- **From PQ, a key at its kept cap at its epoch's start does not rise at the end.**

Inside the epoch its effective balance stays (`PinBranchDrift.effectiveAt_of_same_epoch`).

The end keeps its cap (`capAt_advanceSlotAcross_of_pq`), which bounds the effective balance after.

So a key of an end's risen set that sits at its cap at `b` had its cap changed within the epoch. -/
theorem effectiveAt_end_le_of_atCap {g b z w : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (history : Run config checks g b) (pq : .pq ≤ b.fork) (tail : Run config checks b z)
    (same : getCurrentEpoch z.state = getCurrentEpoch b.state)
    (ok : advanceSlotAcross config checks z = .ok w) {i : ℕ}
    (inside : i < b.state.validators.data.size) (atCap : effectiveAt b i = capAt b i)
    (kept : capAt z i = capAt b i) : effectiveAt w i ≤ effectiveAt z i := by
  have effective := PinBranchDrift.effectiveAt_of_same_epoch tail pq same i
  have pqZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)
  have insideZ : i < z.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps tail.chainSteps)
  have slot := capAt_advanceSlotAcross_of_pq ok pqZ insideZ
  have bounded := effectiveAt_le_capAt_of_run genesis
    ((history.append tail).snoc (.slot ok)) caps i
  omega

/-- **A2's open premise at an end: a key whose cap changes in the epoch keeps a banded slack.**

Take a state `c` that a run from `x` reaches in the end's epoch, and a run `tail` from `c` to `z`.

It covers a key absent from `c`'s registry, or whose cap at `z` differs from its cap at `c`.

Within an epoch a cap changes only by a switch to compounding credentials in a block.

The switch clips the key's balance to the activation balance, its old cap and effective balance.

So at `z` its balance is at most its effective balance, the band and its own gains in `tail`.

It assumes the band covers what the switching block pays the key after the clip.

For a key absent from `c`, it assumes no block of the epoch funds it before `z`.

It is open here: pq-orbit-swarm task 532, the follow-up of task 350, proves it.

That task moves `actualBalanceAt_le_of_converted` to a module that `ForkChoice` may import. -/
def PinSwitchClip (x z : ForkedBeaconState preset) : Prop :=
  ∀ (c : ForkedBeaconState preset) (tail : Run config checks c z),
    Nonempty (Run config checks x c) → getCurrentEpoch c.state = getCurrentEpoch z.state →
    ∀ i, (c.state.validators.data.size ≤ i ∨ capAt z i ≠ capAt c i) →
      actualBalanceAt z i ≤ effectiveAt z i + preset.upwardBand +
        (((tail.epochBlocks (getCurrentEpoch c.state)).filter (·.1 = i)).map (·.2)).sum

/-- The premise at an end holds from any later start the run reaches. -/
theorem PinSwitchClip.of_run {x n z : ForkedBeaconState preset}
    (clip : PinSwitchClip (config := config) (checks := checks) x z) (toN : Run config checks x n) :
    PinSwitchClip (config := config) (checks := checks) n z :=
  fun c tail fromN same => clip c tail (let ⟨r⟩ := fromN; ⟨toN.append r⟩) same

/-- **From PQ, the risen keys' slack at an end is a band per funded key, plus the charge's part.**

Each key of `M` has slack at most the band and its own blocks' gains in the epoch from `b`.

Each passes the band at the end with its credit `c` or inflow `n`, which put it in `K` or `T`.

A key of `M` that proposed in the epoch is slashed at the end's input `z`.

The sum is the end's summand of `Run.slashedProposerCharge`, read on the run `tail` from `b`. -/
theorem sum_risen_slack_le {b z : ForkedBeaconState preset} (tail : Run config checks b z)
    (M K T : Finset ℕ) (c n : ℕ → ℕ)
    (slack : ∀ i ∈ M, actualBalanceAt z i ≤ effectiveAt z i + preset.upwardBand +
      (((tail.epochBlocks (getCurrentEpoch b.state)).filter (·.1 = i)).map (·.2)).sum)
    (threshold : ∀ i ∈ M, effectiveAt z i + preset.upwardBand < actualBalanceAt z i + c i + n i)
    (credited : ∀ i ∈ M, 0 < c i → i ∈ K) (targeted : ∀ i ∈ M, 0 < n i → i ∈ T)
    (proposed : ∀ i ∈ M, (∃ q ∈ tail.epochBlocks (getCurrentEpoch b.state), q.1 = i) →
      (slashedFlagAt z.state i).getD false = true) :
    let blocks := tail.epochBlocks (getCurrentEpoch b.state)
    ∑ i ∈ M, (actualBalanceAt z i - effectiveAt z i) ≤
      preset.upwardBand * (K.card + T.card) +
        ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt z.state i).getD false = true,
          (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum) := by
  intro blocks
  let P := (blocks.map (·.1)).toFinset.filter fun i => (slashedFlagAt z.state i).getD false = true
  have cover := sum_slack_le_of_cover M K T (P ∩ M)
    (fun i => actualBalanceAt z i - effectiveAt z i)
    (fun i => ((blocks.filter (·.1 = i)).map (·.2)).sum) preset.upwardBand
    (fun i member => by
      by_cases block : ∃ q ∈ blocks, q.1 = i
      · left
        obtain ⟨q, inBlocks, named⟩ := block
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, proposed i member ⟨q, inBlocks,
          named⟩⟩, member⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, inBlocks, named⟩)
      · right
        -- With no block of its own, its gains are `0`, so its slack is within the band.
        have none : blocks.filter (·.1 = i) = [] :=
          List.filter_eq_nil_iff.mpr fun q inBlocks named =>
            block ⟨q, inBlocks, of_decide_eq_true named⟩
        have bound := slack i member
        have passed := threshold i member
        simp only [blocks] at none
        rw [none, List.map_nil, List.sum_nil, Nat.add_zero] at bound
        refine ⟨by omega, ?_⟩
        by_cases credit : 0 < c i
        · exact Or.inl (credited i member credit)
        · exact Or.inr (targeted i member (by omega)))
    (fun i member => by
      have := slack i (Finset.mem_inter.mp member).2
      simp only [blocks]
      omega)
  refine cover.trans (Nat.add_le_add_left ?_ _)
  exact Finset.sum_le_sum_of_subset (Finset.inter_subset_left)

/-- **From PQ, the slack of an end's risen missed keys is a band per funded key, plus a charge.**

Each key of `M` is missed by `deepUp`, is active or was idle, and its effective balance rises.

The epoch starts at `b`, which keeps its bands.

A key below its cap there has slack within the band and its gains (`risen_slack_cases`).

A key at its kept cap does not rise (`effectiveAt_end_le_of_atCap`); `clip` covers the rest.

At most `MAX_PENDING_DEPOSITS_PER_EPOCH` keys take a deposit credit at the end.

Each key with consolidation inflow at the end is in `T`.

The rest is the end's summand of `Run.slashedProposerCharge`, read on the run `tail` from `b`. -/
theorem sum_risen_slack_end_le {g b w : ForkedBeaconState preset} {z : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (history : Run config checks g b) (pq : .pq ≤ b.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed b.state) (held : Hysteresis b.state)
    (tail : Run config checks b ⟨.pq, z⟩) (same : getCurrentEpoch z = getCurrentEpoch b.state)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (M : Finset ValidatorIndex)
    (missed : ∀ v ∈ M, deepUp ⟨.pq, z⟩ v = false)
    (rises : ∀ v ∈ M, effectiveAt ⟨.pq, z⟩ v.toNat < effectiveAt w v.toNat)
    (activeOrIdle : ∀ v ∈ M, isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (clip : PinSwitchClip (config := config) (checks := checks) b ⟨.pq, z⟩) (T : Finset ℕ)
    (targeted : ∀ v ∈ M, 0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
      if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
      else 0).sum → v.toNat ∈ T) :
    let blocks := tail.epochBlocks (getCurrentEpoch b.state)
    ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) ≤
      preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + T.card) +
        ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt z i).getD false = true,
          (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum) := by
  dsimp only
  have next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1 := by
    have step := (Step.slot ok).chainStep.epoch_le_succ
    have cross := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at step
    omega
  have reach := history.append tail
  have sources : ∀ (electra : .pectra ≤ Fork.pq),
      ∀ c ∈ (z.pendingConsolidations electra).data.toList,
        ∃ u, z.validators.data[c.sourceIndex.toNat]? = some u ∧ u.exitEpoch ≠ FAR_FUTURE_EPOCH :=
    fun electra c member => by
      obtain ⟨u, read, -, -, set⟩ :=
        (reach.pendingConsolidation_invariant genesis electra delay fun _ => delays).2 c member
      exact ⟨u, read, set⟩
  have rise := crossing_rise_of_missed_carry genesis reach ok (Nat.le_refl _) delay next lookahead
    sources
  dsimp only at rise
  obtain ⟨reset, credit, -, -, -, -, -, -, -, -, -, -, -, threshold, ⟨K, countK, inK⟩, sizeEq⟩ :=
    rise
  -- A key outside `z`'s registry has no balance and no effective balance there.
  have matched := (reach.invariant genesis.invariant).balancesMatch
  have outside : ∀ v ∈ M, ¬ v.toNat < z.validators.data.size →
      actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat = 0 := fun v _ out => by
    have noneV : z.validators.data[v.toNat]? = none :=
      Array.getElem?_eq_none (Nat.le_of_not_lt out)
    have noneB : z.balances.data[v.toNat]? = none :=
      Array.getElem?_eq_none (by
        change z.balances.data.size = _ at matched
        exact matched ▸ Nat.le_of_not_lt out)
    simp [actualBalanceAt, effectiveAt, noneV, noneB]
  -- Each risen key's slack at `z` is at most the band and its own blocks' gains.
  have slackOf : ∀ v ∈ M, actualBalanceAt ⟨.pq, z⟩ v.toNat ≤ effectiveAt ⟨.pq, z⟩ v.toNat +
      preset.upwardBand +
        (((tail.epochBlocks (getCurrentEpoch b.state)).filter (·.1 = v.toNat)).map (·.2)).sum :=
    fun v member => by
      by_cases covered : b.state.validators.data.size ≤ v.toNat ∨
          capAt ⟨.pq, z⟩ v.toNat ≠ capAt b v.toNat
      · exact clip b tail ⟨.nil⟩ same.symm v.toNat covered
      · simp only [not_or, not_le, not_not] at covered
        obtain ⟨insideB, keptCap⟩ := covered
        have capped := effectiveAt_le_capAt_of_run genesis history caps v.toNat
        by_cases under : effectiveAt b v.toNat < capAt b v.toNat
        · have cases := risen_slack_cases genesis history pq lookahead apart wf held tail
            same under (c := 0) (n := 0)
          omega
        · have flat := effectiveAt_end_le_of_atCap genesis caps history pq tail same ok insideB
            (by omega) keptCap
          have up := rises v member
          omega
  -- Each key of `M` is slashed at `z`, or inactive now and idle before.
  have status : ∀ v ∈ M, (slashedFlagAt z v.toNat).getD false = true ∨
      (isActiveAt z (getCurrentEpoch z) v.toNat = false ∧
        isActiveAt z (getPreviousEpoch z) v.toNat = false) := fun v member => by
    by_cases flag : (slashedFlagAt z v.toNat).getD false = true
    · exact .inl flag
    · have up := missed v member
      have inactive : isActiveAt z (getCurrentEpoch z) v.toNat = false := by
        cases now : isActiveAt z (getCurrentEpoch z) v.toNat
        · rfl
        · simp [deepUp_pq, pinUpcomingAt, now, getCurrentEpoch_le_activityFixedEpoch, flag] at up
      refine .inr ⟨inactive, ?_⟩
      rcases activeOrIdle v member with active | idle
      · rw [inactive] at active
        exact absurd active Bool.false_ne_true
      · exact idle
  have kept := activeKept_of_chainSteps_of_pq tail.chainSteps (Nat.le_trans (by decide) pq)
  -- Only the keys inside `z`'s registry have slack.
  let N := M.filter fun v => v.toNat < z.validators.data.size
  have inside : ∀ v ∈ N, v.toNat < z.validators.data.size := fun v member =>
    (Finset.mem_filter.mp member).2
  have restrict : ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) =
      ∑ v ∈ N, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) :=
    (Finset.sum_filter_of_ne fun v member ne => by
      by_contra out
      exact ne (outside v member out)).symm
  have inM : ∀ v ∈ N, v ∈ M := fun v member => (Finset.mem_filter.mp member).1
  have bound := sum_risen_slack_le tail
    (N.image (·.toNat)) K T credit
    (fun i => ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
      if c.targetIndex.toNat = i then consolidationGain z (getCurrentEpoch z + 1) c else 0).sum)
    (fun i member => by
      obtain ⟨v, inN, rfl⟩ := Finset.mem_image.mp member
      exact slackOf v (inM v inN))
    (fun i member => by
      obtain ⟨v, inN, rfl⟩ := Finset.mem_image.mp member
      have inM := inM v inN
      have here := inside v inN
      have read := Array.getElem?_eq_getElem here
      have missedOld : z.validators.data[v.toNat].slashed = true ∨
          isActiveAt z (getPreviousEpoch z) v.toNat = false := by
        rcases status v inM with flag | ⟨-, idle⟩
        · left
          simpa [slashedFlagAt, read] using flag
        · exact .inr idle
      have risen : z.validators.data[v.toNat].effectiveBalance.toNat < effectiveAt w v.toNat := by
        simpa [effectiveAt, read] using rises v inM
      have passed := threshold v _ read missedOld risen
      simpa [effectiveAt, read] using passed)
    (fun i member positive => by
      obtain ⟨v, inN, rfl⟩ := Finset.mem_image.mp member
      exact inK _ (by rw [sizeEq]; exact inside v inN) positive)
    (fun i member positive => by
      obtain ⟨v, inN, rfl⟩ := Finset.mem_image.mp member
      exact targeted v (inM v inN) positive)
    (fun i member proposed => by
      obtain ⟨v, inN, rfl⟩ := Finset.mem_image.mp member
      rcases status v (inM v inN) with flag | ⟨inactive, -⟩
      · exact flag
      · have atB : isActiveAt b.state (getCurrentEpoch b.state) v.toNat = false := by
          rw [← kept _ (getCurrentEpoch_le_activityFixedEpoch _) v.toNat, ← same]
          exact inactive
        obtain ⟨q, inBlocks, named⟩ := proposed
        exact absurd named (Run.not_proposer_of_inactive_same_epoch genesis history pq lookahead
          tail same atB q inBlocks))
  dsimp only at bound
  rw [Finset.sum_image fun x _ y _ eq => UInt64.toNat_inj.mp eq] at bound
  rw [restrict]
  refine bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  omega

open PinDeepJoint in
/-- **From PQ, an end's gated outside rise and carry fit bands, inflow, carry, churn and a charge.**

It is `gatedOutsideRise_end_le_carry`, with the slack bounded by `sum_risen_slack_end_le`.

The epoch starts at `b`, which keeps its bands; `clip` covers the keys whose cap changes.

Each risen key with consolidation inflow at the end is in `T`. -/
theorem gatedOutsideRise_end_le_charged {g b w : ForkedBeaconState preset}
    {z : BeaconState preset .pq} (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (history : Run config checks g b) (pq : .pq ≤ b.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed b.state) (held : Hysteresis b.state)
    (tail : Run config checks b ⟨.pq, z⟩) (same : getCurrentEpoch z = getCurrentEpoch b.state)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1)
    (U : Finset ValidatorIndex) (ω : ValidatorIndex → ℤ)
    (activeOrIdle : ∀ v ∈ U, 0 < ω v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (kept : ∀ v ∈ U, ∀ old, z.validators.data[v.toNat]? = some old →
      old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1)
    (clip : PinSwitchClip (config := config) (checks := checks) b ⟨.pq, z⟩) (T : Finset ℕ)
    (targeted : ∀ v ∈ U, 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) →
      0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
        if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
        else 0).sum → v.toNat ∈ T) :
    let M := U.filter fun v => 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    let blocks := tail.epochBlocks (getCurrentEpoch b.state)
    ∑ v ∈ U, (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + T.card) +
        ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt z i).getD false = true,
          (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq := by
  dsimp only
  have reach := history.append tail
  have carry := gatedOutsideRise_end_le_carry genesis reach ok crossing delay delays lookahead room
    U ω activeOrIdle kept
  dsimp only at carry
  -- A key of `M` is missed by `deepUp`, rises, and is active or was idle.
  have facts : ∀ v ∈ U.filter fun v => 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0),
      deepUp ⟨.pq, z⟩ v = false ∧
      effectiveAt ⟨.pq, z⟩ v.toNat < effectiveAt w v.toNat ∧
      (isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) := fun v member => by
    obtain ⟨inU, pos⟩ := Finset.mem_filter.mp member
    have missed := (slashed_or_idle_of_gated z w (activeOrIdle v inU) pos).1
    have weighted : 0 < ω v := by
      by_contra none
      simp [none] at pos
    simp only [weighted, ↓reduceIte, outsideRise, missed] at pos
    exact ⟨missed, by omega, activeOrIdle v inU weighted⟩
  have slack := sum_risen_slack_end_le genesis caps history pq lookahead apart wf held tail same ok
    crossing delay delays (U.filter fun v => 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w
      else 0)) (fun v member => (facts v member).1) (fun v member => (facts v member).2.1)
    (fun v member => (facts v member).2.2)
    clip T
    (fun v member => targeted v (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2)
  dsimp only at slack
  omega

open PinDeepJoint in
/-- **From PQ, `gatedOutsideRise_end_le_charged` at an end of any run from an epoch's first state.**

The run starts at `x`, the first state of its epoch, which keeps its bands.

The end's epoch starts at `x`, or at the slot where the run enters it (`epochBlocks_eq_of_cross`).

So the charge reads the run's own blocks in the end's epoch, as `Run.slashedProposerCharge` does.

The keys whose cap changes in the end's epoch take `clip`, A2's open premise. -/
theorem gatedOutsideRise_end_le_charged_of_run {g x w : ForkedBeaconState preset}
    {z : BeaconState preset .pq} (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (held : Hysteresis x.state)
    (run : Run config checks x ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1)
    (U : Finset ValidatorIndex) (ω : ValidatorIndex → ℤ)
    (activeOrIdle : ∀ v ∈ U, 0 < ω v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (kept : ∀ v ∈ U, ∀ old, z.validators.data[v.toNat]? = some old →
      old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1)
    (clip : PinSwitchClip (config := config) (checks := checks) x ⟨.pq, z⟩) (T : Finset ℕ)
    (targeted : ∀ v ∈ U, 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) →
      0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
        if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
        else 0).sum → v.toNat ∈ T) :
    let M := U.filter fun v => 0 < (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    let blocks := run.epochBlocks (getCurrentEpoch z)
    ∑ v ∈ U, (if 0 < ω v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + T.card) +
        ∑ i ∈ (blocks.map (·.1)).toFinset with (slashedFlagAt z i).getD false = true,
          (preset.upwardBand + ((blocks.filter (·.1 = i)).map (·.2)).sum) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq := by
  dsimp only
  have forward := currentEpoch_le_of_chainSteps run.chainSteps
  by_cases same : getCurrentEpoch z = getCurrentEpoch x.state
  · have bound := gatedOutsideRise_end_le_charged genesis caps history pq lookahead apart wf held
      run same ok crossing delay delays room U ω activeOrIdle kept clip T targeted
    dsimp only at bound
    rw [← same] at bound
    exact bound
  · have earlier : getCurrentEpoch x.state < getCurrentEpoch z :=
      UInt64.lt_of_le_of_ne forward (Ne.symm same)
    obtain ⟨m, n, pre, slot, rest, -, entering, sameN, reads⟩ :=
      run.epochBlocks_eq_of_cross earlier
    have toN : Run config checks x n := pre.snoc (Step.slot slot)
    have heldN := hysteresis_of_run_slot genesis bands caps activation (history.append pre) slot
      (slot_mod_eq_zero_of_crossing slot entering)
    have pqN : .pq ≤ n.fork := Nat.le_trans pq (fork_le_of_chainSteps toN.chainSteps)
    have bound := gatedOutsideRise_end_le_charged genesis caps (history.append toN) pqN lookahead
      apart (Run.attestingSetsWellFormed lookahead toN wf) heldN rest sameN.symm ok crossing delay
      delays room U ω activeOrIdle kept (clip.of_run toN) T targeted
    dsimp only at bound
    rw [sameN] at bound
    erw [reads]
    exact bound

open PinDeepJoint in
/-- **From PQ, a run's gated outside rise from an epoch's first state fits its per-end terms.**

The run starts at `x`, the first state of its epoch, which keeps its bands.

The gate at an end is a weight `ω` read at the end's epoch.

Each end pays one band per deposit credit and per target in `T`, its inflow `I`, and `C`.

The run also pays its first carry and its slashed-proposer charge. -/
theorem _root_.EthLib.Consensus.Run.gatedOutsideRise_le_charged {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (held : Hysteresis x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (run : Run config checks x y)
    (U : Finset ValidatorIndex) (ω : ℕ → ValidatorIndex → ℤ)
    (T : ForkedBeaconState preset → Finset ℕ)
    (I : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (each : ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks x ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w y → getCurrentEpoch z < getCurrentEpoch w.state →
      let gated := fun v => if 0 < ω (getCurrentEpoch z).toNat v then
        outsideRise deepUp v ⟨.pq, z⟩ w else 0
      (activityFixedEpoch z).toNat < 2 ^ 64 - 1 ∧
      (∀ v ∈ U, 0 < ω (getCurrentEpoch z).toNat v →
        isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
          isActiveAt z (getPreviousEpoch z) v.toNat = false) ∧
      (∀ v ∈ U, 0 < ω (getCurrentEpoch z).toNat v → ∀ old, z.validators.data[v.toNat]? = some old →
        old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1) ∧
      PinSwitchClip (config := config) (checks := checks) x ⟨.pq, z⟩ ∧
      (∀ v ∈ U, 0 < gated v →
        0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum → v.toNat ∈ T ⟨.pq, z⟩) ∧
      ∑ v ∈ U.filter (fun v => 0 < gated v),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ I ⟨.pq, z⟩ w) :
    run.crossSum (fun m l => ∑ v ∈ U, if 0 < ω (getCurrentEpoch m.state).toNat v then
        outsideRise deepUp v m l else 0) + fundingCarry y ≤
      run.crossSum (fun m l =>
        preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T m).card) + I m l) +
        run.slashedProposerCharge + fundingCarry x +
        depositChurnCap config Fork.pq * run.crossSum (fun _ _ => 1) := by
  refine run.crossSum_add_carry_le_charged _ _ _ fun {m l} pre step post crossing => ?_
  dsimp only
  -- PQ is the last fork, so the end's input is at PQ.
  have midPq : m.fork = .pq := by
    have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    generalize m.fork = f at late
    cases f <;> first | rfl | exact absurd late (by decide)
  obtain ⟨f, z⟩ := m
  dsimp only at midPq
  subst midPq
  obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing crossing
  obtain ⟨room, activeOrIdle, kept, clip, targeted, inflow⟩ := each pre ok post crossing
  -- Only the weighted keys count, so the end bound takes them alone.
  let weighted := U.filter fun v => 0 < ω (getCurrentEpoch z).toNat v
  have bound := gatedOutsideRise_end_le_charged_of_run genesis bands caps activation history pq
    lookahead apart wf held pre ok crossing delay delays room weighted (ω (getCurrentEpoch z).toNat)
    (fun v member => activeOrIdle v (Finset.mem_filter.mp member).1)
    (fun v member => kept v (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2)
    clip
    (T ⟨.pq, z⟩) (fun v member => targeted v (Finset.mem_filter.mp member).1)
  have gatedEq : ∀ p : ValidatorIndex → Prop, [DecidablePred p] →
      (∀ v, p v → 0 < ω (getCurrentEpoch z).toNat v) → weighted.filter p = U.filter p :=
    fun p _ implies => by
      ext v
      simp only [weighted, Finset.mem_filter]
      constructor
      · intro member
        exact ⟨member.1.1, member.2⟩
      · intro member
        exact ⟨⟨member.1, implies v member.2⟩, member.2⟩
  have positive : ∀ v, 0 < (if 0 < ω (getCurrentEpoch z).toNat v then
      outsideRise deepUp v ⟨.pq, z⟩ l else 0) →
      0 < ω (getCurrentEpoch z).toNat v := fun v pos => by
    by_contra none
    simp [none] at pos
  have sumEq : ∑ v ∈ weighted, (if 0 < ω (getCurrentEpoch z).toNat v then
      outsideRise deepUp v ⟨.pq, z⟩ l else 0) = ∑ v ∈ U, (if 0 < ω (getCurrentEpoch z).toNat v then
      outsideRise deepUp v ⟨.pq, z⟩ l else 0) :=
    Finset.sum_filter_of_ne fun v _ ne => by
      by_contra none
      simp [none] at ne
  rw [gatedEq _ positive, sumEq] at bound
  dsimp only at bound inflow ⊢
  refine bound.trans ?_
  have := Nat.add_le_add_left inflow
    (preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T ⟨.pq, z⟩).card))
  omega

/-- **With two slots per epoch, a state's fixed epoch is below `FAR_FUTURE_EPOCH`.**

An epoch is at most half the largest slot, so it is below `2 ^ 63`.

The seed lookahead is below `2 ^ 63` too, so their sum stays below `2 ^ 64 - 1`. -/
theorem activityFixedEpoch_lt_farFuture {fork : Fork}
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (seed : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 63) (z : BeaconState preset fork) :
    (activityFixedEpoch z).toNat < 2 ^ 64 - 1 := by
  rw [activityFixedEpoch_toNat]
  have half : (getCurrentEpoch z).toNat < 2 ^ 63 := by
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    have slotBound := z.slot.toNat_lt
    have quotient : z.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ z.slot.toNat / 2 :=
      Nat.div_le_div_left twoSlots (by omega)
    change z.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < 2 ^ 63
    omega
  omega

/-- **From PQ, a key active later than an end's epoch is not withdrawable by the next epoch.**

The run from the end's input `z` keeps an assigned exit (`Run.registryKept`).

The key is active at a later state in an epoch `t` from `z`'s epoch on, so its exit is after `t`.

Its withdrawable epoch is at least its exit (`ExitsOrdered`). -/
theorem not_withdrawable_of_active_later {z : BeaconState preset .pq}
    {X : ForkedBeaconState preset} (holds : Invariant z) (run : Run config checks ⟨.pq, z⟩ X)
    {i : ℕ} {t : Epoch} (later : isActiveAt X.state t i = true)
    (from_ : getCurrentEpoch z ≤ t) :
    ∀ old, z.validators.data[i]? = some old → old.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ¬ old.withdrawableEpoch < getCurrentEpoch z + 1 := by
  intro old found far
  obtain ⟨w, read, activeW⟩ := isActiveAt_eq_true_iff.mp later
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
  have kept := Run.registryKept holds run (.inr (show Fork.izar ≤ Fork.pq by decide))
  obtain ⟨w', read', life⟩ := kept.life.validators i old found
  rw [read, Option.some.injEq] at read'
  subst read'
  have exitEq := life.exitEpoch far
  have ordered := holds.exitsOrdered old (Array.mem_of_getElem? found)
  have tExit := UInt64.lt_iff_toNat_lt.mp activeW.2
  have fromNat := UInt64.le_iff_toNat_le.mp from_
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  rw [exitEq] at tExit
  have exitBound := old.exitEpoch.toNat_lt
  intro early
  have earlyNat := UInt64.lt_iff_toNat_lt.mp early
  rw [UInt64.toNat_add, UInt64.toNat_one] at earlyNat
  change _ < (_ + 1) % 2 ^ 64 at earlyNat
  rw [Nat.mod_eq_of_lt (by omega)] at earlyNat
  omega

open PinDeepJoint in
/-- **From PQ, a key with positive rise weight on A at an end is active at `pulled` from then.**

Its weight comes from the call's voters, in `pulled`'s current core, or from a later credit on A. -/
theorem active_at_pulled_of_riseWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) {v : ValidatorIndex}
    {E : ℕ} (pos : 0 < riseWeightA pq pulled voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt pulled t v.toNat = true := by
  rcases riseWeightA_pos pos with ⟨early, voter⟩ | credited
  · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf (voting voter)⟩
  · exact active_later_of_credited window twoSlots genesis pre branch credited

open PinDeepJoint in
/-- **From PQ, a key with positive rise weight on B at an end is active at `counted` from then.**

Its weight comes from the counted quorum, in a core of `counted`, or from a later credit on B. -/
theorem active_at_counted_of_riseWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) {voters : Finset ValidatorIndex} {v : ValidatorIndex}
    {E : ℕ} (pos : 0 < riseWeightB pq counted voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt counted t v.toNat = true := by
  rcases riseWeightB_pos pos with ⟨early, voter⟩ | credited
  · rcases Finset.mem_union.mp (quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp voter).1)
      with current | previous
    · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf current⟩
    · have prevNat := getPreviousEpoch_toNat counted
      exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf previous⟩
  · exact active_later_of_credited window twoSlots genesis pre branch credited

/-- A run inside one epoch crosses no epoch, so its cross sum is `0`. -/
theorem _root_.EthLib.Consensus.Run.crossSum_eq_zero_of_same_epoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) : run.crossSum f = 0 := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have low := currentEpoch_le_of_chainSteps pre.chainSteps
    have high := step.chainStep.currentEpoch_le
    have midEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (same ▸ high) low
    have flat : ¬ getCurrentEpoch middle.state < getCurrentEpoch last.state := by
      rw [same, midEpoch]
      exact UInt64.lt_irrefl _
    simp only [Run.crossSum, ih midEpoch, flat, ↓reduceIte]

/-- **A branch run's end amounts are the cross sum of the run from its epoch's first state.**

The run from `b` to the split stays in one epoch, so it adds no end. -/
theorem _root_.EthLib.Consensus.Run.endAmount_eq_crossSum_append {b x y : ForkedBeaconState preset}
    (toSplit : Run config checks b x) (same : getCurrentEpoch b.state = getCurrentEpoch x.state)
    (run : Run config checks x y) (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.endAmount (fun z w => (f z w : ℤ)) = ((toSplit.append run).crossSum f : ℤ) := by
  rw [run.endAmount_eq_crossSum, Run.crossSum_append,
    toSplit.crossSum_eq_zero_of_same_epoch same.symm, Nat.zero_add]

open PinDeepJoint in
/-- **From PQ, branch A's gated outside rise from the split's epoch start fits its per-end terms.**

It is `Run.gatedOutsideRise_le_charged` at the rise weight on A, on a run from `x` to `pulled`.

Each end's `room`, activity and withdrawable premises hold: a weighted key is active at `pulled`.

Each end still takes `PinSwitchClip` (A2's open premise), its targets `T` and its inflow `I`. -/
theorem _root_.EthLib.Consensus.Run.gatedOutsideRise_le_charged_A (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (seed : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 63) {pq : .pq ≤ Fork.pq}
    {g x : ForkedBeaconState preset} {split pulled : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (history : Run config checks g x) (pqX : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (held : Hysteresis x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (toSplit : Run config checks g ⟨.pq, split⟩) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wfPulled : AttestingSetsWellFormed pulled) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (run : Run config checks x ⟨.pq, pulled⟩) (U : Finset ValidatorIndex)
    (T : ForkedBeaconState preset → Finset ℕ)
    (I : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (each : ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks x ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, pulled⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      let gated := fun v => if 0 < riseWeightA pq pulled voters updates v (getCurrentEpoch z).toNat
        then outsideRise deepUp v ⟨.pq, z⟩ w else 0
      PinSwitchClip (config := config) (checks := checks) x ⟨.pq, z⟩ ∧
      (∀ v ∈ U, 0 < gated v →
        0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum → v.toNat ∈ T ⟨.pq, z⟩) ∧
      ∑ v ∈ U.filter (fun v => 0 < gated v),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ I ⟨.pq, z⟩ w) :
    run.crossSum (fun m l => ∑ v ∈ U,
        if 0 < riseWeightA pq pulled voters updates v (getCurrentEpoch m.state).toNat then
          outsideRise deepUp v m l else 0) + fundingCarry ⟨.pq, pulled⟩ ≤
      run.crossSum (fun m l =>
        preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T m).card) + I m l) +
        run.slashedProposerCharge + fundingCarry x +
        depositChurnCap config Fork.pq * run.crossSum (fun _ _ => 1) := by
  refine Run.gatedOutsideRise_le_charged genesis bands caps activation history pqX lookahead apart
    wf held delay delays run U (fun E v => riseWeightA pq pulled voters updates v E) T I
    fun {z w} pre ok post crossing => ?_
  obtain ⟨clip, targeted, inflow⟩ := each pre ok post crossing
  have holds := (history.append pre).invariant genesis.invariant
  have toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩ := (Run.nil.snoc (.slot ok)).append post
  refine ⟨activityFixedEpoch_lt_farFuture twoSlots seed z, fun v _ pos => ?_,
    fun v _ pos => ?_, clip, targeted, inflow⟩
  · exact active_or_idle_of_riseWeightA_pos window twoSlots genesis toSplit branch wfPulled holds
      toPulled voting pos
  · obtain ⟨t, from_, later⟩ :=
      active_at_pulled_of_riseWeightA_pos window twoSlots genesis toSplit branch wfPulled voting pos
    exact not_withdrawable_of_active_later holds toPulled later (UInt64.le_iff_toNat_le.mpr from_)

open PinDeepJoint in
/-- **From PQ, branch B's gated outside rise from the split's epoch start fits its per-end terms.**

It is `Run.gatedOutsideRise_le_charged` at the rise weight on B, on a run from `x` to `counted`.

Each end's `room`, activity and withdrawable premises hold: a weighted key is active at `counted`.

Each end still takes `PinSwitchClip` (A2's open premise), its targets `T` and its inflow `I`. -/
theorem _root_.EthLib.Consensus.Run.gatedOutsideRise_le_charged_B (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (seed : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 63) {pq : .pq ≤ Fork.pq}
    {g x : ForkedBeaconState preset} {split counted : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (history : Run config checks g x) (pqX : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (wf : AttestingSetsWellFormed x.state) (held : Hysteresis x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (toSplit : Run config checks g ⟨.pq, split⟩) {updates : List (BeaconState preset .pq)}
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wfCounted : AttestingSetsWellFormed counted) {voters : Finset ValidatorIndex}
    (run : Run config checks x ⟨.pq, counted⟩) (U : Finset ValidatorIndex)
    (T : ForkedBeaconState preset → Finset ℕ)
    (I : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (each : ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks x ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, counted⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      let gated := fun v => if 0 < riseWeightB pq counted voters updates v (getCurrentEpoch z).toNat
        then outsideRise deepUp v ⟨.pq, z⟩ w else 0
      PinSwitchClip (config := config) (checks := checks) x ⟨.pq, z⟩ ∧
      (∀ v ∈ U, 0 < gated v →
        0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum → v.toNat ∈ T ⟨.pq, z⟩) ∧
      ∑ v ∈ U.filter (fun v => 0 < gated v),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ I ⟨.pq, z⟩ w) :
    run.crossSum (fun m l => ∑ v ∈ U,
        if 0 < riseWeightB pq counted voters updates v (getCurrentEpoch m.state).toNat then
          outsideRise deepUp v m l else 0) + fundingCarry ⟨.pq, counted⟩ ≤
      run.crossSum (fun m l =>
        preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T m).card) + I m l) +
        run.slashedProposerCharge + fundingCarry x +
        depositChurnCap config Fork.pq * run.crossSum (fun _ _ => 1) := by
  refine Run.gatedOutsideRise_le_charged genesis bands caps activation history pqX lookahead apart
    wf held delay delays run U (fun E v => riseWeightB pq counted voters updates v E) T I
    fun {z w} pre ok post crossing => ?_
  obtain ⟨clip, targeted, inflow⟩ := each pre ok post crossing
  have holds := (history.append pre).invariant genesis.invariant
  have toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩ :=
    (Run.nil.snoc (.slot ok)).append post
  refine ⟨activityFixedEpoch_lt_farFuture twoSlots seed z, fun v _ pos => ?_,
    fun v _ pos => ?_, clip, targeted, inflow⟩
  · exact active_or_idle_of_riseWeightB_pos window twoSlots genesis toSplit branch wfCounted holds
      toCounted pos
  · obtain ⟨t, from_, later⟩ :=
      active_at_counted_of_riseWeightB_pos window twoSlots genesis toSplit branch wfCounted pos
    exact not_withdrawable_of_active_later holds toCounted later (UInt64.le_iff_toNat_le.mpr from_)

/-- **A run inside one epoch keeps the deposit carry.**

So the carry at the first state of the split's epoch is the carry at the split. -/
theorem _root_.EthLib.Consensus.Run.fundingCarry_of_same_epoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    fundingCarry y = fundingCarry x := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have low := currentEpoch_le_of_chainSteps pre.chainSteps
    have high := step.chainStep.currentEpoch_le
    have midEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (same ▸ high) low
    rw [step.fundingCarry_of_same_epoch (same.trans midEpoch.symm), ih midEpoch]

/-- **From PQ, a run bound from the split's epoch start pays the carry at `fin` instead.**

The run from `b` to the split stays in one epoch, so the carry at `b` is the split's.

That is at most the carry at `fin` and one churn per epoch to the split (`PinDeepCarry.carry_le`).

The run's ends are at most its epochs after the split's, so the churns add to one per epoch. -/
theorem _root_.EthLib.Consensus.Run.crossSum_le_of_fin {g b y : ForkedBeaconState preset}
    {fin split : BeaconState preset .pq} (genesis : Genesis config checks g)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (shared : Run config checks g ⟨.pq, fin⟩) (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (toSplit : Run config checks b ⟨.pq, split⟩)
    (same : getCurrentEpoch b.state = getCurrentEpoch split)
    (run : Run config checks b y) (F G : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (S : ℕ)
    (bound : run.crossSum F + fundingCarry y ≤ run.crossSum G + S + fundingCarry b +
      depositChurnCap config Fork.pq * run.crossSum (fun _ _ => 1)) :
    run.crossSum F ≤ run.crossSum G + S + pinDepositCarry fin +
      config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat) := by
  have carryB : fundingCarry b = pinDepositCarry split :=
    (toSplit.fundingCarry_of_same_epoch same.symm).symm
  have carrySplit := PinDeepCarry.carry_le (Nat.le_refl _) genesis shared toFin delay
  have ends : run.crossSum (fun _ _ => 1) ≤
      (getCurrentEpoch y.state).toNat - (getCurrentEpoch split).toNat := by
    have := run.crossSum_one_le
    rwa [same] at this
  have cap :
      depositChurnCap config Fork.pq = config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat := by
    simp [depositChurnCap, show Fork.glamsterdam ≤ Fork.pq from by decide]
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toFin.chainSteps)
  have splitY : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch y.state).toNat := by
    have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
    rwa [same] at this
  rw [cap, carryB] at bound
  have mono := Nat.mul_le_mul_left config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat ends
  have spread := Nat.mul_add config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
    ((getCurrentEpoch split).toNat - (getCurrentEpoch fin).toNat)
    ((getCurrentEpoch y.state).toNat - (getCurrentEpoch split).toNat)
  have total : ((getCurrentEpoch split).toNat - (getCurrentEpoch fin).toNat) +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch split).toNat) =
      (getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat := by omega
  rw [total] at spread
  omega

/-- A constant added at each end adds that constant once per end. -/
theorem _root_.EthLib.Consensus.Run.crossSum_const_add {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (c : ℕ)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.crossSum (fun m l => c + f m l) = c * run.crossSum (fun _ _ => 1) + run.crossSum f := by
  induction run with
  | nil => simp [Run.crossSum]
  | snoc pre step ih =>
    simp only [Run.crossSum, ih]
    split
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    · rw [Nat.add_zero, Nat.add_zero, Nat.add_zero]

/-- **From PQ, a branch bound from the split's epoch start fits the departed rise's per-end terms.**

The churn and bands at each end, and the churn from `fin` to the split, fit `d - 1` epochs.

Here `d` is the pin's depth at `pulled`, and each end has `MAX_PENDING_DEPOSITS_PER_EPOCH` bands.

The run ends at most one epoch after `pulled`, as branch B's `counted` does. -/
theorem _root_.EthLib.Consensus.Run.crossSum_le_departed {g b y : ForkedBeaconState preset}
    {fin split pulled : BeaconState preset .pq} (genesis : Genesis config checks g)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (shared : Run config checks g ⟨.pq, fin⟩) (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (toSplit : Run config checks b ⟨.pq, split⟩)
    (same : getCurrentEpoch b.state = getCurrentEpoch split)
    (run : Run config checks b y)
    (late : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (F : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (T : ForkedBeaconState preset → Finset ℕ)
    (I : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) (S : ℕ)
    (bound : run.crossSum F + fundingCarry y ≤
      run.crossSum (fun m l =>
        preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T m).card) + I m l) +
        S + fundingCarry b + depositChurnCap config Fork.pq * run.crossSum (fun _ _ => 1)) :
    run.crossSum F ≤ run.crossSum (fun m l => preset.upwardBand * (T m).card + I m l) + S +
      pinDepositCarry fin +
      (config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand) *
        (pinDepth pulled fin - 1) := by
  have split' : run.crossSum (fun m l =>
      preset.upwardBand * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (T m).card) + I m l) =
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand *
        run.crossSum (fun _ _ => 1) +
      run.crossSum (fun m l => preset.upwardBand * (T m).card + I m l) := by
    rw [← run.crossSum_const_add]
    congr 1
    funext m l
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm preset.upwardBand]
  rw [split'] at bound
  have fin' := Run.crossSum_le_of_fin genesis delay shared toFin toSplit same run F
    (fun m l => preset.upwardBand * (T m).card + I m l)
    (S + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand *
      run.crossSum (fun _ _ => 1)) (by omega)
  have ends : run.crossSum (fun _ _ => 1) ≤
      (getCurrentEpoch y.state).toNat - (getCurrentEpoch split).toNat := by
    have := run.crossSum_one_le
    rwa [same] at this
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toFin.chainSteps)
  have depth : (getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat ≤
      pinDepth pulled fin - 1 := by
    unfold pinDepth
    omega
  have endsDepth : run.crossSum (fun _ _ => 1) ≤ pinDepth pulled fin - 1 := by omega
  have churn := Nat.mul_le_mul_left config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat depth
  have bands := Nat.mul_le_mul_left
    (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand) endsDepth
  rw [Nat.add_mul]
  omega

/-- The consolidation charge at a coefficient is that coefficient times the charge at `1`. -/
theorem pinConsolidationInflow_eq_mul {fork : Fork} (coeff : ℕ)
    (state finalizedState : BeaconState preset fork) :
    pinConsolidationInflow coeff state finalizedState =
      coeff * pinConsolidationInflow 1 state finalizedState := by
  unfold pinConsolidationInflow
  split <;> simp

open PinDeepJoint in
/-- **From PQ, the two branches' outside rise fits `PinDeepOutsideRiseWithin` (C2).**

Each branch takes `Run.gatedOutsideRise_le_charged_A` or `…_B` from the epoch start `b`.

`Run.crossSum_le_departed` turns its carry and per-end churn into the departed rise's terms.

Each end takes `PinSwitchClip`, A2's open premise; the targets `T` and inflow `I` are PR 286's.

Each branch's bands per target and inflow fit the charged consolidations (`inflowA`, `inflowB`). -/
theorem pinDeepOutsideRiseWithin_of_ends (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (seed : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 63)
    {g : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {pq : .pq ≤ Fork.pq}
    {b split pulled counted fin : BeaconState preset .pq} {voters : Finset ValidatorIndex}
    {updatesA updatesB : List (BeaconState preset .pq)}
    (shared : Run config checks g ⟨.pq, fin⟩) (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (fromGenesis : Run config checks g ⟨.pq, split⟩)
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (wfPulled : AttestingSetsWellFormed pulled) (wfCounted : AttestingSetsWellFormed counted)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (TA TB : ForkedBeaconState preset → Finset ℕ)
    (IA IB : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (endsA : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, pulled⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      let gated := fun v => if 0 < riseWeightA pq pulled voters updatesA v (getCurrentEpoch z).toNat
        then outsideRise deepUp v ⟨.pq, z⟩ w else 0
      let U := deepKeys config pq pulled counted fin voters updatesA updatesB
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩ ∧
      (∀ v ∈ U, 0 < gated v →
        0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum → v.toNat ∈ TA ⟨.pq, z⟩) ∧
      ∑ v ∈ U.filter (fun v => 0 < gated v),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ IA ⟨.pq, z⟩ w)
    (endsB : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, counted⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      let gated := fun v =>
        if 0 < riseWeightB pq counted voters updatesB v (getCurrentEpoch z).toNat then
          outsideRise deepUp v ⟨.pq, z⟩ w else 0
      let U := deepKeys config pq pulled counted fin voters updatesA updatesB
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩ ∧
      (∀ v ∈ U, 0 < gated v →
        0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum → v.toNat ∈ TB ⟨.pq, z⟩) ∧
      ∑ v ∈ U.filter (fun v => 0 < gated v),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ IB ⟨.pq, z⟩ w)
    (inflowA : runA.crossSum (fun m l => preset.upwardBand * (TA m).card + IA m l) ≤
      pinConsolidationInflow 1 pulled fin + preset.upwardBand * pinInflowEntryCount pulled fin)
    (inflowB : runB.crossSum (fun m l => preset.upwardBand * (TB m).card + IB m l) ≤
      pinConsolidationInflowAt (getCurrentEpoch counted) 1 fin +
        preset.upwardBand * pinInflowEntryCountAt (getCurrentEpoch counted) fin) :
    PinDeepOutsideRiseWithin (config := config) (checks := checks) pq g b split pulled counted fin
      voters updatesA updatesB toSplit runA runB := by
  intro start same
  obtain ⟨-, held, -, ⟨toB⟩⟩ := id start
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfB : AttestingSetsWellFormed b :=
    AttestingSetsWellFormed.of_run_of_lt lookahead toB genesisBefore
  let U := deepKeys config pq pulled counted fin voters updatesA updatesB
  have boundA := Run.gatedOutsideRise_le_charged_A window twoSlots seed genesis bands caps
    activation toB (Nat.le_refl _) lookahead apart wfB held delay delays fromGenesis branchA
    wfPulled voting (toSplit.append runA) U TA IA
    (fun pre ok post crossing => endsA start same pre ok post crossing)
  have boundB := Run.gatedOutsideRise_le_charged_B window twoSlots seed genesis bands caps
    activation toB (Nat.le_refl _) lookahead apart wfB held delay delays fromGenesis branchB
    wfCounted (toSplit.append runB) U TB IB
    (fun pre ok post crossing => endsB start same pre ok post crossing)
  have departedA := Run.crossSum_le_departed genesis delay shared toFin toSplit same
    (toSplit.append runA) (Nat.le_succ _) _ TA IA _ boundA
  have departedB := Run.crossSum_le_departed genesis delay shared toFin toSplit same
    (toSplit.append runB) near _ TB IB _ boundB
  have noEnds : ∀ f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ,
      toSplit.crossSum f = 0 := fun f => toSplit.crossSum_eq_zero_of_same_epoch same.symm f
  simp only [Run.crossSum_append, noEnds, Nat.zero_add] at departedA departedB
  simp only [← Nat.cast_sum]
  rw [Run.endAmount_eq_crossSum, Run.endAmount_eq_crossSum]
  unfold pinDepartedRise
  zify at departedA departedB inflowA inflowB
  push_cast
  linarith

section Execution

variable {fork : Fork} {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **`PinDeepBalanceDriftWithin`, charged for keys slashed after proposing in an end's epoch.**

Its conclusion names two branch runs, from the split to the call and to the counted state.

It also names the run from `b`, the start of the split's epoch, to the split.

`b` carries its boundary facts (`PinEpochStart`), from `boundary_crossing_of_run` at the split.

It adds `3 + 6` times their `Run.slashedProposerCharge`, the form (ii) of task 350.

The charge is `0` when no key is newly slashed in any end's epoch, the capped row's premise.

It stays observed, not priced: a priced bound would also need a bound on the whistleblower share.

The headlines read `PinDeepBalanceDriftWithin` until the owners choose how they take the charge. -/
def PinDeepBalanceDriftWithinCharged (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    ∀ (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    4 < pinDepth pulled fin → pinDepth pulled fin ≤ pinDeepLimit preset →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA →
    PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB →
    -- The counted branch's bookings after the split, outside the cohort, at their booked prices.
    ∀ (postB : Finset ValidatorIndex) (bookedB : ValidatorIndex → ℕ), postB ⊆ departedB →
    (∀ v ∈ postB, pinCohortMember pulled fin v.toNat = false) →
    PinPostBooked config checks toCounted postB bookedB →
    -- The branch runs whose ends the slashed-proposer charge reads, from `b`, the epoch's start.
    ∃ (b : BeaconState preset fork) (toSplit : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
      (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
      PinEpochStart (config := config) (checks := checks) g b ∧
        getCurrentEpoch b = getCurrentEpoch split ∧
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq +
          -- Repricing those bookings to the split's prices, at the counted branch's weight `5`.
          5 * (stake (pinPrice split pulled fin) postB - stake bookedB postB) : ℕ) : ℤ) +
        pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters +
          pinTurnover pulled pq + pinDeepAllowance config pulled anc fin : ℕ) : ℤ) +
        (3 + 6) * (((toSplit.append runA).slashedProposerCharge +
          (toSplit.append runB).slashedProposerCharge : ℕ) : ℤ)

end Execution

end EthLib.Consensus.Models.Network
