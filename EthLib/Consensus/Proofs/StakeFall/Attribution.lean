module

public import EthLib.Consensus.Proofs.StakeFall.Floor
public import EthLib.Consensus.Proofs.Transition.LateRegistrants
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Ledger
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.RegistryKept

/-!
# Proofs: from PQ, every fall in active stake is booked churn, a penalty, a rise or rounding

One step is one epoch: a run from the first state `R` of an epoch to a state `y` of the next.

`activeStakeSum` is the raw sum of the effective balances of the validators active at the epoch.

`activeStake` floors it at one increment, as `get_total_active_stake` does.

Neither reads the attesting set, whose orbit is drawn anew each epoch.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The penalties that recorded passes take from position `i`. -/
def penalties (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map (penaltyFall i)).sum

/-- What recorded passes pay position `i` from the queue of partial withdrawals. -/
def partials (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map (partialPaid i)).sum

theorem charged_eq (i : Nat) (events : List (BalanceEvent preset)) :
    charged i events = penalties i events + partials i events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [charged, penalties, partials, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Whether position `i` holds a validator active at the state's epoch. -/
def activeAt (s : ForkedBeaconState preset) (i : Nat) : Bool :=
  (s.state.validators.data[i]?).any fun v => isActiveValidator v (getCurrentEpoch s.state)

/-- The raw sum of the effective balances of the validators active at the state's epoch.

PQ `get_total_active_stake` floors this sum at one increment, as `activeStake` does. -/
def activeStakeSum (s : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range s.state.validators.data.size, if activeAt s i then effectiveAt s i else 0

/-- From PQ, a validator active at a later state exits after that state's epoch.

So at every earlier state of the run, its exit is after the later state's epoch. -/
theorem exit_after {s y : ForkedBeaconState preset} (run : Run config checks s y)
    (pq : .pq ≤ s.fork) {i : Nat}
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    {w : Validator} (found : s.state.validators.data[i]? = some w) :
    getCurrentEpoch y.state < w.exitEpoch := by
  obtain ⟨later, laterFound, life⟩ :=
    (run.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators i w found
  have after := stays later laterFound
  by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
  · rw [far]
    refine UInt64.lt_of_lt_of_le after (UInt64.le_iff_toNat_le.mpr ?_)
    have bound := later.exitEpoch.toNat_lt
    change _ ≤ 18446744073709551615
    omega
  · rw [← life.exitEpoch far]
    exact after

/-- From PQ, a validator that cannot withdraw in full at a later state could not at any earlier one.

If it is slashed at the later state, it also exits after that state's epoch, at every earlier one.

The withdrawable epoch of an assigned exit rises only for a slashed validator. -/
theorem unwithdrawn_after {s y : ForkedBeaconState preset} (run : Run config checks s y)
    (pq : .pq ≤ s.fork) (ordered : ExitsOrdered s.state) {i : Nat}
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch))
    {w : Validator} (found : s.state.validators.data[i]? = some w) :
    getCurrentEpoch y.state < w.withdrawableEpoch ∧
      (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch) := by
  have kept := run.registryKept_of_sides (.inr (Nat.le_trans (by decide) pq))
  obtain ⟨later, laterFound, life⟩ := kept.life.validators i w found
  obtain ⟨wdY, exitY⟩ := unwithdrawn later laterFound
  have order := ordered w (Array.mem_of_getElem? found)
  -- Every epoch is at most the far future.
  have farLe : ∀ e : Epoch, getCurrentEpoch y.state < e → getCurrentEpoch y.state <
      FAR_FUTURE_EPOCH := fun e lt => UInt64.lt_of_lt_of_le lt (UInt64.le_iff_toNat_le.mpr (by
        have bound := e.toNat_lt
        change _ ≤ 18446744073709551615
        omega))
  by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
  · -- An unassigned exit: both epochs are at the far future.
    have exitFar : getCurrentEpoch y.state < w.exitEpoch := by
      rw [far]; exact farLe _ wdY
    exact ⟨UInt64.lt_of_lt_of_le exitFar order, fun _ => exitFar⟩
  · have exitSame := life.exitEpoch far
    -- A slash at `s` persists to `y`, where the record exits after the epoch.
    have exitOfSlashed : w.slashed = true → getCurrentEpoch y.state < w.exitEpoch := fun flag => by
      obtain ⟨w', read', marked⟩ := kept.slashed i w found flag
      rw [laterFound, Option.some.injEq] at read'
      subst read'
      rw [← exitSame]; exact exitY marked
    refine ⟨?_, exitOfSlashed⟩
    obtain ⟨-, moved⟩ := kept.withdrawable i w later found laterFound far
    rcases moved with slashed | same
    · -- Only a slashing raises the withdrawable epoch; the record then exits after the epoch.
      have exitLater := exitY slashed
      rw [exitSame] at exitLater
      exact UInt64.lt_of_lt_of_le exitLater order
    · rw [← same]; exact wdY

/-- A slot that ends an epoch starts the next one, so its epoch is not the one before. -/
theorem not_boundary_of_same_epoch {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (boundary : next % preset.SLOTS_PER_EPOCH = 0)
    (same : next.toNat / preset.SLOTS_PER_EPOCH.toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat) :
    False := by
  have modulo := congrArg UInt64.toNat boundary
  rw [UInt64.toNat_mod] at modulo
  change next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 at modulo
  by_cases zero : preset.SLOTS_PER_EPOCH.toNat = 0
  · rw [zero, Nat.mod_zero] at modulo
    omega
  · rw [sum] at modulo same
    have step := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero modulo)
    omega

/-- A slot that ends an epoch starts the next one. -/
theorem next_of_boundary {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (boundary : next % preset.SLOTS_PER_EPOCH = 0) :
    next.toNat / preset.SLOTS_PER_EPOCH.toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
  have modulo := congrArg UInt64.toNat boundary
  rw [UInt64.toNat_mod] at modulo
  change next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 at modulo
  by_cases zero : preset.SLOTS_PER_EPOCH.toNat = 0
  · rw [zero, Nat.mod_zero] at modulo
    omega
  · rw [sum] at modulo ⊢
    exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero modulo)

/-- `run_floor` for a validator that cannot withdraw in full at `y`, exited or not.

If it is slashed at `y`, it must also exit after the epoch of `y`.

No late registration may be able to take its whole balance (`Unclaimable`). -/
theorem run_floor_of_withdrawable {g R z y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R`, then to `z`, then to `y`.
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    -- The state `R` is at Izar or later, and the registry of `y` is within its limit.
    (pq : .pq ≤ R.fork) (_caps : CapOrder preset) (within : y.state.RegistryWithinLimit)
    -- The position `i` is in the registry of `R`.
    {i : Nat} (inside : i < R.state.validators.data.size)
    -- At `y` the validator at `i` cannot withdraw yet, and if it is slashed it has not exited yet.
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch))
    -- No late registration can take the balance of the validator at `i` of `R`.
    (underived : ∀ v, R.state.validators.data[i]? = some v → Unclaimable v)
    -- The floor `L` is at most the cap at `i` at `R`.
    {L : Nat} (limit : L ≤ capAt R i) {high : Nat}
    -- The current epoch of `z` is at most `high + 1`.
    (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The run from `R` to `z` replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : pre.balanceEvents high = .ok events) :
    -- The balance at `i` at `R`, up to `L`, is at most that at `z` up to its cap, plus the charges.
    min (actualBalanceAt R i) L ≤ min (actualBalanceAt z i) (capAt z i) + charged i events := by
  induction pre generalizing events with
  | nil =>
    cases replayed
    rw [charged_nil]
    omega
  | @snoc m x pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epochMX := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    -- The events of the run so far, then those of the step.
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    rw [ite_eq_left (by omega)] at last
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have floor := ih ((Run.nil.snoc step).append after) (by omega) earlierOk
    rw [charged_append]
    -- Each step starts at the current floor, even if an earlier block lowered the maximum.
    have reach : Run config checks g m := history.append pre
    have holds := reach.invariant genesis.invariant
    have grows := registryGrows_of_chainSteps pre.chainSteps
    obtain ⟨val, found⟩ : ∃ val, m.state.validators.data[i]? = some val :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside grows)⟩
    have limitM : capAt m i ≤ (maxEffectiveBalanceAtFork preset m.fork val).toNat := by
      simp [capAt, found]
    have unwVal := unwithdrawn_after ((Run.nil.snoc step).append after) forkM holds.exitsOrdered
      unwithdrawn found
    cases step with
    | block engine signed due ok =>
      rename_i f s t
      have fork : .pq ≤ f := forkM
      have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) fork
      have epochY := currentEpoch_le_of_chainSteps
        ((Run.nil.snoc (.block engine signed due ok)).append after).chainSteps
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      have blockReplay := Step.balanceEvents_block_gloas gloas addedOk
      have later : getCurrentEpoch s < val.withdrawableEpoch :=
        UInt64.lt_of_le_of_lt epochY unwVal.1
      -- The block reads the validator at its index, which fits 64 bits.
      have small : (UInt64.ofNat i).toNat = i :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le inside grows)
          holds.registryIndexable)
      have unwithdrawnT : ∀ w, blockRun.result.validators.data[(UInt64.ofNat i).toNat]? = some w →
          getCurrentEpoch s < w.withdrawableEpoch ∧
            (w.slashed = true → getCurrentEpoch s < w.exitEpoch) := by
        intro w read
        rw [small] at read
        have afterFork : .pq ≤ (⟨f, blockRun.result⟩ : ForkedBeaconState preset).fork := fork
        have orderedT :=
          ((reach.snoc (.block engine signed due ok)).invariant genesis.invariant).exitsOrdered
        obtain ⟨wd, ex⟩ := unwithdrawn_after after afterFork orderedT unwithdrawn read
        exact ⟨UInt64.lt_of_le_of_lt epochY wd, fun flag => UInt64.lt_of_le_of_lt epochY (ex flag)⟩
      have blockWithin : blockRun.result.RegistryWithinLimit :=
        Nat.le_trans (registryGrows_of_chainSteps after.chainSteps) within
      have foundV : s.validators.data[(UInt64.ofNat i).toNat]? = some val := by
        rw [small]; exact found
      -- No late registration can take the validator at `R`, so none can take it later.
      obtain ⟨start, atStart⟩ : ∃ start, R.state.validators.data[i]? = some start :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      have unnamed := ((underived start atStart).of_run pre (Nat.le_trans (by decide) pq) atStart
        found).unnamed (signed.message.body.parentExecutionRequests gloas)
      have block := block_floor_of_withdrawable fork blockWithin holds.exitsOrdered processed
        blockReplay foundV later (capAt ⟨f, s⟩ i) limitM unwithdrawnT unnamed
      rw [small] at block
      change min (actualBalanceAt ⟨f, s⟩ i) (capAt ⟨f, s⟩ i) ≤
        min (actualBalanceAt ⟨f, blockRun.result⟩ i) (capAt ⟨f, blockRun.result⟩ i) +
          charged i added at block
      omega
    | slot ok =>
      have capLe := slot_cap_le forkM ok i
      obtain ⟨advanced, cached, crossings, advanceOk, upgraded, cachedOk, crossingOk, cases⟩ :=
        Step.balanceEvents_slot_any_fork ok addedOk
      have lastIs := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) forkM upgraded
      subst lastIs
      rcases cases with ⟨same, crossed⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, nextSlot, sum,
          slotEq, boundary, _⟩
      · -- A slot inside an epoch keeps the balances and records no charge.
        rw [crossed]
        have free : charged i crossings = 0 := charged_eq_zero fun e member => by
          have crossed := upgradeBalanceReplay_crossing crossingOk e member
          simp [crossed]
        have balance : actualBalanceAt ⟨m.fork, advanced⟩ i = actualBalanceAt m i := by
          obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
          simp only [actualBalanceAt, same]
        rw [free, balance]
        omega
      · -- The slot that ends an epoch keeps the floor up to its charges.
        have nextEpoch :
            (getCurrentEpoch advanced).toNat = (getCurrentEpoch m.state).toNat + 1 := by
          simp only [getCurrentEpoch_toNat, slotEq]
          exact next_of_boundary sum boundary
        have holdsX := (reach.snoc (.slot ok)).invariant genesis.invariant
        have unwX : ∀ w, advanced.validators.data[i]? = some w →
            getCurrentEpoch advanced < w.withdrawableEpoch := fun w read =>
          UInt64.lt_of_le_of_lt (currentEpoch_le_of_chainSteps after.chainSteps)
            (unwithdrawn_after after forkM holdsX.exitsOrdered unwithdrawn read).1
        have step := boundary_floor_of_withdrawable ok forkM nextEpoch addedOk
          holdsX.exitsOrdered holdsX.balancesMatch found unwX
        omega

/-- From PQ, along a run, the floor of a validator falls only by what the steps charge.

The floor is the smaller of its balance at the run's start `R` and an amount `L` within its cap.

The run may cross any number of epochs; its events must cover every step.

It must exit after the epoch of a later state `y`, whose registry is within its limit.

The sweep pays only above the maximum, which stays along the run.

At `R` every unslashed holder of a derived key has exited.

So no late registration takes this balance. -/
theorem run_floor {g R z y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R`, then to `z`, then to `y`.
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    -- The state `R` is at Izar or later, the preset orders its caps, and the registry of `y` fits.
    (pq : .pq ≤ R.fork) (caps : CapOrder preset) (within : y.state.RegistryWithinLimit)
    -- The position `i` is in the registry of `R`.
    {i : Nat} (inside : i < R.state.validators.data.size)
    -- At `y` the validator at `i` has not exited yet.
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    -- At `R` each unslashed holder of a derived key has exited.
    (derivedExited : DerivedKeysExited R.state)
    -- The floor `L` is at most the cap at `i` at `R`.
    {L : Nat} (limit : L ≤ capAt R i) {high : Nat}
    -- The current epoch of `z` is at most `high + 1`.
    (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The run from `R` to `z` replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : pre.balanceEvents high = .ok events) :
    -- The balance at `i` at `R`, up to `L`, is at most that at `z` up to its cap, plus the charges.
    min (actualBalanceAt R i) L ≤ min (actualBalanceAt z i) (capAt z i) + charged i events := by
  have orderedY := ((history.append (pre.append after)).invariant genesis.invariant).exitsOrdered
  exact run_floor_of_withdrawable genesis history pre after pq caps within inside
    (fun w read => ⟨UInt64.lt_of_lt_of_le (stays w read)
      (orderedY w (Array.mem_of_getElem? read)), fun _ => stays w read⟩)
    (fun v found => derivedExited.unclaimable found (UInt64.lt_of_le_of_lt
      (currentEpoch_le_of_chainSteps (pre.append after).chainSteps)
      (exit_after (pre.append after) pq stays found)))
    limit cover replayed

/-- At the first state of an epoch entered by a PQ slot, effective balances are within their bands.
-/
theorem hysteresis_of_pq_boundary {m R : ForkedBeaconState preset}
    (entry : advanceSlotAcross config checks m = .ok R) (pq : .pq ≤ m.fork)
    (bands : preset.IncrementWithinUpwardBand)
    (crossing : getCurrentEpoch m.state < getCurrentEpoch R.state) : Hysteresis R.state := by
  obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp entry
  have same := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pq upgraded
  refine hysteresis_of_crossing_slot entry bands (.inl ?_) (UInt64.lt_iff_toNat_lt.mp crossing)
  rw [same]
  exact Nat.le_refl _

/-- From PQ, over one epoch, a validator that stays active loses little effective balance.

The epoch runs from its first state `R` to a state `y` of the next epoch.

At `R` effective balances are within their bands; at `y` the registry is within its limit.

The recorded passes charge penalties and partial withdrawals. The opening pays the sweep excess.

It falls by at most two more amounts: the downward band, and one increment less one Gwei.

The last two are the residual of rounding and hysteresis.

At `R` every holder of a derived key has exited, as `run_floor` asks. -/
theorem stayer_fall {g R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R` and on to `y`.
    (history : Run config checks g R) (seg : Run config checks R y)
    -- The state `R` is at Izar or later, the preset orders its caps, and the increment fits.
    (pq : .pq ≤ R.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The state `R` is within the bands, and each unslashed holder of a derived key has exited.
    (hysteresis : Hysteresis R.state) (derivedExited : DerivedKeysExited R.state)
    -- The state `y` is one epoch past `R`.
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch R.state).toNat = .ok events)
    -- The position `i` is in the registry of `R`.
    {i : Nat} (inside : i < R.state.validators.data.size)
    -- At `y` the validator at `i` has not exited yet.
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
    -- The effective balance at `i` falls from `R` to `y` by at most the charges below.
    effectiveAt R i ≤ effectiveAt y i +
      -- They are its charges, its sweep excess at `R`, the downward band and an increment less one.
      (charged i events + openingSweepExcessAt R i + preset.downwardBand +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1)) := by
  obtain ⟨z, n, pre, ok, rest, split, zEpoch, nEpoch⟩ :=
    seg.cross_split (getCurrentEpoch R.state).toNat (Nat.le_refl _) (by omega)
  subst split
  -- The events of the epoch, of its last slot, and of the next epoch up to `y`.
  have high := (getCurrentEpoch R.state).toNat
  obtain ⟨preEvents, preOk⟩ := pre.balanceEvents_ok_any_fork (getCurrentEpoch R.state).toNat
  obtain ⟨slotEvents, slotOk⟩ := (Step.slot ok : Step config checks z n).balanceEvents_ok_any_fork
  obtain ⟨restEvents, restOk⟩ := rest.balanceEvents_ok_any_fork (getCurrentEpoch R.state).toNat
  have firstOk : (pre.snoc (.slot ok)).balanceEvents (getCurrentEpoch R.state).toNat =
      .ok (preEvents ++ slotEvents) := by
    simp only [Run.balanceEvents, preOk, zEpoch, bind, Except.bind, slotOk, pure, Except.pure]
    simp
  have joined := Apriori.Internal.balanceEvents_append (pre.snoc (.slot ok)) rest _ firstOk restOk
  have eventsEq := Except.ok.inj (replayed.symm.trans joined)
  subst eventsEq
  rw [charged_append, charged_append]
  -- The validator at the start, within its band.
  have reachR := history.invariant genesis.invariant
  obtain ⟨vR, foundR⟩ : ∃ v, R.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨bR, ownedR⟩ : ∃ b, R.state.balances.data[i]? = some b := by
    refine ⟨_, Array.getElem?_eq_getElem ?_⟩
    have matched := reachR.balancesMatch
    unfold BalancesMatch at matched
    omega
  have band := hysteresis.down i vR bR foundR ownedR
  have effR : effectiveAt R i = vR.effectiveBalance.toNat := by simp [effectiveAt, foundR]
  have balR : actualBalanceAt R i = bR.toNat := by simp [actualBalanceAt, ownedR]
  -- Inside the epoch, the floor falls by the charges of its steps.
  have zSame : getCurrentEpoch z.state = getCurrentEpoch R.state := UInt64.toNat_inj.mp zEpoch
  have opening := opening_floor (s := R) (i := i) (d := preset.downwardBand)
    (Nat.le_trans (by decide) pq) (by rw [effR, balR]; exact band)
  have floor := run_floor genesis history pre ((Run.nil.snoc (.slot ok)).append rest) pq caps
    within inside stays derivedExited (Nat.le_refl _) (by omega) preOk
  -- The last slot of the epoch lowers the effective balance by its charges and the rounding.
  have reachZ := history.append pre
  have forkZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have reachN : Run config checks g n := reachZ.snoc (.slot ok)
  have holdsN := reachN.invariant genesis.invariant
  obtain ⟨old, foundZ⟩ : ∃ v, z.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem
      (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))⟩
  have keptZ := pre.effectiveKept_of_same_epoch zSame i inside
  have effOld : old.effectiveBalance.toNat = effectiveAt R i := by
    simpa [effectiveAt, foundZ] using keptZ
  have forkN : .pq ≤ n.fork := Nat.le_trans forkZ (Step.slot ok).chainStep.fork_le
  have epochNY := currentEpoch_le_of_chainSteps rest.chainSteps
  have staysN : ∀ w, n.state.validators.data[i]? = some w →
      getCurrentEpoch n.state < w.exitEpoch := fun w read =>
    UInt64.lt_of_le_of_lt epochNY (exit_after rest forkN stays read)
  have boundary := boundary_fall ok forkZ bands (by omega) slotOk
    holdsN.exitsOrdered holdsN.balancesMatch foundZ staysN
  -- The next epoch keeps the effective balance up to `y`.
  have nSame : getCurrentEpoch y.state = getCurrentEpoch n.state :=
    UInt64.toNat_inj.mp (by omega)
  have keptY := rest.effectiveKept_of_same_epoch nSame i
    (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps
      (pre.snoc (Step.slot ok : Step config checks z n)).chainSteps))
  rw [effOld] at boundary
  rw [keptY]
  change effectiveAt R i ≤ effectiveAt n i + _
  omega

/-- The validators active at `R` and no longer active at `y`: they leave the active set. -/
def leavers (R y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range R.state.validators.data.size).filter fun i => activeAt R i ∧ ¬ activeAt y i

/-- The validators active at both `R` and `y`. -/
def stayers (R y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range R.state.validators.data.size).filter fun i => activeAt R i ∧ activeAt y i

/-- The validators active at both `R` and `y` whose effective balance falls between them. -/
def fallers (R y : ForkedBeaconState preset) : Finset Nat :=
  (stayers R y).filter fun i => effectiveAt y i < effectiveAt R i

/-- The price a run books for the exit of position `i`.

It is the effective balance at the input of the step that assigns its exit.

That is what `initiate_validator_exit` and `initiate_validator_consolidation` pass to the churn.

An exit the run does not assign, one already assigned at its first state `x`, is priced at `x`. -/
noncomputable def bookedPrice {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (i : Nat) : Nat :=
  match (Classical.choice (Apriori.Internal.Stop.exists run i)).charge with
  | some c => c.amount
  | none => effectiveAt x i

/-- A run books the exit of position `i` at its price, or books none and prices it at its start.

A booking is a departure charge of the run, whose epoch is the exit at the run's end.

That needs each charge of `i` to end at its epoch (`exact`).

It holds from PQ (`Run.chargesExact_of_noCrossing`).

Across the upgrade it holds for a validator active at a PQ state (`Run.chargesExact_of_active`).

So an exit booked before the upgrade is priced exactly for such a validator. -/
theorem bookedPrice_spec {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (i : Nat) (exact : run.ChargesExact i) :
    (∃ c ∈ run.departureCharges, c.index = i ∧ c.amount = bookedPrice run i ∧
      ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch.toNat = c.epoch) ∨
    ((∀ c ∈ run.departureCharges, c.index ≠ i) ∧ bookedPrice run i = effectiveAt x i) := by
  unfold bookedPrice
  generalize Classical.choice (Apriori.Internal.Stop.exists run i) = stop
  have selected := stop.selected
  cases chosen : stop.charge with
  | none =>
    rw [chosen] at selected
    exact .inr ⟨selected.2, rfl⟩
  | some c =>
    rw [chosen] at selected
    exact .inl ⟨c, selected.1, selected.2.1, rfl, stop.charge_endpoint chosen exact⟩

/-- A run with no booking for a validator assigns no exit to it, at every fork.

So a validator of the run's first state with an exit at its end had that exit assigned there. -/
theorem exit_assigned_of_unbooked {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {i : Nat} (unbooked : ∀ c ∈ run.departureCharges, c.index ≠ i)
    {v w : Validator} (initial : x.state.validators.data[i]? = some v)
    (final : y.state.validators.data[i]? = some w) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  induction run generalizing w with
  | nil =>
    rw [initial, Option.some.injEq] at final
    subst final
    exact assigned
  | @snoc middle last pre step ih =>
    intro unset
    obtain ⟨u, atMiddle, -⟩ := pre.registryLifecycleTo.validators i v initial
    have earlier : ∀ c ∈ pre.departureCharges, c.index ≠ i := fun c member =>
      unbooked c (List.mem_append_left _ member)
    by_cases middleUnset : u.exitEpoch = FAR_FUTURE_EPOCH
    · -- The last step assigns the exit, so it books it.
      apply unbooked ⟨i, w.exitEpoch.toNat, u.effectiveBalance.toNat⟩
        (List.mem_append_right _ ?_) rfl
      refine List.mem_filterMap.mpr ⟨(u, i), ?_, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]
        exact atMiddle
      · simp [final, middleUnset, assigned]
    · exact ih earlier atMiddle middleUnset unset

/-- A validator that leaves the active set over one epoch exits by the end of it. -/
theorem leaver_exit {R y : ForkedBeaconState preset} (run : Run config checks R y)
    (pq : .pq ≤ R.fork) {i : Nat} (leaves : i ∈ leavers R y) :
    ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch ≤ getCurrentEpoch y.state := by
  obtain ⟨activeR, inactiveY⟩ := (Finset.mem_filter.mp leaves).2
  obtain ⟨v, foundR, isActive⟩ : ∃ v, R.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch R.state) = true := by
    unfold activeAt at activeR
    cases found : R.state.validators.data[i]? with
    | none => simp [found] at activeR
    | some v => exact ⟨v, rfl, by simpa [found] using activeR⟩
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
  obtain ⟨w, foundY, life⟩ :=
    (run.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators i v foundR
  have epochs := currentEpoch_le_of_chainSteps run.chainSteps
  have activationSet : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have first := UInt64.le_iff_toNat_le.mp isActive.1
    have second := UInt64.lt_iff_toNat_lt.mp isActive.2
    have bound := v.exitEpoch.toNat_lt
    have farValue : v.activationEpoch.toNat = 18446744073709551615 := by rw [far]; rfl
    omega
  have activation := life.activationEpoch activationSet
  have inactive : isActiveValidator w (getCurrentEpoch y.state) = false := by
    unfold activeAt at inactiveY
    simpa [foundY] using inactiveY
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactive
  rcases inactive with notYet | exited
  · exact absurd (activation ▸ UInt64.le_trans isActive.1 epochs) notYet
  · exact ⟨w, foundY, UInt64.not_lt.mp exited⟩

/-- Each leaver's bookings end at its exit, also on a run that starts before the upgrade to PQ.

A leaver is active at the PQ state `R`.

So the upgrade lowered none of its charged exits (`Run.chargesExact_of_active`).

A validator with a finalized self-registration can keep a future exit at the upgrade.

The charge for that booking still ends at its original exit epoch. -/
theorem bookedPrice_spec_of_leaver {x m R y : ForkedBeaconState preset}
    (tail : Run config checks x m)
    (entry : advanceSlotAcross config checks m = .ok R) (seg : Run config checks R y)
    (pq : .pq ≤ R.fork) {i : Nat} (leaves : i ∈ leavers R y) :
    (∃ c ∈ ((tail.snoc (.slot entry)).append seg).departureCharges, c.index = i ∧
      c.amount = bookedPrice ((tail.snoc (.slot entry)).append seg) i ∧
      ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch.toNat = c.epoch) ∨
    ((∀ c ∈ ((tail.snoc (.slot entry)).append seg).departureCharges, c.index ≠ i) ∧
      bookedPrice ((tail.snoc (.slot entry)).append seg) i = effectiveAt x i) := by
  have activeR := (Finset.mem_filter.mp leaves).2.1
  have active : ∃ u, R.state.validators.data[i]? = some u ∧
      isActiveValidator u (getCurrentEpoch R.state) = true := by
    unfold activeAt at activeR
    cases found : R.state.validators.data[i]? with
    | none => simp [found] at activeR
    | some u => exact ⟨u, rfl, by simpa [found] using activeR⟩
  exact bookedPrice_spec _ i
    ((tail.snoc (.slot entry)).chargesExact_of_active seg (Nat.le_trans (by decide) pq) active)

/-- From PQ, every fall in the raw sum of active effective stake over one epoch is attributed.

The epoch starts at `R`, which a PQ slot enters, and runs to a state `y` of the next epoch.

The run from the first state `x` to `y` books each exit (`bookedPrice`).

The state `x` may come before the upgrade to PQ: only `m`, the input of the entering slot, is PQ.

Each leaver's bookings then end at its exit (`bookedPrice_spec_of_leaver`).

On reachable states none of them comes before the upgrade.

The drop is at most the sum of six amounts:

- the price each validator that leaves the active set had its exit or consolidation booked at;
- its rise after booking: its effective balance at `R` above that price;
- the penalties the epoch's passes take from the validators that stay (`penalties`);
- what the queue of partial withdrawals pays them (`partials`), booked through the exit churn;
- the opening sweep excess of each stayer whose effective balance falls;
- the residual: the downward band and one increment less one Gwei per stayer that falls.

An exit already assigned at `x`, which the run does not book, is priced at `x`.

Its rise is then measured from `x` (`bookedPrice_spec`, `exit_assigned_of_unbooked`).

The registry at `y` must be within its limit (`RegistryWithinLimit`).

From Gloas the library takes that bound as a premise of the state, as `effectiveFall_le` does.

At `R` every holder of a derived key has exited (`DerivedKeysExited`).

So no late registration takes the balance of a stayer. -/
theorem activeStakeSum_fall_attributed {g x m R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and on to `m`.
    (history : Run config checks g x) (tail : Run config checks x m)
    -- Advancing `m` across one slot gives `R`, and a run goes from `R` to `y`.
    (entry : advanceSlotAcross config checks m = .ok R) (seg : Run config checks R y)
    -- The state `m` is at Izar or later, the preset orders its caps, and the increment fits.
    (pq : .pq ≤ m.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The slot from `m` to `R` starts a new epoch.
    (crossing : getCurrentEpoch m.state < getCurrentEpoch R.state)
    -- At `R` each unslashed holder of a derived key has exited.
    (derivedExited : DerivedKeysExited R.state)
    -- The state `y` is one epoch past `R`.
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    -- The active stake falls from `R` to `y` by at most the six terms below.
    activeStakeSum R ≤ activeStakeSum y +
      -- The booked prices of the leavers.
      (∑ i ∈ leavers R y, bookedPrice ((tail.snoc (.slot entry)).append seg) i) +
      -- The rest of the effective balance of each leaver above its booked price.
      (∑ i ∈ leavers R y,
        (effectiveAt R i - bookedPrice ((tail.snoc (.slot entry)).append seg) i)) +
      -- The penalties and the partial withdrawals of the stayers.
      (∑ i ∈ stayers R y, penalties i events) + (∑ i ∈ stayers R y, partials i events) +
      -- The sweep excess at `R` of the fallers.
      (∑ i ∈ fallers R y, openingSweepExcessAt R i) +
      -- The downward band and one increment less one, for each faller.
      (preset.downwardBand + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1)) *
        (fallers R y).card := by
  have forkM : .pq ≤ m.fork := pq
  have forkR : .pq ≤ R.fork := Nat.le_trans forkM (Step.slot entry).chainStep.fork_le
  have hysteresis := hysteresis_of_pq_boundary entry forkM bands crossing
  have historyR : Run config checks g R := (history.append tail).snoc (.slot entry)
  generalize bookedPrice ((tail.snoc (.slot entry)).append seg) = price
  generalize hK : preset.downwardBand + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) = K
  -- Position by position, each active validator at `R` leaves, or stays and is charged.
  have pointwise : ∀ i ∈ Finset.range R.state.validators.data.size,
      (if activeAt R i then effectiveAt R i else 0) ≤
        (if activeAt R i ∧ ¬ activeAt y i then price i else 0) +
        (if activeAt R i ∧ ¬ activeAt y i then effectiveAt R i - price i else 0) +
        (if activeAt R i ∧ activeAt y i then penalties i events else 0) +
        (if activeAt R i ∧ activeAt y i then partials i events else 0) +
        (if (activeAt R i ∧ activeAt y i) ∧ effectiveAt y i < effectiveAt R i then
          openingSweepExcessAt R i else 0) +
        (if (activeAt R i ∧ activeAt y i) ∧ effectiveAt y i < effectiveAt R i then K else 0) +
        (if activeAt R i ∧ activeAt y i then effectiveAt y i else 0) := by
    intro i inside
    by_cases activeR : activeAt R i
    · by_cases activeY : activeAt y i
      · have stays : ∀ w, y.state.validators.data[i]? = some w →
            getCurrentEpoch y.state < w.exitEpoch := by
          intro w found
          unfold activeAt at activeY
          simp only [found, Option.any_some, isActiveValidator, Bool.and_eq_true,
            decide_eq_true_eq] at activeY
          exact activeY.2
        have fall := stayer_fall genesis historyR seg forkR caps bands hysteresis derivedExited next
          within replayed (Finset.mem_range.mp inside) stays
        rw [charged_eq] at fall
        simp only [activeR, activeY, true_and, not_true_eq_false, and_false, ↓reduceIte]
        split <;> omega
      · simp [activeR, activeY]
        omega
    · simp [activeR]
  have summed := Finset.sum_le_sum pointwise
  simp only [Finset.sum_add_distrib] at summed
  simp only [← Finset.sum_filter] at summed
  -- The stayers' effective balances at `y` are within the active stake at `y`.
  have atY : ∑ i ∈ stayers R y, effectiveAt y i ≤ activeStakeSum y := by
    unfold activeStakeSum
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset (fun i member => ?_)
    have activeY := (Finset.mem_filter.mp member).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, activeY⟩
    unfold activeAt at activeY
    cases found : y.state.validators.data[i]? with
    | none => simp [found] at activeY
    | some w => exact (Array.getElem?_eq_some_iff.mp found).1
  have counted : ∑ i ∈ (Finset.range R.state.validators.data.size).filter
      (fun i => (activeAt R i ∧ activeAt y i) ∧ effectiveAt y i < effectiveAt R i), K =
      K * (fallers R y).card := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, fallers, stayers, Finset.filter_filter]
  rw [counted] at summed
  have lhs : activeStakeSum R = ∑ i ∈ (Finset.range R.state.validators.data.size).filter
      (fun i => activeAt R i = true), effectiveAt R i := by
    unfold activeStakeSum
    rw [Finset.sum_filter]
  rw [lhs]
  simp only [leavers, fallers, stayers, Finset.filter_filter] at atY summed ⊢
  omega

/-- The rise after booking of a leaver is at most the fork's largest cap less its price. -/
theorem rise_le_cap {g R : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (caps : CapOrder preset)
    (raised : .izar ≤ R.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (i price : Nat) :
    effectiveAt R i - price ≤ (capMaxAt preset R.fork).toNat - price := by
  have bound : effectiveAt R i ≤ (capMaxAt preset R.fork).toNat := by
    cases found : R.state.validators.data[i]? with
    | none => simp [effectiveAt, found]
    | some v =>
      simpa [effectiveAt, found] using UInt64.le_iff_toNat_le.mp
        (history.effectiveBalance_capped genesis caps raised v (Array.mem_of_getElem? found))
  omega

/-- PQ `get_total_active_stake`: the raw sum of active effective stake, at least one increment.

It reads `get_total_balance`, which floors the sum at `EFFECTIVE_BALANCE_INCREMENT`. -/
def activeStake (s : ForkedBeaconState preset) : Nat :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (activeStakeSum s)

/-- A successful read of `getTotalActiveStake` is `activeStake`. -/
theorem getTotalActiveStake_eq_activeStake {s : ForkedBeaconState preset} {total : Gwei}
    (ok : getTotalActiveStake s.state = .ok total) : total.toNat = activeStake s := by
  let positions := s.state.validators.data.toList.zipIdx.filterMap fun entry =>
    if isActiveValidator entry.1 (getCurrentEpoch s.state) then some entry.2 else none
  unfold getTotalActiveStake at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i ids idsOk
  have mapped : positions.mapM Uint64.ofNatChecked = .ok ids := by
    simp only [liftArith, Except.mapError] at idsOk
    split at idsOk
    · cases idsOk
    · rename_i read
      cases idsOk
      exact read
  obtain ⟨small, rfl⟩ := Uint64.mapM_ofNatChecked_eq_ok_iff.mp mapped
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp ok
  -- The marked positions are those of the active validators, so the marked sum is the raw sum.
  have marked : sumMarked s.state.validators.data
      (markIndices s.state.validators.data.size (positions.map Nat.toUInt64)) =
      activeStakeSum s := by
    rw [sumMarked_eq_sum, activeStakeSum, Finset.sum_eq_multiset_sum, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
    refine congrArg List.sum (List.map_congr_left fun j range => ?_)
    have lt := List.mem_range.mp range
    have read : s.state.validators.data[j]? = some s.state.validators.data[j] :=
      Array.getElem?_eq_getElem lt
    have listed : (positions.map Nat.toUInt64).any (·.toNat == j) =
        isActiveValidator s.state.validators.data[j] (getCurrentEpoch s.state) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨n, chosen, rfl⟩, same⟩
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small n chosen)] at same
        subst same
        obtain ⟨entry, inZip, picked⟩ := List.mem_filterMap.mp chosen
        split at picked
        · rename_i active
          rw [Option.some.injEq] at picked
          have at_ := List.mem_zipIdx_iff_getElem?.mp inZip
          rw [picked] at at_
          simp only [Array.getElem?_toList, read, Option.some.injEq] at at_
          rw [at_]
          exact active
        · cases picked
      · intro active
        have chosen : j ∈ positions := List.mem_filterMap.mpr
          ⟨(s.state.validators.data[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp [read]),
            by simp [active]⟩
        refine ⟨j.toUInt64, ⟨j, chosen, rfl⟩, ?_⟩
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small j chosen)]
    simp only [getElem?_markIndices, lt, ↓reduceIte, Option.getD_some, listed, read,
      Option.map_some, activeAt, effectiveAt, Option.any_some]
  rw [marked] at fits ⊢
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
  rfl

/-- The attribution read as PQ `get_total_active_stake`, floored at one increment at both ends.

The six terms are those of `activeStakeSum_fall_attributed`, and no positivity is assumed.

The premise on derived keys is also the one there. -/
theorem activeStake_fall_attributed {g x m R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and on to `m`.
    (history : Run config checks g x) (tail : Run config checks x m)
    -- Advancing `m` across one slot gives `R`, and a run goes from `R` to `y`.
    (entry : advanceSlotAcross config checks m = .ok R) (seg : Run config checks R y)
    -- The state `m` is at Izar or later, the preset orders its caps, and the increment fits.
    (pq : .pq ≤ m.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The slot from `m` to `R` starts a new epoch.
    (crossing : getCurrentEpoch m.state < getCurrentEpoch R.state)
    -- At `R` each unslashed holder of a derived key has exited.
    (derivedExited : DerivedKeysExited R.state)
    -- The state `y` is one epoch past `R`.
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    -- The active stake, floored at one increment, falls by at most the six terms below.
    activeStake R ≤ activeStake y +
      -- The booked prices of the leavers.
      (∑ i ∈ leavers R y, bookedPrice ((tail.snoc (.slot entry)).append seg) i) +
      -- The rest of the effective balance of each leaver above its booked price.
      (∑ i ∈ leavers R y,
        (effectiveAt R i - bookedPrice ((tail.snoc (.slot entry)).append seg) i)) +
      -- The penalties and the partial withdrawals of the stayers.
      (∑ i ∈ stayers R y, penalties i events) + (∑ i ∈ stayers R y, partials i events) +
      -- The sweep excess at `R` of the fallers.
      (∑ i ∈ fallers R y, openingSweepExcessAt R i) +
      -- The downward band and one increment less one, for each faller.
      (preset.downwardBand + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1)) *
        (fallers R y).card := by
  have raw := activeStakeSum_fall_attributed genesis history tail entry seg pq caps bands crossing
    derivedExited next within replayed
  unfold activeStake
  omega

/-! ## The residual is not one increment

These controls show that the per-validator update bound of `stayer_fall` is tight.

They evaluate the update itself; they are not a checked reachable run, nor an aggregate bound.

On mainnet, 64 ETH of effective balance over 63.75 ETH of balance is at the band's edge.

So the update keeps 64 ETH.

At 62.999999999 ETH the update lowers the effective balance to 62 ETH.

That fall is 2 ETH against 0.750000001 ETH of booked churn: a residual of 1.249999999 ETH.

It is the downward band and one increment, less one Gwei, and more than one increment.

A run reaches it with an old, active, unexited compounding validator at 64 ETH and 64 ETH.

It books two partial withdrawals in advance (`pq/beacon-chain.md:2751-2789` at b4a00e5ab).

Once mature, 63.75 ETH less 32 ETH leaves excess enough to pay each in full.

That is `electra/beacon-chain.md:1393-1405` at b4a00e5ab.

A mature 0.25 ETH partial is paid in the epoch before, and the update keeps 64 ETH.

A separately matured 0.750000001 ETH partial is paid in the measured epoch.

No other balance of that validator changes in either epoch.
-/

/-- At the edge of the downward band the update keeps 64 ETH. -/
theorem residual_witness_kept :
    updatedEffectiveBalance Preset.mainnet 2048000000000 63750000000 64000000000 =
      .ok 64000000000 := by
  rfl

/-- 0.750000001 ETH below the band's edge, the update lowers 64 ETH to 62 ETH. -/
theorem residual_witness_lowered :
    updatedEffectiveBalance Preset.mainnet 2048000000000 62999999999 64000000000 =
      .ok 62000000000 := by
  rfl

/-- The witness's residual is the downward band and one increment, less one Gwei.

It is more than one increment, so a residual of one increment per validator does not hold. -/
theorem residual_witness_exceeds_increment :
    64000000000 - 62000000000 - 750000001 =
      Preset.mainnet.downwardBand + (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) ∧
    Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 64000000000 - 62000000000 - 750000001 := by
  decide

/-- The mainnet figure of the residual per epoch, with no slashed validator outside the core.

At most the attesting set of the previous epoch, `CORE_SIZE + ORBIT_SIZE`, takes penalties.

At most `MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP` queued partial withdrawals are paid per block.

At 1.249999999 ETH each, that is 10,559.999991552 ETH. -/
theorem residualPerEpoch_mainnet :
    (Preset.mainnet.downwardBand + (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat - 1)) *
      (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat +
        Preset.mainnet.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          Preset.mainnet.SLOTS_PER_EPOCH.toNat) = 10559999991552 := by
  decide

end EthLib.Consensus.StakeFall
