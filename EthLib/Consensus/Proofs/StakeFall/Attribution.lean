module

public import EthLib.Consensus.Proofs.StakeFall.Floor
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Ledger
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt

/-!
# Proofs: from PQ, every fall in active stake is booked churn, a penalty, a rise or rounding

One step is one epoch: a run from the first state `R` of an epoch to a state `y` of the next.

The active stake is the effective balance of the validators active at the state's epoch
(`get_total_active_stake`), not the attesting set, whose orbit is drawn anew each epoch.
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

/-- PQ `get_total_active_stake`: the effective balance of the validators active at the epoch. -/
def activeStake (s : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range s.state.validators.data.size, if activeAt s i then effectiveAt s i else 0

/-- From PQ, a validator active at a later state exits after that state's epoch.

So at every earlier state of the run, its exit is after the later state's epoch. -/
theorem exit_after {s y : ForkedBeaconState preset} (run : Run config checks s y)
    (pq : .pq ≤ s.fork) {i : Nat}
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    {w : Validator} (found : s.state.validators.data[i]? = some w) :
    getCurrentEpoch y.state < w.exitEpoch := by
  obtain ⟨later, laterFound, life⟩ := (run.registryLifecycle_of_pq pq).validators i w found
  have after := stays later laterFound
  by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
  · rw [far]
    refine UInt64.lt_of_lt_of_le after (UInt64.le_iff_toNat_le.mpr ?_)
    have bound := later.exitEpoch.toNat_lt
    change _ ≤ 18446744073709551615
    omega
  · rw [← life.exitEpoch far]
    exact after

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

/-- From PQ, within one epoch, the floor of a validator falls only by what the steps charge.

The floor is the smaller of its balance and its effective balance at the epoch's start `R`.

It must exit after the epoch of a later state `y`, whose registry is within its limit. -/
theorem epoch_floor {g R z y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (within : y.state.RegistryWithinLimit)
    {i : Nat} (inside : i < R.state.validators.data.size)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    min (actualBalanceAt R i) (effectiveAt R i) ≤ actualBalanceAt z i + charged i events := by
  refine Run.induction_of_same_epoch (x := R)
    (motive := fun z pre => getCurrentEpoch z.state = getCurrentEpoch R.state →
      ∀ (after : Run config checks z y) events,
        pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events →
        min (actualBalanceAt R i) (effectiveAt R i) ≤ actualBalanceAt z i + charged i events)
    ?_ ?_ ?_ pre same same after events replayed
  · intro _ _ events replayed
    cases replayed
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  · intro f s t engine signed due ok pre prior epochT after events replayed
    have fork : .pq ≤ f := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) fork
    have rest : Run config checks ⟨f, s⟩ y :=
      (Run.nil.snoc (.block engine signed due ok)).append after
    have reach : Run config checks g ⟨f, s⟩ := history.append pre
    have holds := reach.invariant genesis.invariant
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have epochS : getCurrentEpoch s = getCurrentEpoch R.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, processBlock_slot processed]
    -- The events of the run so far, then those of the block.
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    rw [ite_eq_left (by rw [epochS]; omega)] at last
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have blockReplay := Step.balanceEvents_block_gloas gloas addedOk
    have floor := prior (epochS.trans rfl) rest earlier earlierOk
    -- The validator, its effective balance at the epoch's start, and its exit after the epoch.
    have grows := registryGrows_of_chainSteps pre.chainSteps
    obtain ⟨val, found⟩ : ∃ val, s.validators.data[i]? = some val :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside grows)⟩
    have kept := pre.effectiveKept_of_same_epoch epochS i inside
    have effVal : val.effectiveBalance.toNat = effectiveAt R i := by
      simpa [effectiveAt, found] using kept
    have capped : val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f val := by
      have bound := reach.effectiveBalance_le_capBoundAt genesis caps val
        (Array.mem_of_getElem? found)
      rwa [capBoundAt_eq_withdrawalMaxEffectiveBalance] at bound
    have epochY := currentEpoch_le_of_chainSteps rest.chainSteps
    have exitVal := exit_after rest fork stays found
    have later : getCurrentEpoch s < val.withdrawableEpoch :=
      UInt64.lt_of_lt_of_le (UInt64.lt_of_le_of_lt epochY exitVal)
        (holds.exitsOrdered val (Array.mem_of_getElem? found))
    -- The block reads the validator at its index, which fits 64 bits.
    have small : (UInt64.ofNat i).toNat = i :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le inside grows)
        holds.registryIndexable)
    have exiting : ∀ w, blockRun.result.validators.data[(UInt64.ofNat i).toNat]? = some w →
        getCurrentEpoch s < w.exitEpoch := by
      intro w read
      rw [small] at read
      have afterFork : .pq ≤ (⟨f, blockRun.result⟩ : ForkedBeaconState preset).fork := fork
      exact UInt64.lt_of_le_of_lt epochY (exit_after after afterFork stays read)
    have blockWithin : blockRun.result.RegistryWithinLimit :=
      Nat.le_trans (registryGrows_of_chainSteps after.chainSteps) within
    have foundV : s.validators.data[(UInt64.ofNat i).toNat]? = some val := by
      rw [small]; exact found
    have block := block_floor fork caps blockWithin holds.exitsOrdered processed blockReplay
      foundV later capped exiting
    rw [small] at block
    rw [charged_append]
    change min (actualBalanceAt ⟨f, s⟩ i) val.effectiveBalance.toNat ≤
      actualBalanceAt ⟨f, blockRun.result⟩ i + charged i added at block
    rw [effVal] at block
    have keepMin : min (actualBalanceAt R i) (effectiveAt R i) ≤
        min (actualBalanceAt ⟨f, s⟩ i) (effectiveAt R i) + charged i earlier := by
      have := Nat.min_le_right (actualBalanceAt R i) (effectiveAt R i)
      omega
    omega
  · intro middle last cached next pre ok lastEq cachedOk epochNext prior epochLast after events
      replayed
    have fork : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epochMiddle : getCurrentEpoch middle.state = getCurrentEpoch R.state := by
      rw [← epochLast, lastEq]; exact epochNext.symm
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, rest⟩ := replayed
    rw [ite_eq_left (by rw [epochMiddle]; omega)] at rest
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have floor := prior epochMiddle ((Run.nil.snoc (.slot ok)).append after) earlier earlierOk
    -- The slot does not end the epoch, so it records only upgrades, which charge nothing.
    obtain ⟨advanced, cached', crossings, advanceOk, upgraded, cachedOk', crossingOk, cases⟩ :=
      Step.balanceEvents_slot_any_fork ok addedOk
    have lastIs := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) fork upgraded
    rcases cases with ⟨_, crossed⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, nextSlot, sum, slotEq,
        boundary, _⟩
    · rw [crossed]
      have free : charged i crossings = 0 := charged_eq_zero fun e member => by
        have crossed := upgradeBalanceReplay_crossing crossingOk e member
        simp [crossed]
      have balance : actualBalanceAt last i = actualBalanceAt middle i := by
        rw [lastEq]
        obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
        rfl
      rw [charged_append, free, balance]
      omega
    · exfalso
      have epochs := congrArg UInt64.toNat (epochLast.trans epochMiddle.symm)
      rw [lastIs] at epochs
      simp only [getCurrentEpoch_toNat, slotEq] at epochs
      exact not_boundary_of_same_epoch sum boundary epochs

end EthLib.Consensus.StakeFall
