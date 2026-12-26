module

public import EthLib.Consensus.Proofs.CoreDisplacement
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition

/-!
# Proofs: the core terms of the near window, read over the runs from a source

From PQ a source voter can leave a later attesting set with no exit.

PQ-FORK.md describes this in "Orbit redraw can charge the source's entire orbit stake".

`CoreDisplacement` bounds what one `update_core` removes, at the effective balances it reads.

The window weighs the omitted voters at the source.

So each removal carries to the source's weights at the cost of the effective-balance drift.

This file bounds the omissions of the windows `c .. c + 3` and `c .. c + 4` over the runs.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The validators active at the source's current epoch: `activeVoters`, by definition. -/
abbrev sourceVoters (source : BeaconState preset fork) : Finset ValidatorIndex :=
  (getActiveValidatorIndices source (getCurrentEpoch source)).toFinset

/-- The effective balance that `CoreDisplacement` reads is the one that the window reads. -/
theorem effectiveBalanceNat_eq_balanceAt (state : BeaconState preset fork)
    (index : ValidatorIndex) : effectiveBalanceNat state index = balanceAt state index.toNat := by
  unfold effectiveBalanceNat effectiveBalanceAt balanceAt getValidator
  cases state.validators.data[index.toNat]? <;> rfl

/-- The drift of a set is at most the drift of a set that holds it. -/
theorem balanceDrift_mono {fork' : Fork} (first : BeaconState preset fork)
    (second : BeaconState preset fork') {S T : Finset ValidatorIndex} (inside : S ⊆ T) :
    balanceDrift first second S ≤ balanceDrift first second T :=
  Finset.sum_le_sum_of_subset inside

/-- An assumption on the runs from a source: its voters lose at most `fall` of effective balance.

It reads the states that the runs reach within four epochs, as `RunFallWithin` does.

It also asks only of a state where no honest validator is slashed.

Unlike `RunFallWithin`, it counts every voter of the source, honest or not. -/
def RunEffectiveFallWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    balanceDrift source state (sourceVoters source) ≤ fall

/-- A bound charged at a state that a run reaches carries to the source's weights at a cost.

Each set of source voters weighs at the source at most its weight there plus `fall`. -/
theorem stake_source_le_add_fall {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} {fall : ℕ} {J : Set ValidatorIndex}
    -- The source's voters lose at most `fall` along its runs.
    (falls : RunEffectiveFallWithin config checks J source fall)
    -- A run leads from the source to the state.
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    -- It is at most four epochs long.
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    -- No honest validator is slashed in the state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    -- The set holds voters of the source.
    {S : Finset ValidatorIndex} (voters : S ⊆ sourceVoters source) :
    -- Its weight at the source is at most its weight in the state plus `fall`.
    stake (fun v => balanceAt source v.toNat) S ≤
      stake (effectiveBalanceNat state) S + fall := by
  have carried := stake_le_add_drift source state S
  have dropped := (balanceDrift_mono source state voters).trans (falls state run gap clean)
  have weights : stake (effectiveBalanceNat source) S =
      stake (fun v => balanceAt source v.toNat) S := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

/-- The turnover at `c + 1`: the source voters that its own indices of `c + 1` omit.

From PQ the attesting set of `c + 1` was fixed at the end of `c - 1`, so the source holds it.

So this is the exact difference of the two sets, as `MarginDrift` reads the gap-one case.

It includes the voters whose exit falls at `c + 1`. -/
def turnoverNext (source : BeaconState preset fork) : ℕ :=
  stake (fun v => balanceAt source v.toNat)
    {v ∈ sourceVoters source |
      v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)}

/-- A later state that holds the source's indices of `c + 1` omits there at most the turnover. -/
theorem omitted_le_turnoverNext {source later : BeaconState preset fork}
    (same : getActiveValidatorIndices later (getCurrentEpoch source + 1) =
      getActiveValidatorIndices source (getCurrentEpoch source + 1)) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ sourceVoters source |
          v ∉ getActiveValidatorIndices later (getCurrentEpoch source + 1)} ≤
      turnoverNext source := by
  rw [same]
  exact Nat.le_refl _

/-- From PQ a run keeps each registered source validator, with its assigned epochs.

Its activation epoch stays, and so does an assigned exit epoch.

So a validator activated by the source's epoch stays activated, as `stake_leftCandidates_le` asks.
-/
theorem Run.sourceValidator_kept {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} (pq : .pq ≤ fork)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {v : ValidatorIndex}
    {validator : Validator} (read : source.validators.data[v.toNat]? = some validator)
    (assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ later, state.validators.data[v.toNat]? = some later ∧
      later.activationEpoch = validator.activationEpoch ∧
      (validator.exitEpoch ≠ FAR_FUTURE_EPOCH → later.exitEpoch = validator.exitEpoch) := by
  obtain ⟨later, found, step⟩ := (run.registryLifecycle_of_pq
    (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).validators _ _ read
  exact ⟨later, found, step.activationEpoch assigned, step.exitEpoch⟩

/-- From PQ, source validators activated by the source's epoch stay activated along a run.

The activation at the source is a premise.

From PQ a member of an attesting set need not be active on an arbitrary state.

The control `review/pq-ring/PqRing/AttesterActivityControl` shows it (`activated_premise_fails`).

It re-checks `review/pq-ring-exit-reserve-bound/AttesterActivityControl` at `e7aef964c`, retired.

A caller on a reached run discharges the premise through `Run.attestingSetsWellFormed`.

That needs the lookahead bound.

`Run.omitted_le_attesterOmitted` does not need the premise. -/
theorem Run.activated_of_source {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} (pq : .pq ≤ fork)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {S : Finset ValidatorIndex}
    (activated : ∀ v ∈ S, ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch ≤ getCurrentEpoch source)
    (notFar : getCurrentEpoch source ≠ FAR_FUTURE_EPOCH) {epoch : Epoch}
    (later : getCurrentEpoch source ≤ epoch) :
    ∀ v ∈ S, ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch ≤ epoch := by
  intro v member
  obtain ⟨validator, read, early⟩ := activated v member
  -- An activation by the source's epoch, before the far future, is assigned.
  have assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    rw [far] at early
    have := UInt64.le_iff_toNat_le.mp early
    have top : (getCurrentEpoch source).toNat ≤ FAR_FUTURE_EPOCH.toNat :=
      Nat.le_of_lt_succ (UInt64.toNat_lt _)
    exact notFar (UInt64.toNat_inj.mp (Nat.le_antisymm top this))
  obtain ⟨kept, found, same, -⟩ := Run.sourceValidator_kept pq run read assigned
  exact ⟨kept, found, same ▸ UInt64.le_trans early later⟩

/-- The source's stake of the orbit of an epoch's attesting set, at the source's balances.

It is 0 before PQ, and 0 when the source does not hold that set.

`attesterOmitted` reads it at `c` and `c + 1` for the redrawn voters.

`staleCharge` (`MarginDrift.lean`) reads it at the same two epochs.

PQ-FORK.md describes the first in "Orbit redraw can charge the source's entire orbit stake". -/
def orbitStakeAt (source : BeaconState preset fork) (epoch : Epoch) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq epoch with
    | .ok attestingSet =>
      stake (fun v => balanceAt source v.toNat) attestingSet.orbit.data.toList.toFinset
    | .error _ => 0
  else 0

/-- Before PQ there is no orbit. -/
theorem orbitStakeAt_of_lt (before : fork < .pq) (source : BeaconState preset fork)
    (epoch : Epoch) : orbitStakeAt source epoch = 0 := by
  have late : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [orbitStakeAt, late, ↓reduceDIte]

/-- From PQ, a held set's orbit weighs `orbitStakeAt`. -/
theorem orbitStakeAt_eq (pq : .pq ≤ fork) {source : BeaconState preset fork} {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (held : getAttestingSet source pq epoch = .ok attestingSet) :
    orbitStakeAt source epoch =
      stake (fun v => balanceAt source v.toNat) attestingSet.orbit.data.toList.toFinset := by
  simp only [orbitStakeAt, pq, ↓reduceDIte, held]

/-! ## The sets that a run keeps

The update at epoch `E` writes the set of `E + 2` over one slot of the ring of three.

Every set of another residue is read as before.

So the source's set of `c + 1` holds up to epoch `c + 2`. -/

/-- The update at an epoch keeps every set read whose slot it does not write. -/
theorem getAttestingSet_processAttestingSetUpdate_of_ne {config : Config}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) {e : Epoch}
    (other : e.toNat % 3 ≠ ((getCurrentEpoch state).toNat + 2) % 3) :
    getAttestingSet after pq e = getAttestingSet state pq e := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  -- The epoch written is the current one plus two.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have residue : epoch % preset.ATTESTING_SET_EPOCHS ≠ e % preset.ATTESTING_SET_EPOCHS := by
    rw [ne_eq, mod_eq_iff_of_three three]
    omega
  unfold getAttestingSet
  dsimp only
  rw [readCircular_writeCircular_of_ne ringOk residue]

/-- From PQ, an epoch keeps every set read whose slot its update does not write. -/
theorem getAttestingSet_processEpoch_of_ne {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) {e : Epoch}
    (other : e.toNat % 3 ≠ ((getCurrentEpoch state).toNat + 2) % 3) :
    getAttestingSet after pq e = getAttestingSet state pq e := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have slot := (stepKeeps_epochTrace altair head).2.1
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have epochSame : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have written := getAttestingSet_processAttestingSetUpdate_of_ne lookahead three edge
    (e := e) (by rw [epochSame]; exact other)
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  rw [tailSets.getAttestingSet_eq, written, headSets.getAttestingSet_eq]

/-- From PQ, a slot keeps the set read of an epoch `e` whose slot no update it may run writes.

For each epoch `E` from `lo` with `E + 1 ≤ hi`, the update at `E` writes over another slot.

The slot starts at `lo` or later and ends by `hi`. -/
theorem getAttestingSet_advanceSlot_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) {lo hi : ℕ} {e : Epoch}
    (other : ∀ E, lo ≤ E → E + 1 ≤ hi → e.toNat % 3 ≠ (E + 2) % 3)
    (low : lo ≤ (getCurrentEpoch state).toNat) (high : (getCurrentEpoch after).toNat ≤ hi) :
    getAttestingSet after pq e = getAttestingSet state pq e := by
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat after
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSlot : run.cached.slot = state.slot := by rw [cachedEq]
  have cached : SetsKept state run.cached := by rw [cachedEq]; exact .of_eq
  have nextSlot := run.next_toNat
  have resultSlot : run.result.slot = run.next := rfl
  obtain ⟨last, epochedOk⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · -- The epoch ran, so the result's epoch is one more than the state's.
    have divides : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat := by
      have := congrArg UInt64.toNat last
      rw [UInt64.toNat_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    have moved : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      rw [afterEpoch, resultSlot, nextSlot, Nat.succ_div, stateEpoch]
      simp only [nextSlot ▸ divides, ↓reduceIte]
    have written := other (getCurrentEpoch state).toNat low (by omega)
    have kept := getAttestingSet_processEpoch_of_ne lookahead three pq epochedOk (e := e)
      (by simp only [getCurrentEpoch, cachedSlot]; exact written)
    rw [(SetsKept.of_eq (state := run.epoched) (after := run.result)).getAttestingSet_eq, kept,
      cached.getAttestingSet_eq]
  · rw [(SetsKept.of_eq (state := run.cached) (after := run.result)
      (by show run.epoched.forkVersions = _; rw [same])
      (by show run.epoched.attestingSets = _; rw [same])).getAttestingSet_eq,
      cached.getAttestingSet_eq]

/-- From PQ, a step keeps the set read of an epoch whose slot no update it may run writes. -/
theorem Step.getAttestingSet_kept {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (pqx : .pq ≤ x.fork)
    (pqy : .pq ≤ y.fork) {lo hi : ℕ} {e : Epoch}
    (other : ∀ E, lo ≤ E → E + 1 ≤ hi → e.toNat % 3 ≠ (E + 2) % 3)
    (low : lo ≤ (getCurrentEpoch x.state).toNat) (high : (getCurrentEpoch y.state).toNat ≤ hi) :
    getAttestingSet y.state pqy e = getAttestingSet x.state pqx e := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pqx upgraded
    exact getAttestingSet_advanceSlot_next lookahead three pqx advancedOk other low high
  | block engine signed due computed =>
    -- A block keeps every set read.
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
    have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
    rw [show blockRun.processed = _ from same.symm] at sets
    exact sets.getAttestingSet_eq pqx e

/-- From PQ, a run keeps the set read of an epoch whose slot no update it may run writes.

For each epoch `E` from the first state's with `E + 1 ≤ hi`, the update at `E` writes elsewhere.

The run ends by `hi`. -/
theorem Run.getAttestingSet_kept {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (pqFirst : .pq ≤ first.fork) (pqLast : .pq ≤ last.fork) {hi : ℕ} {e : Epoch}
    (other : ∀ E, (getCurrentEpoch first.state).toNat ≤ E → E + 1 ≤ hi →
      e.toNat % 3 ≠ (E + 2) % 3)
    (high : (getCurrentEpoch last.state).toNat ≤ hi) :
    getAttestingSet last.state pqLast e = getAttestingSet first.state pqFirst e := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have pqMiddle : .pq ≤ middle.fork := Nat.le_trans pqFirst (fork_le_of_chainSteps pre.chainSteps)
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have up := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    rw [Step.getAttestingSet_kept lookahead three step pqMiddle pqLast other low high,
      ih pqMiddle (by omega)]

/-- From PQ, every state that a run reaches by `c + 2` holds its first state's set of `c + 1`.

Here `c` is the first state's epoch.

The update at the end of `c + 2` writes `c + 4` over that slot, so the bound stops there. -/
theorem Run.getAttestingSet_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (pqFirst : .pq ≤ first.fork) (pqLast : .pq ≤ last.fork) {e : Epoch}
    (next : e.toNat = (getCurrentEpoch first.state).toNat + 1)
    (high : (getCurrentEpoch last.state).toNat ≤ (getCurrentEpoch first.state).toNat + 2) :
    getAttestingSet last.state pqLast e = getAttestingSet first.state pqFirst e :=
  Run.getAttestingSet_kept lookahead three run pqFirst pqLast (fun _ _ _ => by omega) high

/-- From PQ, a state that a run reaches by `c + 2` has the source's indices of `c + 1`.

So it omits there exactly the turnover. -/
theorem Run.activeIndices_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (next : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1)
    (high : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 2) :
    getActiveValidatorIndices state (getCurrentEpoch source + 1) =
      getActiveValidatorIndices source (getCurrentEpoch source + 1) := by
  have same := Run.getAttestingSet_next lookahead three run pq pq next high
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte]
  rw [same]

/-! ## Exits by a near epoch

From PQ every exit that a step sets lands after the fixed epoch of its state.

That epoch is the current one plus `MAX_SEED_LOOKAHEAD` (`activeKept_of_chainSteps_of_pq`).

So a source voter that a later state shows exited by a near epoch had that exit at the source.

The exit reserve counts it. -/

/-- From PQ, a source validator that a reached state shows exited by a near epoch had that exit.

The validator is active at the source's epoch, and the epoch is at most the source's fixed epoch.

Its exit at the source is after the source's epoch and by that epoch. -/
theorem Run.exit_of_exitedBy {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} (pq : .pq ≤ fork)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {v : ValidatorIndex}
    {validator : Validator} (read : source.validators.data[v.toNat]? = some validator)
    (active : isActiveValidator validator (getCurrentEpoch source) = true) {epoch : Epoch}
    (later : getCurrentEpoch source ≤ epoch) (fixed : epoch ≤ activityFixedEpoch source)
    (notFar : epoch ≠ FAR_FUTURE_EPOCH) (exited : exitedBy state epoch v = true) :
    validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch source).toNat < validator.exitEpoch.toNat ∧
      validator.exitEpoch.toNat ≤ epoch.toNat := by
  unfold isActiveValidator at active
  simp only [Bool.and_eq_true, decide_eq_true_eq] at active
  obtain ⟨activated, current⟩ := active
  have assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at activated
    have := UInt64.le_iff_toNat_le.mp activated
    have := UInt64.lt_iff_toNat_lt.mp current
    have : validator.exitEpoch.toNat ≤ FAR_FUTURE_EPOCH.toNat :=
      Nat.le_of_lt_succ (UInt64.toNat_lt _)
    omega
  obtain ⟨kept, found, sameActivation, -⟩ := Run.sourceValidator_kept pq run read assigned
  -- The later state shows the validator inactive at the epoch, so the source does too.
  have keptActivity := activeKept_of_chainSteps_of_pq run.chainSteps
    (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) epoch fixed v.toNat
  unfold exitedBy at exited
  rw [found] at exited
  have exitLe := of_decide_eq_true exited
  have inactiveLater : isActiveAt state epoch v.toNat = false := by
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.not_lt]
    exact Or.inr exitLe
  rw [inactiveLater] at keptActivity
  simp only [isActiveAt, read, Option.map_some, Option.getD_some, isActiveValidator] at keptActivity
  have activeE : validator.activationEpoch ≤ epoch := UInt64.le_trans activated later
  simp only [activeE, decide_true, Bool.true_and] at keptActivity
  have exitE : validator.exitEpoch.toNat ≤ epoch.toNat :=
    Nat.le_of_not_lt fun lt => by
      rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr lt)] at keptActivity
      cases keptActivity
  have afterSource := UInt64.lt_iff_toNat_lt.mp current
  refine ⟨fun far => notFar ?_, afterSource, exitE⟩
  have top : epoch.toNat ≤ FAR_FUTURE_EPOCH.toNat := Nat.le_of_lt_succ (UInt64.toNat_lt _)
  rw [far] at exitE
  exact UInt64.toNat_inj.mp (Nat.le_antisymm top exitE)

/-- From PQ, the source voters that a reached state shows exited by a near epoch fit the reserve.

The reserve is the source's exit reserve over `epochs` epochs.

It is written out here as `exitReserveWithin` of `ReceiverExits` defines it.

Each voter must hold a registry entry active at the source's epoch.

From PQ that is a premise, not a consequence of attesting-set membership on an arbitrary state.

On a reached run it follows from `Run.attestingSetsWellFormed`, with the lookahead bound.

`Run.omitted_le_attesterOmitted` does not need it. -/
theorem Run.stake_exitedBy_le {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} (pq : .pq ≤ fork)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {S : Finset ValidatorIndex}
    (voters : S ⊆ sourceVoters source)
    (active : ∀ v ∈ S, ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch source) = true)
    {epoch : Epoch} {epochs : ℕ} (later : getCurrentEpoch source ≤ epoch)
    (fixed : epoch ≤ activityFixedEpoch source) (notFar : epoch ≠ FAR_FUTURE_EPOCH)
    (within : epoch.toNat ≤ (getCurrentEpoch source).toNat + epochs) :
    stake (fun v => balanceAt source v.toNat) (S.filter (exitedBy state epoch · = true)) ≤
      stake (fun v => balanceAt source v.toNat)
        {v ∈ sourceVoters source | (source.validators.data[v.toNat]?).any fun validator =>
          validator.exitEpoch != FAR_FUTURE_EPOCH &&
            decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
            decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs)} := by
  apply Finset.sum_le_sum_of_subset
  intro v member
  obtain ⟨inS, exited⟩ := Finset.mem_filter.mp member
  obtain ⟨validator, read, current⟩ := active v inS
  obtain ⟨assigned, after, byEpoch⟩ :=
    Run.exit_of_exitedBy pq run read current later fixed notFar exited
  refine Finset.mem_filter.mpr ⟨voters inS, ?_⟩
  simp only [read, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq, assigned,
    not_false_eq_true, decide_eq_true_eq, true_and]
  omega

/-! ## The omissions of the near window

From PQ a source voter that a set of the window `c .. c + 3` omits left in one of these ways:
- the set of `c + 1`, which the source holds, omits it: `turnoverNext`;
- it was in the orbit of `c` or `c + 1`, and a later draw dropped it: `orbitStakeAt`;
- the update at the end of `c` or `c + 1` removed it from the core (`updateCore_removed_left`).

Each update removes at most the core stake that left the candidates, plus its budget.

The stake that left counts slashed, exited and inactive voters alike.

The budget is the opening `core_entry_balance`, the core entry churn and that departed stake.

Each update reads the registry after the epoch's effective-balance update.

So the run reserves read its terms at its input state.

They name the opening balance, the churn, the departed core stake and the fall from the source.
-/

/-- A state at which `update_core` runs for a run from the source, within the window.

It is the input of the attesting-set update of a slot that ends an epoch.

The slot starts at a state that a run from the source reaches by epoch `c + 2`.

The updates at the end of `c`, `c + 1` and `c + 2` write the sets of `c + 2`, `c + 3` and `c + 4`.

The window `c .. c + 3` reads the first two updates, and `c .. c + 4` all three.

So the reserves of the `c .. c + 3` forms also cover the update at the end of `c + 2`. -/
def UpdateInputWithin (config : Config) (checks : SignatureChecks)
    (source update : BeaconState preset fork) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state) (next : _),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 2 ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next

/-- An assumption on the runs from a source: each update opens with at most `opening`.

It bounds the `core_entry_balance` at each update input of the window. -/
def RunCoreOpeningWithin (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (opening : ℕ) : Prop :=
  ∀ update, UpdateInputWithin config checks source update →
    ∀ pq : .pq ≤ fork, (update.coreEntryBalance pq).toNat ≤ opening

/-- An assumption on the runs from a source: each update has a churn of at most `churn`.

It bounds the core entry churn at each update input of the window. -/
def RunCoreChurnWithin (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (churn : ℕ) : Prop :=
  ∀ update, UpdateInputWithin config checks source update →
    ∀ limit, getCoreEntryChurnLimit config update = .ok limit → limit.toNat ≤ churn

/-- An assumption on the runs from a source: each departed core stake is at most `departed`.

The departed stake is the core stake that left the candidates, at the update's effective balances.

The update at epoch `E` reads the core of `E + 1` and the candidates of `E + 2`.

It asks only of an update where no honest validator is slashed.

A run alone could slash them, and a slashed core member counts as departed. -/
def RunCoreDepartedWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    (source : BeaconState preset fork) (departed : ℕ) : Prop :=
  ∀ update, UpdateInputWithin config checks source update →
    (∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false) →
    ∀ (pq : .pq ≤ fork) (previous : AttestingSet preset),
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous →
      stake (effectiveBalanceNat update)
          (previous.core.data.toList.toFinset.filter
            (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤ departed

/-- The source's voters together with its set of `c + 1`.

These are the voters of fork choice that a fresh source counts. -/
abbrev windowVoters (source : BeaconState preset fork) : Finset ValidatorIndex :=
  sourceVoters source ∪
    (getActiveValidatorIndices source (getCurrentEpoch source + 1)).toFinset

/-- An assumption on the runs from a source: its window voters lose at most `fall` at each update.

The window voters are those of `c` and `c + 1` (`windowVoters`).

`RunEffectiveFallWithin` reads the states that runs reach.

This reads the update inputs, after the epoch's effective-balance update.

It too asks only of an update where no honest validator is slashed. -/
def RunUpdateFallWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ update, UpdateInputWithin config checks source update →
    (∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false) →
    balanceDrift source update (windowVoters source) ≤ fall

/-- The source's omissions over the near window `c .. c + 3`, with the window's run reserves.

The reserves are `opening` (`RunCoreOpeningWithin`) and `churn` (`RunCoreChurnWithin`).

They are also `departed` (`RunCoreDepartedWithin`) and `fall` (`RunUpdateFallWithin`).

It counts every attester of the source, in its core or its orbit (`Run.omitted_le_attesterOmitted`).

From PQ the fork choice counts the core alone, so the fast confirmation rule reads `nonExitOmitted`.

It bounds every omission, exits included.

Each of the window's two updates removes at most its opening balance, churn and departed stake.

The departed stake counts twice: once as voters that leave, once as budget that they free.

Carrying that to the source's weights costs the fall.

It is 0 before PQ, where every omission is an exit. -/
def attesterOmitted (source : BeaconState preset fork) (opening churn departed fall : ℕ) : ℕ :=
  if .pq ≤ fork then
    turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
      orbitStakeAt source (getCurrentEpoch source + 1) +
      2 * (opening + churn + 2 * departed + fall)
  else 0

/-- Before PQ there is no non-exit omission. -/
theorem attesterOmitted_of_lt (before : fork < .pq) (source : BeaconState preset fork)
    (opening churn departed fall : ℕ) :
    attesterOmitted source opening churn departed fall = 0 := by
  have late : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [attesterOmitted, late, ↓reduceIte]

/-! ## The core chain of the window -/

/-- The core that the update at epoch `E` writes for `E + 2`, against the core of `E + 1` it reads.

What leaves, together with the balance kept, fits the departed stake and the update's budget.

This is `computeCoreIndicesFrom_removed_left`, for a core read of at most `CORE_SIZE` members.

The sets read repeat no member, as on every run from before PQ.

The update keeps the registry. -/
theorem processAttestingSetUpdate_removed {config : Config}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) {update after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config update pq = .ok after)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config update = .ok limit →
      limit.toNat ≤ churn) (sized : AttestingSetsSized config update)
    (nodup : AttestingSetsNodup update) :
    ∃ (previousEpoch epoch : Epoch) (previous written : AttestingSet preset),
      previousEpoch.toNat = (getCurrentEpoch update).toNat + 1 ∧
      epoch.toNat = (getCurrentEpoch update).toNat + 2 ∧
      getAttestingSet update pq previousEpoch = .ok previous ∧
      getAttestingSet after pq epoch = .ok written ∧
      after.validators = update.validators ∧
      ∀ S : Finset ValidatorIndex, (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (effectiveBalanceNat update) (S.filter (· ∉ written.core.data.toList)) +
            (after.coreEntryBalance pq).toNat ≤
          stake (effectiveBalanceNat update) (S.filter (leftCandidates update epoch · = true)) +
            ((update.coreEntryBalance pq).toNat + churn +
              stake (effectiveBalanceNat update)
                (previous.core.data.toList.toFinset.filter
                  (leftCandidates update epoch · = true))) := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, -, -⟩ :=
    computeCoreIndicesFrom_bounds coreOk
  -- The epoch written is the current one plus two, and the one read is one before it.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  -- The written set holds the new core.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { update with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq epoch = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  refine ⟨previousEpoch, epoch, previous, written, by omega, by omega, previousOk, read, rfl,
    fun S inside => ?_⟩
  rw [coreEq]
  exact computeCoreIndicesFrom_removed_left candidatesOk coreOk previousEpochOk previousOk
    (sized pq _ _ previousOk).1 nodup S inside churnLe

/-- An update input of a run from a source with sized sets reads sized sets. -/
theorem UpdateInputWithin.sized {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork}
    (input : UpdateInputWithin config checks source update)
    (sized : AttestingSetsSized config source) : AttestingSetsSized config update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  exact (run.attestingSetsSized sized).of_stagesBefore slotRun head

/-- An update input of a run from a source whose sets repeat no member reads such sets. -/
theorem UpdateInputWithin.nodup {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork}
    (input : UpdateInputWithin config checks source update)
    (nodup : AttestingSetsNodup source) : AttestingSetsNodup update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  exact (run.attestingSetsNodup nodup).of_stagesBefore slotRun head

/-- One update of the window removes at most its share of the budget from the source's voters.

The share is its opening balance, its churn, twice its departed stake and the fall.

It is at the source's weights, for voters in the core that the update reads.

It names the core it reads and the set it writes, which the next stage holds. -/
theorem UpdateInputWithin.removed_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork}
    (input : UpdateInputWithin config checks source update)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed at the update.
    (clean : ∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      ∀ S : Finset ValidatorIndex, S ⊆ windowVoters source →
        (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) ≤
          opening + churn + 2 * departed + fall := by
  have kept := input
  obtain ⟨-, -, next, -, -, -, -, actionOk⟩ := kept
  have edge := EpochStage.action_cases.mp actionOk
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨previousEpoch, epoch, previous, written, previousNat, epochNat, previousOk, writtenOk,
    -, removed⟩ := processAttestingSetUpdate_removed lookahead edge (churns update input)
      (input.sized sized) (input.nodup nodup)
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  -- The epochs it reads and writes are the current one plus one and plus two.
  have previousEq : previousEpoch = getCurrentEpoch update + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, previousNat, Nat.mod_eq_of_lt (by omega)]
  have epochEq : epoch = getCurrentEpoch update + 2 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, epochNat, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  subst previousEq epochEq
  refine ⟨next, previous, written, actionOk, previousOk, writtenOk, fits,
    fun S voters inside => ?_⟩
  have bound := removed S inside
  have opened := openings update input pq
  have gone := departs update input clean pq previous previousOk
  -- The voters of `S` that left the candidates are departed core stake.
  have leftLe : stake (effectiveBalanceNat update)
      (S.filter (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
      stake (effectiveBalanceNat update) (previous.core.data.toList.toFinset.filter
        (leftCandidates update (getCurrentEpoch update + 2) · = true)) :=
    Finset.sum_le_sum_of_subset fun v member => by
      obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (inside v inS), gone⟩
  have carried := stake_le_add_drift source update (S.filter (· ∉ written.core.data.toList))
  have dropped := (balanceDrift_mono source update
    ((Finset.filter_subset (· ∉ written.core.data.toList) S).trans voters)).trans
      (falls update input clean)
  have weights : stake (effectiveBalanceNat source) (S.filter (· ∉ written.core.data.toList)) =
      stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

/-! ## The epochs that a run processes -/

/-- From PQ a run keeps its fork: no upgrade is due. -/
theorem Run.fork_eq_of_pq {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (pq : .pq ≤ first.fork) : last.fork = first.fork :=
  fork_eq_of_chainSteps_of_izar run.chainSteps (Nat.le_trans (by decide) pq)

/-- From PQ, a run past an epoch `E` that starts by `E` runs `E` in one slot.

The slot starts at a state `mid` at epoch `E` that the run reaches.

It ends at its result, from which the run goes on.

Its update input `update` holds the sets of `mid` and is at its epoch.

The result holds the sets that the update writes into `next`. -/
theorem Run.update_of_epoch_lt {config : Config} {checks : SignatureChecks}
    (pq : .pq ≤ fork) {source : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, source⟩ last) {E : ℕ}
    (start : (getCurrentEpoch source).toNat ≤ E) (past : E < (getCurrentEpoch last.state).toNat) :
    ∃ (mid : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks mid)
      (update next : BeaconState preset fork),
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, mid⟩) ∧
      (getCurrentEpoch mid).toNat = E ∧
      processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
      EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
      EpochStage.action config checks .attestingSetUpdate update = .ok next ∧
      getCurrentEpoch update = getCurrentEpoch mid ∧
      (∀ e, getAttestingSet update pq e = getAttestingSet mid pq e) ∧
      (∀ e, getAttestingSet slotRun.result pq e = getAttestingSet next pq e) ∧
      (getCurrentEpoch slotRun.result).toNat = E + 1 ∧
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, slotRun.result⟩) ∧
      Nonempty (Run config checks ⟨fork, slotRun.result⟩ last) := by
  induction run with
  | nil =>
    dsimp only at past
    omega
  | @snoc middle last pre step ih =>
    have up := ChainStep.epoch_le_succ step.chainStep
    by_cases later : E < (getCurrentEpoch middle.state).toNat
    · obtain ⟨mid, slotRun, update, next, reach, midEpoch, epochOk, head, updated, updateEpoch,
        headSets, tailSets, resultEpoch, reached, ⟨rest⟩⟩ := ih later
      exact ⟨mid, slotRun, update, next, reach, midEpoch, epochOk, head, updated, updateEpoch,
        headSets, tailSets, resultEpoch, reached, ⟨rest.snoc step⟩⟩
    · -- This step runs the epoch: it starts at `E` and ends at `E + 1`.
      have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      obtain ⟨f, m⟩ := middle
      have forkEq : f = fork := Run.fork_eq_of_pq pre pq
      subst forkEq
      have midEpoch : (getCurrentEpoch m).toNat = E := by dsimp only at low later up; omega
      cases step with
      | block engine signed due computed =>
        obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
        have frame := frame_processBlock blockRun.processedOk
        have kept : getCurrentEpoch blockRun.processed = getCurrentEpoch m := by
          simp only [getCurrentEpoch, frame.slot]
        dsimp only at past
        rw [same, kept] at past
        omega
      | slot computed =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
        obtain rfl := processUpgrades_eq_of_pq (forked := ⟨f, advanced⟩) pq upgraded
        obtain ⟨slotRun, rfl⟩ := advanceSlot_steps advancedOk
        obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
        have cachedSlot : slotRun.cached.slot = m.slot := by rw [cachedEq]
        have cached : SetsKept m slotRun.cached := by rw [cachedEq]; exact .of_eq
        have nextSlot := slotRun.next_toNat
        have resultEpoch := getCurrentEpoch_toNat slotRun.result
        have midEpochNat := getCurrentEpoch_toNat m
        dsimp only at past
        obtain ⟨-, epochedOk⟩ | ⟨notLast, same⟩ := processEpochIfLastSlot_cases slotRun.epochedOk
        · have altair : .altair ≤ f := Nat.le_trans (by decide) pq
          obtain ⟨update, next, head, updated, tail⟩ :=
            processEpoch_cut .attestingSetUpdate epochedOk
          have headSets : SetsKept slotRun.cached update :=
            head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
              fun k member _ _ ok => setsKept_epochStage (fun same => by
                subst same; exact absurd member (by decide)) ok
          have slot := (stepKeeps_epochTrace altair head).2.1
          have tailSets : SetsKept next slotRun.epoched :=
            tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
              fun k member _ _ ok => setsKept_epochStage (fun same => by
                subst same; exact absurd member (by decide)) ok
          refine ⟨m, slotRun, update, next, ⟨pre⟩, midEpoch, epochedOk, head, updated, ?_,
            fun e => ?_, fun e => ?_, ?_, ⟨pre.snoc (.slot computed)⟩, ⟨.nil⟩⟩
          · simp only [getCurrentEpoch, slot, cachedSlot]
          · rw [headSets.getAttestingSet_eq, cached.getAttestingSet_eq]
          · rw [(SetsKept.of_eq (state := slotRun.epoched) (after := slotRun.result)
              ).getAttestingSet_eq, tailSets.getAttestingSet_eq]
          · have := up
            dsimp only at this
            omega
        · -- Without the epoch the slot keeps the epoch, which contradicts the step past `E`.
          exfalso
          have notDivides : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ slotRun.next.toNat := by
            intro divides
            apply notLast
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mod]
            exact Nat.mod_eq_zero_of_dvd divides
          have resultSlot : slotRun.result.slot = slotRun.next := rfl
          rw [resultSlot, nextSlot, Nat.succ_div] at resultEpoch
          simp only [nextSlot ▸ notDivides, ↓reduceIte, Nat.add_zero] at resultEpoch
          omega

/-! ## The window bound -/

/-- From PQ, the indices of a held set are its core and its orbit. -/
theorem mem_getActiveValidatorIndices_of_held (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {epoch : Epoch} {attestingSet : AttestingSet preset}
    (held : getAttestingSet state pq epoch = .ok attestingSet) {v : ValidatorIndex} :
    v ∈ getActiveValidatorIndices state epoch ↔
      v ∈ attestingSet.core.data.toList ∨ v ∈ attestingSet.orbit.data.toList := by
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte, held, AttestingSet.members_eq_mergeSort]
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_append]

/-- A window voter that a later set omits is charged to the turnover, an orbit, or `removed`.

A voter of `c` or `c + 1` outside the source's set of `c + 1` is a voter of `c` there.

Otherwise it is in that set's orbit, or in its core and charged to `removed`.

So the omitted stake is at most the turnover, the orbit of `c + 1` and the stake of `removed`. -/
theorem stake_omitted_le_of_core (pq : .pq ≤ fork) {source : BeaconState preset fork}
    {next : AttestingSet preset}
    (nextOk : getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    (V : Finset ValidatorIndex) (window : V ⊆ windowVoters source)
    (members : List ValidatorIndex) (removed : Finset ValidatorIndex)
    (charged : ∀ v ∈ V, v ∈ next.core.data.toList → v ∉ members → v ∈ removed) :
    stake (fun v => balanceAt source v.toNat) {v ∈ V | v ∉ members} ≤
      turnoverNext source + orbitStakeAt source (getCurrentEpoch source + 1) +
        stake (fun v => balanceAt source v.toNat) removed := by
  have covered : {v ∈ V | v ∉ members} ⊆
      ({v ∈ sourceVoters source |
          v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} ∪
        next.orbit.data.toList.toFinset) ∪ removed := by
    intro v member
    obtain ⟨inV, omitted⟩ := Finset.mem_filter.mp member
    by_cases inNext : v ∈ getActiveValidatorIndices source (getCurrentEpoch source + 1)
    · rcases (mem_getActiveValidatorIndices_of_held pq nextOk).mp inNext with core | orbit
      · exact Finset.mem_union_right _ (charged v inV core omitted)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr orbit))
    · -- Outside the set of `c + 1`, a window voter is a voter of `c`.
      have voter : v ∈ sourceVoters source := by
        rcases Finset.mem_union.mp (window inV) with voter | later
        · exact voter
        · exact absurd (List.mem_toFinset.mp later) inNext
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨voter, inNext⟩))
  have orbitEq := orbitStakeAt_eq pq nextOk
  have first := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
    ({v ∈ sourceVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} ∪
      next.orbit.data.toList.toFinset) removed
  have second := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
    {v ∈ sourceVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)}
    next.orbit.data.toList.toFinset
  have mono := stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat) covered
  unfold turnoverNext
  omega

/-- States with the same set read have the same indices there. -/
theorem getActiveValidatorIndices_eq_of_sets (pq : .pq ≤ fork)
    {state other : BeaconState preset fork} {epoch : Epoch}
    (same : getAttestingSet state pq epoch = getAttestingSet other pq epoch) :
    getActiveValidatorIndices state epoch = getActiveValidatorIndices other epoch := by
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte, same]

/-- One update of the window, found in a run from the source past the epoch `E`.

The epoch `E` is `c` or `c + 1`, and the update input is one of the window's.

It reads the set of `E + 1` that the state at `E` holds.

The result of its slot holds the set of `E + 2` that it writes.

What it removes from source voters in the core it reads is at most its share of `attesterOmitted`.
-/
private theorem Run.windowUpdate {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source first : BeaconState preset fork} {last : ForkedBeaconState preset}
    (reachFirst : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, first⟩))
    (run : Run config checks ⟨fork, first⟩ last)
    (startNat : (getCurrentEpoch first).toNat ≤ (getCurrentEpoch source).toNat + 2)
    (past : (getCurrentEpoch first).toNat < (getCurrentEpoch last.state).toNat)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt last.state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    ∃ (result : BeaconState preset fork) (previous written : AttestingSet preset),
      getAttestingSet first pq (getCurrentEpoch first + 1) = .ok previous ∧
      getAttestingSet result pq (getCurrentEpoch first + 2) = .ok written ∧
      (getCurrentEpoch result).toNat = (getCurrentEpoch first).toNat + 1 ∧
      (getCurrentEpoch first).toNat + 2 < 2 ^ 64 ∧
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, result⟩) ∧
      Nonempty (Run config checks ⟨fork, result⟩ last) ∧
      ∀ S : Finset ValidatorIndex, S ⊆ windowVoters source →
        (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) ≤
          opening + churn + 2 * departed + fall := by
  obtain ⟨reach⟩ := reachFirst
  obtain ⟨mid, slotRun, update, next, ⟨toMid⟩, midEpoch, epochOk, head, updated, updateEpoch,
    headSets, tailSets, resultEpoch, ⟨toResult⟩, ⟨rest⟩⟩ :=
    Run.update_of_epoch_lt pq run (E := (getCurrentEpoch first).toNat) le_rfl past
  have input : UpdateInputWithin config checks source update :=
    ⟨mid, slotRun, next, ⟨reach.append toMid⟩, by omega, epochOk, head, updated⟩
  -- An epoch step keeps every slashed flag, and no later step clears one.
  have cleanUpdate : ∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false := by
    intro v honest
    have epoched : (slashedFlagAt slotRun.result v.toNat).getD false =
        (slashedFlagAt slotRun.cached v.toNat).getD false :=
      (processEpoch_trace epochOk).slashedFlagAt_eq v.toNat
    rw [head.slashedFlagAt_eq v.toNat, ← epoched]
    have later := clean v honest
    unfold slashedFlagAt at later ⊢
    cases found : slotRun.result.validators.data[v.toNat]? with
    | none => rfl
    | some validator =>
      cases flag : validator.slashed
      · simp [flag]
      · obtain ⟨kept, read, marked⟩ := rest.slashedPersistence _ _ found flag
        rw [read] at later
        simp [marked] at later
  obtain ⟨after, previous, written, actionOk, previousOk, writtenOk, fits, removed⟩ :=
    input.removed_le lookahead pq openings churns departs falls cleanUpdate sized nodup
  obtain rfl : after = next := Except.ok.inj (actionOk.symm.trans updated)
  have midEq : getCurrentEpoch mid = getCurrentEpoch first := UInt64.toNat_inj.mp midEpoch
  rw [updateEpoch, midEq] at previousOk writtenOk fits
  have nextNat : (getCurrentEpoch first + 1).toNat = (getCurrentEpoch first).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  -- The state at the epoch holds the first state's set of the next epoch.
  have kept := Run.getAttestingSet_kept lookahead three toMid pq pq
    (hi := (getCurrentEpoch first).toNat) (e := getCurrentEpoch first + 1)
    (fun _ low high => by dsimp only at low; omega) (by dsimp only; omega)
  rw [headSets] at previousOk
  dsimp only at kept
  rw [kept] at previousOk
  refine ⟨slotRun.result, previous, written, previousOk, by rw [tailSets]; exact writtenOk,
    resultEpoch, fits, ⟨reach.append toResult⟩, ⟨rest⟩, removed⟩

/-- **The near window bound from PQ.**

A state that a run from the source reaches at an epoch `e` of the window `c .. c + 3` omits little.

It omits at most `attesterOmitted` of the source's voters there, with the window's run reserves.
- At `c` the state holds the source's set.
- At `c + 1` it holds the set that the source holds for it, which omits the turnover.
- At `c + 2` and `c + 3`, a voter of the source's set of `c + 1` is in its orbit, or in its core.
- A core voter that leaves was removed by an update at the end of `c` or `c + 1`, within budget.

Every omission counts here, exits included.

An exiting core voter leaves the candidates, and the departed reserve pays for it.

So the bound implies `omitted ≤ exitReserveWithin + attesterOmitted`.
-/
theorem Run.omitted_le_attesterOmitted {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {e : Epoch} (atState : getCurrentEpoch state = e)
    (low : (getCurrentEpoch source).toNat ≤ e.toNat)
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ sourceVoters source | v ∉ getActiveValidatorIndices state e} ≤
      attesterOmitted source opening churn departed fall := by
  obtain ⟨next, nextOk⟩ := nextHeld
  have total : attesterOmitted source opening churn departed fall =
      turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
        orbitStakeAt source (getCurrentEpoch source + 1) +
        2 * (opening + churn + 2 * departed + fall) := by
    simp only [attesterOmitted, pq, ↓reduceIte]
  rw [total]
  subst atState
  have eLt := (getCurrentEpoch state).toNat_lt
  have c1 : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have c2 : (getCurrentEpoch source + 1 + 1).toNat = (getCurrentEpoch source).toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, c1, Nat.mod_eq_of_lt (by omega)]
  -- The epoch of the state is `c`, `c + 1`, `c + 2` or `c + 3`.
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 2) with
    early | late
  · -- The state holds the source's set of its own epoch, which is `c` or `c + 1`.
    have kept := Run.getAttestingSet_kept lookahead three run pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
      (fun _ _ _ => by dsimp only at *; omega) le_rfl
    rw [getActiveValidatorIndices_eq_of_sets pq kept]
    dsimp only
    rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
      same | onward
    · -- At `c` nothing is omitted.
      have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
      rw [eq]
      have empty : {v ∈ sourceVoters source |
          v ∉ getActiveValidatorIndices source (getCurrentEpoch source)} = ∅ := by
        apply Finset.filter_false_of_mem
        intro v member
        simpa using List.mem_toFinset.mp member
      rw [empty]
      simp [stake]
    · -- At `c + 1` the turnover is omitted.
      have eq : getCurrentEpoch state = getCurrentEpoch source + 1 :=
        UInt64.toNat_inj.mp (by omega)
      rw [eq]
      unfold turnoverNext
      omega
  · -- The update at the end of `c` writes the set of `c + 2`.
    obtain ⟨result, previous, written, previousOk, writtenOk, resultEpoch, fits, reachResult,
      ⟨rest⟩, removed⟩ := Run.windowUpdate lookahead three pq ⟨.nil⟩ run (by omega)
        (by dsimp only; omega) openings churns departs falls clean sized nodup
    rw [nextOk] at previousOk
    obtain rfl : next = previous := Except.ok.inj previousOk
    have c2' : (getCurrentEpoch source + 2).toNat = (getCurrentEpoch source).toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    -- The source's voters in the core of `c + 1`.
    let S := (sourceVoters source).filter (· ∈ next.core.data.toList)
    have voters : S ⊆ windowVoters source :=
      (Finset.filter_subset _ _).trans Finset.subset_union_left
    have inside : ∀ v ∈ S, v ∈ next.core.data.toList := fun v member =>
      (Finset.mem_filter.mp member).2
    have first := removed S voters inside
    rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 3) with
      atTwo | atThree
    · -- At `c + 2` the state holds the set that the first update writes.
      have eq : getCurrentEpoch state = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by omega)
      have kept := Run.getAttestingSet_kept lookahead three rest pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [eq, writtenOk] at kept
      rw [eq]
      have bound := stake_omitted_le_of_core pq nextOk (sourceVoters source)
        Finset.subset_union_left (getActiveValidatorIndices state (getCurrentEpoch source + 2))
        (S.filter (· ∉ written.core.data.toList)) fun v voter core omitted => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, fun stays => ?_⟩
          exact omitted ((mem_getActiveValidatorIndices_of_held pq kept).mpr (.inl stays))
      omega
    · -- At `c + 3` the state holds the set that the second update writes, from the first's core.
      obtain ⟨result', previous', written', previousOk', writtenOk', resultEpoch', -, -, ⟨rest'⟩,
        removed'⟩ := Run.windowUpdate lookahead three pq reachResult rest (by omega)
          (by dsimp only; omega) openings churns departs falls clean sized nodup
      have resultNext : getCurrentEpoch result + 1 = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, UInt64.toNat_one,
          Nat.mod_eq_of_lt (by omega)]; omega)
      rw [resultNext, writtenOk] at previousOk'
      obtain rfl : written = previous' := Except.ok.inj previousOk'
      have eq : getCurrentEpoch state = getCurrentEpoch result + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      have kept := Run.getAttestingSet_kept lookahead three rest' pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [eq, writtenOk'] at kept
      rw [eq]
      -- The source's voters in both cores.
      let S' := S.filter (· ∈ written.core.data.toList)
      have second := removed' S' ((Finset.filter_subset _ _).trans voters)
        (fun v member => (Finset.mem_filter.mp member).2)
      have bound := stake_omitted_le_of_core pq nextOk (sourceVoters source)
        Finset.subset_union_left (getActiveValidatorIndices state (getCurrentEpoch result + 2))
        (S.filter (· ∉ written.core.data.toList) ∪ S'.filter (· ∉ written'.core.data.toList))
        fun v voter core omitted => by
          by_cases stays : v ∈ written.core.data.toList
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, stays⟩,
                fun stays' => ?_⟩)
            exact omitted ((mem_getActiveValidatorIndices_of_held pq kept).mpr (.inl stays'))
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, stays⟩)
      have union := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
        (S.filter (· ∉ written.core.data.toList)) (S'.filter (· ∉ written'.core.data.toList))
      omega

/-- **The near window bound from `c + 1`, over the voters of a fresh source**.

The voters are those of `c` and `c + 1`, and the state's epoch `e` is from `c + 1` to `c + 3`.

Those that the state omits from its set of `e` weigh at most `attesterOmitted`.

That set alone is the reference of a full epoch of a PQ committee window. -/
theorem Run.windowOmittedAt_le_attesterOmitted {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {e : Epoch} (atState : getCurrentEpoch state = e)
    (low : (getCurrentEpoch source).toNat + 1 ≤ e.toNat)
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ windowVoters source | v ∉ getActiveValidatorIndices state e} ≤
      attesterOmitted source opening churn departed fall := by
  obtain ⟨next, nextOk⟩ := nextHeld
  have total : attesterOmitted source opening churn departed fall =
      turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
        orbitStakeAt source (getCurrentEpoch source + 1) +
        2 * (opening + churn + 2 * departed + fall) := by
    simp only [attesterOmitted, pq, ↓reduceIte]
  rw [total]
  subst atState
  have eLt := (getCurrentEpoch state).toNat_lt
  have c1 : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have c2 : (getCurrentEpoch source + 1 + 1).toNat = (getCurrentEpoch source).toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, c1, Nat.mod_eq_of_lt (by omega)]
  -- The epoch of the state is `c + 1`, `c + 2` or `c + 3`.
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 2) with
    early | late
  · -- At `c + 1` the state holds the source's set of `c + 1`, which omits the turnover.
    have eq : getCurrentEpoch state = getCurrentEpoch source + 1 :=
      UInt64.toNat_inj.mp (by omega)
    have kept := Run.getAttestingSet_kept lookahead three run pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
      (fun _ _ _ => by dsimp only at *; omega) le_rfl
    rw [getActiveValidatorIndices_eq_of_sets pq kept]
    dsimp only
    rw [eq]
    -- A window voter outside the set of `c + 1` is a voter of `c`.
    have covered : {v ∈ windowVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} ⊆
        {v ∈ sourceVoters source |
          v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} := by
      intro v member
      obtain ⟨inW, gone⟩ := Finset.mem_filter.mp member
      rcases Finset.mem_union.mp inW with voter | later
      · exact Finset.mem_filter.mpr ⟨voter, gone⟩
      · exact absurd (List.mem_toFinset.mp later) gone
    have mono := stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat) covered
    unfold turnoverNext
    omega
  · -- From `c + 2` on, the updates of the run remove the omitted core voters.
    -- The update at the end of `c` writes the set of `c + 2`.
    obtain ⟨result, previous, written, previousOk, writtenOk, resultEpoch, fits, reachResult,
      ⟨rest⟩, removed⟩ := Run.windowUpdate lookahead three pq ⟨.nil⟩ run (by omega)
        (by dsimp only; omega) openings churns departs falls clean sized nodup
    rw [nextOk] at previousOk
    obtain rfl : next = previous := Except.ok.inj previousOk
    have c2' : (getCurrentEpoch source + 2).toNat = (getCurrentEpoch source).toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    -- The source's voters in the core of `c + 1`.
    let S := (windowVoters source).filter (· ∈ next.core.data.toList)
    have voters : S ⊆ windowVoters source := Finset.filter_subset _ _
    have inside : ∀ v ∈ S, v ∈ next.core.data.toList := fun v member =>
      (Finset.mem_filter.mp member).2
    have first := removed S voters inside
    rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 3) with
      atTwo | atThree
    · -- At `c + 2` the state holds the set that the first update writes.
      have eq : getCurrentEpoch state = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by omega)
      have kept := Run.getAttestingSet_kept lookahead three rest pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [eq, writtenOk] at kept
      rw [eq]
      have bound := stake_omitted_le_of_core pq nextOk (windowVoters source)
        subset_rfl (getActiveValidatorIndices state (getCurrentEpoch source + 2))
        (S.filter (· ∉ written.core.data.toList)) fun v voter core omitted => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, fun stays => ?_⟩
          exact omitted ((mem_getActiveValidatorIndices_of_held pq kept).mpr (.inl stays))
      omega
    · -- At `c + 3` the state holds the set that the second update writes, from the first's core.
      obtain ⟨result', previous', written', previousOk', writtenOk', resultEpoch', -, -, ⟨rest'⟩,
        removed'⟩ := Run.windowUpdate lookahead three pq reachResult rest (by omega)
          (by dsimp only; omega) openings churns departs falls clean sized nodup
      have resultNext : getCurrentEpoch result + 1 = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, UInt64.toNat_one,
          Nat.mod_eq_of_lt (by omega)]; omega)
      rw [resultNext, writtenOk] at previousOk'
      obtain rfl : written = previous' := Except.ok.inj previousOk'
      have eq : getCurrentEpoch state = getCurrentEpoch result + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      have kept := Run.getAttestingSet_kept lookahead three rest' pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [eq, writtenOk'] at kept
      rw [eq]
      -- The source's voters in both cores.
      let S' := S.filter (· ∈ written.core.data.toList)
      have second := removed' S' ((Finset.filter_subset _ _).trans voters)
        (fun v member => (Finset.mem_filter.mp member).2)
      have bound := stake_omitted_le_of_core pq nextOk (windowVoters source)
        subset_rfl (getActiveValidatorIndices state (getCurrentEpoch result + 2))
        (S.filter (· ∉ written.core.data.toList) ∪ S'.filter (· ∉ written'.core.data.toList))
        fun v voter core omitted => by
          by_cases stays : v ∈ written.core.data.toList
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, stays⟩,
                fun stays' => ?_⟩)
            exact omitted ((mem_getActiveValidatorIndices_of_held pq kept).mpr (.inl stays'))
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨voter, core⟩, stays⟩)
      have union := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
        (S.filter (· ∉ written.core.data.toList)) (S'.filter (· ∉ written'.core.data.toList))
      omega

/-- **The near window bound over the voters of a fresh source.**

The voters are those of `c` and `c + 1` (`windowVoters`).

Those that a reached state omits from its sets of `e` and `e + 1` weigh at most `attesterOmitted`.

The run reserves are the same.

A fresh state counts `set(e) ∪ set(e + 1)` for fork choice, so this is its fall.

At `c` the state holds both sets of the source.

From `c + 1` on, it bounds omission from the set of `e` alone.

`Run.omitted_le_attesterOmitted` does the same. -/
theorem Run.windowOmitted_le_attesterOmitted {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {e : Epoch} (atState : getCurrentEpoch state = e)
    (low : (getCurrentEpoch source).toNat ≤ e.toNat)
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ windowVoters source | v ∉ getActiveValidatorIndices state e ∧
          v ∉ getActiveValidatorIndices state (e + 1)} ≤
      attesterOmitted source opening churn departed fall := by
  obtain ⟨next, nextOk⟩ := nextHeld
  subst atState
  -- The epoch of the state is `c`, or from `c + 1` on.
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
    same | onward
  · -- At `c` the state holds the source's sets of `c` and `c + 1`, so nothing is omitted.
    have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
    have keptNow := Run.getAttestingSet_kept lookahead three run pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch source)
      (fun _ _ _ => by dsimp only at *; omega) le_rfl
    have keptNext := Run.getAttestingSet_kept lookahead three run pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch source + 1)
      (fun _ _ _ => by dsimp only at *; omega) le_rfl
    rw [eq, getActiveValidatorIndices_eq_of_sets pq keptNow,
      getActiveValidatorIndices_eq_of_sets pq keptNext]
    dsimp only
    have empty : {v ∈ windowVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source) ∧
          v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} = ∅ := by
      apply Finset.filter_false_of_mem
      intro v member gone
      rcases Finset.mem_union.mp member with now | later
      · exact gone.1 (List.mem_toFinset.mp now)
      · exact gone.2 (List.mem_toFinset.mp later)
    rw [empty]
    simp [stake]
  · -- From `c + 1` on, omission from the epoch's set alone is bounded.
    refine Nat.le_trans (stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat)
      (T := {v ∈ windowVoters source | v ∉ getActiveValidatorIndices state (getCurrentEpoch state)})
      fun v member => by
        obtain ⟨inW, gone, -⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨inW, gone⟩) ?_
    exact Run.windowOmittedAt_le_attesterOmitted lookahead three pq run ⟨next, nextOk⟩ rfl onward
      high room openings churns departs falls clean sized nodup

/-! ## The core-to-core form -/

/-- The core turnover at `c + 1`: the source's core of `c` that its core of `c + 1` omits.

It is read exactly at the source.

It is 0 before PQ, and 0 when the source does not hold both sets.

The update at the end of `c - 1` wrote the core of `c + 1`, before the source.

So no reserve of the window pays for it, in the stale-source case. -/
def coreTurnoverNext (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq (getCurrentEpoch source),
      getAttestingSet source pq (getCurrentEpoch source + 1) with
    | .ok now, .ok next =>
      stake (fun v => balanceAt source v.toNat)
        {v ∈ now.core.data.toList.toFinset | v ∉ next.core.data.toList}
    | _, _ => 0
  else 0

/-- The source's core omissions over the near window `c .. c + 3`, with the window's run reserves.

From PQ the fork choice counts only the core of the source, so no orbit stake is charged here.

`coreTurnoverNext` pays for a core member of `c` that the core of `c + 1` lacks.

The two updates of the window pay for the rest: opening balance, churn, departed stake and fall.

It bounds every core omission, exits included (`Run.coreOmittedAt_le_nonExitOmitted`).

It is 0 before PQ, where every omission is an exit.

So readers keep their pre-PQ text through `nonExitOmitted_of_lt`. -/
def nonExitOmitted (source : BeaconState preset fork) (opening churn departed fall : ℕ) : ℕ :=
  if .pq ≤ fork then
    coreTurnoverNext source + 2 * (opening + churn + 2 * departed + fall)
  else 0

/-- Before PQ there is no non-exit omission. -/
theorem nonExitOmitted_of_lt (before : fork < .pq) (source : BeaconState preset fork)
    (opening churn departed fall : ℕ) :
    nonExitOmitted source opening churn departed fall = 0 := by
  have late : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [nonExitOmitted, late, ↓reduceIte]

/-- **The near window bound, core to core, for stale reads.**

Take the source's core of `c`, and a state that a run reaches at an epoch `e` of the window.

The part of that core outside the state's core weighs at most the core turnover and two budgets.

The run reserves are the same. -/
theorem Run.coreOmitted_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    {now next final : AttestingSet preset}
    (nowOk : getAttestingSet source pq (getCurrentEpoch source) = .ok now)
    (nextOk : getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    (finalOk : getAttestingSet state pq (getCurrentEpoch state) = .ok final)
    (low : (getCurrentEpoch source).toNat ≤ (getCurrentEpoch state).toNat)
    (high : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ now.core.data.toList.toFinset | v ∉ final.core.data.toList} ≤
      coreTurnoverNext source + 2 * (opening + churn + 2 * departed + fall) := by
  have turnover : coreTurnoverNext source = stake (fun v => balanceAt source v.toNat)
      {v ∈ now.core.data.toList.toFinset | v ∉ next.core.data.toList} := by
    simp only [coreTurnoverNext, pq, ↓reduceDIte, nowOk, nextOk]
  rw [turnover]
  set K := now.core.data.toList.toFinset
  -- The source's core of `c` is among its voters.
  have voters : K ⊆ windowVoters source := fun v member =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr
      ((mem_getActiveValidatorIndices_of_held pq nowOk).mpr (.inl (List.mem_toFinset.mp member))))
  have c1 : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have union := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 2) with
    early | late
  · have kept := Run.getAttestingSet_kept lookahead three run pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
      (fun _ _ _ => by dsimp only at *; omega) le_rfl
    dsimp only at kept
    rw [finalOk] at kept
    rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
      same | onward
    · -- At `c` the core is the source's.
      have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
      rw [eq, nowOk] at kept
      obtain rfl : final = now := Except.ok.inj kept
      have empty : {v ∈ K | v ∉ final.core.data.toList} = ∅ :=
        Finset.filter_false_of_mem fun v member gone => gone (List.mem_toFinset.mp member)
      rw [empty]
      simp [stake]
    · -- At `c + 1` it is the source's core of `c + 1`.
      have eq : getCurrentEpoch state = getCurrentEpoch source + 1 :=
        UInt64.toNat_inj.mp (by omega)
      rw [eq, nextOk] at kept
      obtain rfl : final = next := Except.ok.inj kept
      omega
  · obtain ⟨result, previous, written, previousOk, writtenOk, resultEpoch, fits, reachResult,
      ⟨rest⟩, removed⟩ := Run.windowUpdate lookahead three pq ⟨.nil⟩ run (by omega)
        (by dsimp only; omega) openings churns departs falls clean sized nodup
    rw [nextOk] at previousOk
    obtain rfl : next = previous := Except.ok.inj previousOk
    let S := K.filter (· ∈ next.core.data.toList)
    have inS : S ⊆ windowVoters source := (Finset.filter_subset _ _).trans voters
    have first := removed S inS fun v member => (Finset.mem_filter.mp member).2
    have stayed : ∀ v ∈ K, v ∉ final.core.data.toList → v ∉ next.core.data.toList ∨ v ∈ S :=
      fun v member _ => by
        by_cases core : v ∈ next.core.data.toList
        · exact .inr (Finset.mem_filter.mpr ⟨member, core⟩)
        · exact .inl core
    rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 3) with
      atTwo | atThree
    · have eq : getCurrentEpoch state = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega)
      have kept := Run.getAttestingSet_kept lookahead three rest pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [finalOk, eq, writtenOk] at kept
      obtain rfl : final = written := Except.ok.inj kept
      have covered : {v ∈ K | v ∉ final.core.data.toList} ⊆
          {v ∈ K | v ∉ next.core.data.toList} ∪ S.filter (· ∉ final.core.data.toList) := by
        intro v member
        obtain ⟨inK, gone⟩ := Finset.mem_filter.mp member
        rcases stayed v inK gone with out | inS'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inK, out⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inS', gone⟩)
      have mono := stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat) covered
      have := union {v ∈ K | v ∉ next.core.data.toList} (S.filter (· ∉ final.core.data.toList))
      omega
    · obtain ⟨result', previous', written', previousOk', writtenOk', resultEpoch', -, -, ⟨rest'⟩,
        removed'⟩ := Run.windowUpdate lookahead three pq reachResult rest (by omega)
          (by dsimp only; omega) openings churns departs falls clean sized nodup
      have resultNext : getCurrentEpoch result + 1 = getCurrentEpoch source + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, UInt64.toNat_one,
          UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      rw [resultNext, writtenOk] at previousOk'
      obtain rfl : written = previous' := Except.ok.inj previousOk'
      have eq : getCurrentEpoch state = getCurrentEpoch result + 2 :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      have kept := Run.getAttestingSet_kept lookahead three rest' pq pq
        (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
        (fun _ low _ => by dsimp only at low; omega) le_rfl
      dsimp only at kept
      rw [finalOk, eq, writtenOk'] at kept
      obtain rfl : final = written' := Except.ok.inj kept
      let S' := S.filter (· ∈ written.core.data.toList)
      have second := removed' S' ((Finset.filter_subset _ _).trans inS)
        (fun v member => (Finset.mem_filter.mp member).2)
      have covered : {v ∈ K | v ∉ final.core.data.toList} ⊆
          {v ∈ K | v ∉ next.core.data.toList} ∪
            (S.filter (· ∉ written.core.data.toList) ∪
              S'.filter (· ∉ final.core.data.toList)) := by
        intro v member
        obtain ⟨inK, gone⟩ := Finset.mem_filter.mp member
        rcases stayed v inK gone with out | inS'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inK, out⟩)
        · by_cases mid : v ∈ written.core.data.toList
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inS', mid⟩, gone⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨inS', mid⟩))
      have mono := stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat) covered
      have := union {v ∈ K | v ∉ next.core.data.toList}
        (S.filter (· ∉ written.core.data.toList) ∪ S'.filter (· ∉ final.core.data.toList))
      have := union (S.filter (· ∉ written.core.data.toList))
        (S'.filter (· ∉ final.core.data.toList))
      omega

/-- **The near window bound for the core of the source, against a whole set.**

A run from the source reaches a state at an epoch `e` of the window `c .. c + 3`.

The part of the source's core outside the state's set of `e` weighs at most `nonExitOmitted`.

A core member that the later draw puts in the orbit still attests, so it is not omitted. -/
theorem Run.coreOmittedAt_le_nonExitOmitted {config : Config} {checks : SignatureChecks}
    -- The preset draws seeds one epoch ahead and holds the attesting sets of three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    -- The source holds the sets of the window of its epoch, so each state of the run does.
    (ring : RingHolds source (getCurrentEpoch source).toNat)
    {now : AttestingSet preset}
    -- The attesting set of the source at its own epoch is `now`.
    (nowOk : getAttestingSet source pq (getCurrentEpoch source) = .ok now)
    -- The state is at epoch `e`.
    {e : Epoch} (atState : getCurrentEpoch state = e)
    -- That epoch is not before the source's epoch.
    (low : (getCurrentEpoch source).toNat ≤ e.toNat)
    -- It is at most three epochs after it.
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    -- The source's core members outside the state's set of `e` hold at most the reserve.
    stake (fun v => balanceAt source v.toNat)
        {v ∈ now.core.data.toList.toFinset | v ∉ getActiveValidatorIndices state e} ≤
      nonExitOmitted source opening churn departed fall := by
  subst atState
  have c1 : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨next, nextOk⟩ := (ring pq (getCurrentEpoch source + 1)).mpr ⟨by omega, by omega⟩
  obtain ⟨final, finalOk⟩ := (run.ringHolds lookahead three ring pq (getCurrentEpoch state)).mpr
    ⟨Nat.le_succ _, Nat.le_succ _⟩
  have core := Run.coreOmitted_le lookahead three pq run nowOk nextOk finalOk low high room
    openings churns departs falls clean sized nodup
  simp only [nonExitOmitted, pq, ↓reduceIte]
  refine Nat.le_trans (stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat)
    fun v member => ?_) core
  obtain ⟨inCore, gone⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨inCore, fun stays =>
    gone ((mem_getActiveValidatorIndices_of_held pq finalOk).mpr (.inl stays))⟩

/-! ## The window to `c + 4`

`justifiedRun_of_sourceOnParentChain` reaches states up to `c + 4`.

So the stale-source reserves read the window to there.

The update at the end of `c + 2` writes the set of `c + 4`, a third update within the same budgets.
-/

/-- One more update of the chain.

A state `r` reached from the source holds `W` for the epoch after its own.

A set `removed` holds every voter of `V` in the source's core of `c + 1` that `W`'s core omits.

The update at `r`'s epoch writes `W'`, and the new `removed` grows by at most one budget. -/
private theorem Run.chainNext {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source r state : BeaconState preset fork}
    (reach : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, r⟩))
    (rest : Run config checks ⟨fork, r⟩ ⟨fork, state⟩)
    (rEpoch : (getCurrentEpoch r).toNat ≤ (getCurrentEpoch source).toNat + 2)
    (past : (getCurrentEpoch r).toNat + 1 < (getCurrentEpoch state).toNat)
    {next W : AttestingSet preset}
    (held : getAttestingSet r pq (getCurrentEpoch r + 1) = .ok W)
    {V removed : Finset ValidatorIndex} (window : V ⊆ windowVoters source)
    (charged : ∀ v ∈ V, v ∈ next.core.data.toList → v ∉ W.core.data.toList → v ∈ removed)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    ∃ (r' : BeaconState preset fork) (W' : AttestingSet preset) (removed' : Finset ValidatorIndex),
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, r'⟩) ∧
      Nonempty (Run config checks ⟨fork, r'⟩ ⟨fork, state⟩) ∧
      (getCurrentEpoch r').toNat = (getCurrentEpoch r).toNat + 1 ∧
      getAttestingSet r' pq (getCurrentEpoch r' + 1) = .ok W' ∧
      (∀ v ∈ V, v ∈ next.core.data.toList → v ∉ W'.core.data.toList → v ∈ removed') ∧
      stake (fun v => balanceAt source v.toNat) removed' ≤
        stake (fun v => balanceAt source v.toNat) removed +
          (opening + churn + 2 * departed + fall) := by
  obtain ⟨result, previous, written, previousOk, writtenOk, resultEpoch, fits, reachResult,
    ⟨rest'⟩, bound⟩ := Run.windowUpdate lookahead three pq reach rest rEpoch (by dsimp only; omega)
      openings churns departs falls clean sized nodup
  rw [held] at previousOk
  obtain rfl : W = previous := Except.ok.inj previousOk
  have nextEq : getCurrentEpoch result + 1 = getCurrentEpoch r + 2 :=
    UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_add,
        show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega)
  let S := V.filter (· ∈ W.core.data.toList)
  have more := bound S ((Finset.filter_subset _ _).trans window)
    fun v member => (Finset.mem_filter.mp member).2
  refine ⟨result, written, removed ∪ S.filter (· ∉ written.core.data.toList), reachResult,
    ⟨rest'⟩, resultEpoch, by rw [nextEq]; exact writtenOk, fun v inV core gone => ?_, ?_⟩
  · by_cases stays : v ∈ W.core.data.toList
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inV, stays⟩, gone⟩)
    · exact Finset.mem_union_left _ (charged v inV core stays)
  · have := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat) removed
      (S.filter (· ∉ written.core.data.toList))
    omega

/-- A state reached from the source at an epoch `e` from `c + 1` to `c + 4` holds a set at `e`.

Among the voters `V` in the source's core of `c + 1`, its core omits only voters of `removed`.

The set `removed` weighs at most `e - c - 1` budgets. -/
private theorem Run.chainTo {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {next : AttestingSet preset}
    (nextOk : getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    (low : (getCurrentEpoch source).toNat + 1 ≤ (getCurrentEpoch state).toNat)
    (high : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {V : Finset ValidatorIndex} (window : V ⊆ windowVoters source)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    ∃ (final : AttestingSet preset) (removed : Finset ValidatorIndex),
      getAttestingSet state pq (getCurrentEpoch state) = .ok final ∧
      (∀ v ∈ V, v ∈ next.core.data.toList → v ∉ final.core.data.toList → v ∈ removed) ∧
      stake (fun v => balanceAt source v.toNat) removed ≤
        ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1) *
          (opening + churn + 2 * departed + fall) := by
  -- The last state of the chain at the epoch before the state's holds the state's set.
  have finish : ∀ {r : BeaconState preset fork} {W : AttestingSet preset},
      Run config checks ⟨fork, r⟩ ⟨fork, state⟩ →
      (getCurrentEpoch r).toNat + 1 = (getCurrentEpoch state).toNat →
      getAttestingSet r pq (getCurrentEpoch r + 1) = .ok W →
      getAttestingSet state pq (getCurrentEpoch state) = .ok W := by
    intro r W tail atNext held
    have eq : getCurrentEpoch state = getCurrentEpoch r + 1 :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by omega)]; omega)
    have kept := Run.getAttestingSet_kept lookahead three tail pq pq
      (hi := (getCurrentEpoch state).toNat) (e := getCurrentEpoch state)
      (fun _ lo _ => by dsimp only at lo; omega) le_rfl
    dsimp only at kept
    rw [kept, eq]
    exact held
  have empty : ∀ v ∈ V, v ∈ next.core.data.toList → v ∉ next.core.data.toList →
      v ∈ (∅ : Finset ValidatorIndex) := fun _ _ core gone => absurd core gone
  have c1 : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 2) with
    one | more
  · exact ⟨next, ∅, finish run (by omega) nextOk, empty, by simp [stake]⟩
  obtain ⟨r1, W1, removed1, reach1, ⟨rest1⟩, epoch1, held1, charged1, bound1⟩ :=
    Run.chainNext lookahead three pq ⟨.nil⟩ run (by omega) (by omega) nextOk window empty
      openings churns departs falls clean sized nodup
  have zero : stake (fun v : ValidatorIndex => balanceAt source v.toNat) ∅ = 0 := by simp [stake]
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 3) with
    two | more
  · refine ⟨W1, removed1, finish rest1 (by omega) held1, charged1, ?_⟩
    have : (getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1 = 1 := by omega
    rw [this]
    omega
  obtain ⟨r2, W2, removed2, reach2, ⟨rest2⟩, epoch2, held2, charged2, bound2⟩ :=
    Run.chainNext lookahead three pq reach1 rest1 (by omega) (by omega) held1 window charged1
      openings churns departs falls clean sized nodup
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 4) with
    three' | four
  · refine ⟨W2, removed2, finish rest2 (by omega) held2, charged2, ?_⟩
    have : (getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1 = 2 := by omega
    rw [this]
    omega
  obtain ⟨r3, W3, removed3, -, ⟨rest3⟩, epoch3, held3, charged3, bound3⟩ :=
    Run.chainNext lookahead three pq reach2 rest2 (by omega) (by omega) held2 window charged2
      openings churns departs falls clean sized nodup
  refine ⟨W3, removed3, finish rest3 (by omega) held3, charged3, ?_⟩
  have : (getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1 = 3 := by omega
  rw [this]
  omega

/-- The source's omissions over the window `c .. c + 4`, with three update budgets.

It is `attesterOmitted` with the budgets of the updates at the end of `c`, `c + 1` and `c + 2`.

It is 0 before PQ. -/
def attesterOmittedFour (source : BeaconState preset fork) (opening churn departed fall : ℕ) :
    ℕ :=
  if .pq ≤ fork then
    turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
      orbitStakeAt source (getCurrentEpoch source + 1) +
      3 * (opening + churn + 2 * departed + fall)
  else 0

/-- Before PQ there is no non-exit omission. -/
theorem attesterOmittedFour_of_lt (before : fork < .pq) (source : BeaconState preset fork)
    (opening churn departed fall : ℕ) :
    attesterOmittedFour source opening churn departed fall = 0 := by
  have late : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [attesterOmittedFour, late, ↓reduceIte]

/-- At `c` a reached state holds the source's sets of `c` and `c + 1`. -/
private theorem Run.sets_at_start {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (same : getCurrentEpoch state = getCurrentEpoch source) (e : Epoch) :
    getAttestingSet state pq e = getAttestingSet source pq e :=
  Run.getAttestingSet_kept lookahead three run pq pq (hi := (getCurrentEpoch state).toNat)
    (fun _ lo hi => by dsimp only at lo; rw [same] at hi; omega) le_rfl

/-- **The near window bound to `c + 4` from PQ**.

It is `Run.omitted_le_attesterOmitted` over one more epoch and one more update. -/
theorem Run.omitted_le_attesterOmittedFour {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {e : Epoch} (atState : getCurrentEpoch state = e)
    (low : (getCurrentEpoch source).toNat ≤ e.toNat)
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 4)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ sourceVoters source | v ∉ getActiveValidatorIndices state e} ≤
      attesterOmittedFour source opening churn departed fall := by
  obtain ⟨next, nextOk⟩ := nextHeld
  have total : attesterOmittedFour source opening churn departed fall =
      turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
        orbitStakeAt source (getCurrentEpoch source + 1) +
        3 * (opening + churn + 2 * departed + fall) := by
    simp only [attesterOmittedFour, pq, ↓reduceIte]
  rw [total]
  subst atState
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
    same | onward
  · -- At `c` nothing is omitted.
    have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
    rw [getActiveValidatorIndices_eq_of_sets pq (Run.sets_at_start lookahead three pq run eq _),
      eq]
    have empty : {v ∈ sourceVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source)} = ∅ :=
      Finset.filter_false_of_mem fun v member gone => gone (List.mem_toFinset.mp member)
    rw [empty]
    simp [stake]
  · obtain ⟨final, removed, finalOk, charged, bound⟩ := Run.chainTo lookahead three pq run nextOk
      onward high room (V := sourceVoters source) Finset.subset_union_left
      openings churns departs falls clean sized nodup
    have omitted := stake_omitted_le_of_core pq nextOk (sourceVoters source)
      Finset.subset_union_left (getActiveValidatorIndices state (getCurrentEpoch state)) removed
      fun v voter core gone => charged v voter core fun stays =>
        gone ((mem_getActiveValidatorIndices_of_held pq finalOk).mpr (.inl stays))
    have three' : ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1) *
        (opening + churn + 2 * departed + fall) ≤ 3 * (opening + churn + 2 * departed + fall) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The near window bound to `c + 4` over the voters of a fresh source**.

It is `Run.windowOmitted_le_attesterOmitted` over one more epoch and one more update. -/
theorem Run.windowOmitted_le_attesterOmittedFour {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {e : Epoch} (atState : getCurrentEpoch state = e)
    (low : (getCurrentEpoch source).toNat ≤ e.toNat)
    (high : e.toNat ≤ (getCurrentEpoch source).toNat + 4)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ windowVoters source | v ∉ getActiveValidatorIndices state e ∧
          v ∉ getActiveValidatorIndices state (e + 1)} ≤
      attesterOmittedFour source opening churn departed fall := by
  obtain ⟨next, nextOk⟩ := nextHeld
  have total : attesterOmittedFour source opening churn departed fall =
      turnoverNext source + orbitStakeAt source (getCurrentEpoch source) +
        orbitStakeAt source (getCurrentEpoch source + 1) +
        3 * (opening + churn + 2 * departed + fall) := by
    simp only [attesterOmittedFour, pq, ↓reduceIte]
  rw [total]
  subst atState
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
    same | onward
  · -- At `c` the state holds the source's sets of `c` and `c + 1`, so nothing is omitted.
    have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
    rw [getActiveValidatorIndices_eq_of_sets pq (Run.sets_at_start lookahead three pq run eq _),
      getActiveValidatorIndices_eq_of_sets pq (Run.sets_at_start lookahead three pq run eq _), eq]
    have empty : {v ∈ windowVoters source |
        v ∉ getActiveValidatorIndices source (getCurrentEpoch source) ∧
          v ∉ getActiveValidatorIndices source (getCurrentEpoch source + 1)} = ∅ := by
      apply Finset.filter_false_of_mem
      intro v member gone
      rcases Finset.mem_union.mp member with now | later
      · exact gone.1 (List.mem_toFinset.mp now)
      · exact gone.2 (List.mem_toFinset.mp later)
    rw [empty]
    simp [stake]
  · -- From `c + 1` on, omission from the epoch's set alone is bounded.
    refine Nat.le_trans (stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat)
      (T := {v ∈ windowVoters source | v ∉ getActiveValidatorIndices state (getCurrentEpoch state)})
      fun v member => by
        obtain ⟨inW, gone, -⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨inW, gone⟩) ?_
    obtain ⟨final, removed, finalOk, charged, bound⟩ := Run.chainTo lookahead three pq run nextOk
      onward high room (V := windowVoters source) subset_rfl openings churns departs falls clean
      sized nodup
    have omitted := stake_omitted_le_of_core pq nextOk (windowVoters source) subset_rfl
      (getActiveValidatorIndices state (getCurrentEpoch state)) removed
      fun v voter core gone => charged v voter core fun stays =>
        gone ((mem_getActiveValidatorIndices_of_held pq finalOk).mpr (.inl stays))
    have three' : ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1) *
        (opening + churn + 2 * departed + fall) ≤ 3 * (opening + churn + 2 * departed + fall) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The near window bound to `c + 4`, core to core**.

It is `Run.coreOmitted_le` over one more epoch and one more update. -/
theorem Run.coreOmitted_le_four {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    {now next final : AttestingSet preset}
    (nowOk : getAttestingSet source pq (getCurrentEpoch source) = .ok now)
    (nextOk : getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    (finalOk : getAttestingSet state pq (getCurrentEpoch state) = .ok final)
    (low : (getCurrentEpoch source).toNat ≤ (getCurrentEpoch state).toNat)
    (high : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {opening churn departed fall : ℕ} {J : Set ValidatorIndex}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks J source departed)
    (falls : RunUpdateFallWithin config checks J source fall)
    -- No honest validator is slashed in the last state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ now.core.data.toList.toFinset | v ∉ final.core.data.toList} ≤
      coreTurnoverNext source + 3 * (opening + churn + 2 * departed + fall) := by
  have turnover : coreTurnoverNext source = stake (fun v => balanceAt source v.toNat)
      {v ∈ now.core.data.toList.toFinset | v ∉ next.core.data.toList} := by
    simp only [coreTurnoverNext, pq, ↓reduceDIte, nowOk, nextOk]
  rw [turnover]
  set K := now.core.data.toList.toFinset
  have voters : K ⊆ windowVoters source := fun v member =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr
      ((mem_getActiveValidatorIndices_of_held pq nowOk).mpr (.inl (List.mem_toFinset.mp member))))
  rcases Nat.lt_or_ge (getCurrentEpoch state).toNat ((getCurrentEpoch source).toNat + 1) with
    same | onward
  · -- At `c` the core is the source's.
    have eq : getCurrentEpoch state = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
    have kept := Run.sets_at_start lookahead three pq run eq (getCurrentEpoch state)
    rw [finalOk, eq, nowOk] at kept
    obtain rfl : final = now := Except.ok.inj kept
    have empty : {v ∈ K | v ∉ final.core.data.toList} = ∅ :=
      Finset.filter_false_of_mem fun v member gone => gone (List.mem_toFinset.mp member)
    rw [empty]
    simp [stake]
  · obtain ⟨final', removed, finalOk', charged, bound⟩ := Run.chainTo lookahead three pq run
      nextOk onward high room voters openings churns departs falls clean sized nodup
    rw [finalOk] at finalOk'
    obtain rfl : final = final' := Except.ok.inj finalOk'
    have covered : {v ∈ K | v ∉ final.core.data.toList} ⊆
        {v ∈ K | v ∉ next.core.data.toList} ∪ removed := by
      intro v member
      obtain ⟨inK, gone⟩ := Finset.mem_filter.mp member
      by_cases core : v ∈ next.core.data.toList
      · exact Finset.mem_union_right _ (charged v inK core gone)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inK, core⟩)
    have mono := stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat) covered
    have := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
      {v ∈ K | v ∉ next.core.data.toList} removed
    have three' : ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat - 1) *
        (opening + churn + 2 * departed + fall) ≤ 3 * (opening + churn + 2 * departed + fall) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end EthLib.Consensus.Models.Network
