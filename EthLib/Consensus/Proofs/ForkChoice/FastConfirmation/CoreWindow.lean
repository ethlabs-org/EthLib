module

public import EthLib.Consensus.Proofs.CoreDisplacement
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the core terms of the near window, read over the runs from a source

From PQ a source voter can leave a later attesting set with no exit (r832).
`CoreDisplacement` bounds what one `update_core` removes, in the effective balances of the state
that it updates.
The window weighs the omitted voters at the source, so each removal carries to the source's
weights at the cost of the effective-balance drift between the two states.

This file names that drift over the runs from the source within four epochs, the same states
that `RunFallWithin` of `MarginDrift` reads, and carries a bound charged at a reached state back
to the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The validators active at the source's current epoch: `activeVoters` of
`HistoricalStatements`, by definition. -/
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

/-- An assumption on the runs from a source: the source's voters lose at most `fall` of
effective balance, together, by any state that the runs reach within four epochs (r832).

It asks of the same states as `RunFallWithin`. Unlike it, it counts every voter of the source,
slashed or not in the later state, since the window omits both. -/
def RunEffectiveFallWithin (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    balanceDrift source state (sourceVoters source) ≤ fall

/-- A bound charged at a state that a run reaches within four epochs carries to the source's
weights: each set of source voters weighs at the source at most its weight there plus `fall`. -/
theorem stake_source_le_add_fall {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} {fall : ℕ}
    (falls : RunEffectiveFallWithin config checks source fall)
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    {S : Finset ValidatorIndex} (voters : S ⊆ sourceVoters source) :
    stake (fun v => balanceAt source v.toNat) S ≤
      stake (effectiveBalanceNat state) S + fall := by
  have carried := stake_le_add_drift source state S
  have dropped := (balanceDrift_mono source state voters).trans (falls state run gap)
  have weights : stake (effectiveBalanceNat source) S =
      stake (fun v => balanceAt source v.toNat) S := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

/-- The turnover at `c + 1`: the stake of the source voters that the next epoch's indices, as the
source holds them, omit (r832 (b)).

From PQ the attesting set of `c + 1` was fixed at the end of `c - 1`, so the source holds it and
this is the exact difference of the two sets, as `MarginDrift` reads the gap-one case. It
includes the voters whose exit falls at `c + 1`. -/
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

/-- From PQ a run keeps each registered source validator registered, with its assigned activation
and exit epochs (r832 (c)).

So a validator activated by the source's epoch is still activated by every later epoch, as
`stake_leftCandidates_le` asks at each update. -/
theorem Run.sourceValidator_kept {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} (pq : .pq ≤ fork)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) {v : ValidatorIndex}
    {validator : Validator} (read : source.validators.data[v.toNat]? = some validator)
    (assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ later, state.validators.data[v.toNat]? = some later ∧
      later.activationEpoch = validator.activationEpoch ∧
      (validator.exitEpoch ≠ FAR_FUTURE_EPOCH → later.exitEpoch = validator.exitEpoch) := by
  obtain ⟨later, found, step⟩ := (run.registryLifecycle_of_pq pq).validators _ _ read
  exact ⟨later, found, step.activationEpoch assigned, step.exitEpoch⟩

/-- From PQ, a set of source validators each registered and activated by the source's epoch stays
registered and activated by any later epoch along a run (r832 (c)). -/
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

/-! ## The sets that a run keeps

The update at epoch `E` writes the set of `E + 2` over one slot of the ring of three. Every set of
another residue is read as before, so the source's set of `c + 1` holds up to epoch `c + 2`. -/

/-- The update at an epoch keeps every set read whose slot it does not write. -/
theorem getAttestingSet_processAttestingSetUpdate_of_ne {config : Config}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) {e : Epoch}
    (other : e.toNat % 3 ≠ ((getCurrentEpoch state).toNat + 2) % 3) :
    getAttestingSet after pq e = getAttestingSet state pq e := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := updateCore_spec coreOk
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

/-- From PQ, a slot between epochs `c` and `c + 2` keeps the set read of `c + 1`.

A slot that runs an epoch ends at most at `c + 2`, so its update writes `c + 3` at most, over the
slot of `c`. -/
theorem getAttestingSet_advanceSlot_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) {c : ℕ} {e : Epoch}
    (next : e.toNat = c + 1) (low : c ≤ (getCurrentEpoch state).toNat)
    (high : (getCurrentEpoch after).toNat ≤ c + 2) :
    getAttestingSet after pq e = getAttestingSet state pq e := by
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat after
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSlot : run.cached.slot = state.slot := by rw [cachedEq]
  have cached : SetsKept state run.cached := by rw [cachedEq]; exact .of_eq
  have nextSlot := run.next_toNat
  have resultSlot : run.result.slot = run.next := rfl
  obtain ⟨last, epochedOk⟩ | ⟨-, same⟩ := epochIfLast_cases run.epochedOk
  · -- The epoch ran, so the result's epoch is one more than the state's.
    have divides : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat := by
      have := congrArg UInt64.toNat last
      rw [UInt64.toNat_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    have moved : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      rw [afterEpoch, resultSlot, nextSlot, Nat.succ_div, stateEpoch]
      simp only [nextSlot ▸ divides, ↓reduceIte]
    have other : e.toNat % 3 ≠ ((getCurrentEpoch state).toNat + 2) % 3 := by omega
    have kept := getAttestingSet_processEpoch_of_ne lookahead three pq epochedOk (e := e)
      (by simp only [getCurrentEpoch, cachedSlot]; exact other)
    rw [(SetsKept.of_eq (state := run.epoched) (after := run.result)).getAttestingSet_eq, kept,
      cached.getAttestingSet_eq]
  · rw [(SetsKept.of_eq (state := run.cached) (after := run.result)
      (by show run.epoched.forkVersions = _; rw [same])
      (by show run.epoched.attestingSets = _; rw [same])).getAttestingSet_eq,
      cached.getAttestingSet_eq]

/-- From PQ, a step between epochs `c` and `c + 2` keeps the set read of `c + 1`. -/
theorem Step.getAttestingSet_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (pqx : .pq ≤ x.fork)
    (pqy : .pq ≤ y.fork) {c : ℕ} {e : Epoch} (next : e.toNat = c + 1)
    (low : c ≤ (getCurrentEpoch x.state).toNat) (high : (getCurrentEpoch y.state).toNat ≤ c + 2) :
    getAttestingSet y.state pqy e = getAttestingSet x.state pqx e := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pqx upgraded
    exact getAttestingSet_advanceSlot_next lookahead three pqx advancedOk next low high
  | block engine signed due computed =>
    -- A block keeps every set read.
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
    have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
    rw [show blockRun.processed = _ from same.symm] at sets
    exact sets.getAttestingSet_eq pqx e

/-- From PQ, every state that a run reaches by epoch `c + 2` holds the set of `c + 1` that its
first state holds, for the first state's epoch `c` (r832 (c)).

The update at the end of `c + 2` writes `c + 4` over that slot, so the bound stops there. -/
theorem Run.getAttestingSet_next {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (pqFirst : .pq ≤ first.fork) (pqLast : .pq ≤ last.fork) {e : Epoch}
    (next : e.toNat = (getCurrentEpoch first.state).toNat + 1)
    (high : (getCurrentEpoch last.state).toNat ≤ (getCurrentEpoch first.state).toNat + 2) :
    getAttestingSet last.state pqLast e = getAttestingSet first.state pqFirst e := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have pqMiddle : .pq ≤ middle.fork := Nat.le_trans pqFirst (fork_le_of_chainSteps pre.chainSteps)
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have up := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    rw [Step.getAttestingSet_next lookahead three step pqMiddle pqLast next low high,
      ih pqMiddle (by omega)]

/-- From PQ, a state that a run from the source reaches by epoch `c + 2` has the source's
indices of `c + 1`, so it omits there exactly the turnover. -/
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

end EthLib.Consensus.Models.Network
