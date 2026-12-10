module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances

/-!
# Proofs: what a run keeps of the registry

A run that ends before PQ or starts from PQ keeps each assigned exit epoch and each slash at its
registry index. The upgrade to PQ can lower an assigned exit.

The withdrawable epoch of a key with an assigned exit only rises, and only for a slashed key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What a chain of steps keeps of the registry, at any forks.

Assigned exits stay, and a slash stays.

The withdrawable epoch of a key with an exit set only rises, and only for a slashed key. -/
structure RegistryKept {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) :
    Prop where
  life : RegistryLifecycle s t
  slashed : SlashedPersistence s t
  withdrawable : WithdrawableKept s t

/-- Two successive registry transports compose. -/
theorem RegistryKept.trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : RegistryKept s t) (two : RegistryKept t u)
      : RegistryKept s u where
  life := one.life.trans two.life
  slashed := one.slashed.trans two.slashed
  withdrawable i v w found read far := by
    -- The first lifecycle fixes the exit, and the second persistence keeps the slash.
    obtain ⟨m, mFound, step⟩ := one.life.validators i v found
    have mFar : m.exitEpoch ≠ FAR_FUTURE_EPOCH := by rw [step.exitEpoch far]; exact far
    obtain ⟨le1, moved1⟩ := one.withdrawable i v m found mFound far
    obtain ⟨le2, moved2⟩ := two.withdrawable i m w mFound read mFar
    refine ⟨UInt64.le_trans le1 le2, ?_⟩
    rcases moved2 with flag | same
    · exact .inl flag
    · rcases moved1 with flag | same1
      · obtain ⟨w', read', marked⟩ := two.slashed i m mFound flag
        rw [read, Option.some.injEq] at read'
        subst read'
        exact .inl marked
      · exact .inr (same.trans same1)

/-- Equal validator arrays preserve the registry facts. -/
theorem RegistryKept.of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data) : RegistryKept s t where
  life := .of_data same
  slashed := .of_data same
  withdrawable i v w found read _ := by
    rw [same, found, Option.some.injEq] at read
    subst read
    exact ⟨UInt64.le_refl _, .inr rfl⟩

/-- A step that keeps the lifecycle, the slashes and each withdrawable epoch keeps everything. -/
private theorem RegistryKept.of_withdrawable {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (life : RegistryLifecycle s t) (slashed : SlashedPersistence s t)
    (same : ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch) :
    RegistryKept s t where
  life := life
  slashed := slashed
  withdrawable i v w found read _ := by
    obtain ⟨w', read', equal⟩ := same i v found
    rw [read, Option.some.injEq] at read'
    subst read'
    exact ⟨UInt64.le_of_eq equal.symm, .inr equal⟩

/-- A pass over pending consolidations keeps the registry facts.

From PQ it may raise an effective balance, which none of the facts reads. -/
private theorem RegistryKept.of_pass {fork : Fork} {consolidations : List PendingConsolidation}
    {s t : BeaconState preset fork} (kept : PassRegistry consolidations s t) :
    RegistryKept s t := by
  refine RegistryKept.of_withdrawable (.of_pass kept) (fun i v found flag => ?_)
    (fun i v found => ?_)
  · obtain ⟨w, read, same⟩ := kept.lookup found
    exact ⟨w, read, (congrArg (·.slashed) same).trans flag⟩
  · obtain ⟨w, read, same⟩ := kept.lookup found
    exact ⟨w, read, congrArg (·.withdrawableEpoch) same⟩

/-- The update of the effective balances keeps the withdrawable epoch of each validator. -/
private theorem effectiveUpdates_withdrawable {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : ℕ) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨_, owned⟩ := processEffectiveBalanceUpdates_owned ok found
  obtain ⟨_, read, -⟩ := processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap ok found owned
  exact ⟨_, read, rfl⟩

/-- Each position keeps its withdrawable epoch. -/
private def WithdrawableSame {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch

private theorem WithdrawableSame.refl {fork : Fork} (s : BeaconState preset fork) :
    WithdrawableSame s s :=
  fun _ v found => ⟨v, found, rfl⟩

private theorem WithdrawableSame.trans {fork : Fork} {s m t : BeaconState preset fork}
    (one : WithdrawableSame s m) (two : WithdrawableSame m t) : WithdrawableSame s t :=
  fun i v found => by
    obtain ⟨u, middle, first⟩ := one i v found
    obtain ⟨w, last, second⟩ := two i u middle
    exact ⟨w, last, second.trans first⟩

private theorem WithdrawableSame.of_data {fork : Fork} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) : WithdrawableSame s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl⟩

/-- Each epoch stage preserves the registry facts. -/
theorem EpochStage.Edge.registryKept {fork : Fork} {k : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t) : RegistryKept s t := by
  have life := edge.registryLifecycle_atFork
  cases k
  case registry =>
    simp only [EpochStage.Edge] at edge
    exact ⟨life,
      .of_frame (frame_processRegistryUpdates edge).toFrame,
      withdrawableKept_processRegistryUpdates edge⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      have frame := (mutatorEpochFrameLaws.processPendingDepositsAtFork edge).toFrame
      refine RegistryKept.of_withdrawable life (.of_frame frame) ?_
      -- At every fork one applicator serves, and it keeps each existing validator.
      unfold processPendingDepositsAtFork at edge
      exact fun i v found => ⟨v, processPendingDeposits_getElem? edge i v found, rfl⟩
    · exact edge ▸ RegistryKept.of_data rfl
  case effectiveBalances =>
    simp only [EpochStage.Edge] at edge
    exact RegistryKept.of_withdrawable life
      (.of_frame (frame_processEffectiveBalanceUpdates edge).toFrame)
      (effectiveUpdates_withdrawable edge)
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact RegistryKept.of_pass (processPendingConsolidations_kept edge).1
    · exact edge ▸ RegistryKept.of_data rfl
  all_goals exact RegistryKept.of_data (congrArg (·.data) (edge.validators_eq ⟨nofun,
    nofun, nofun, fun _ => nofun⟩))

/-- A whole epoch transition keeps the registry. -/
private theorem kept_processEpoch {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) : RegistryKept s t :=
  (processEpoch_trace ok).transport (fun a b => RegistryKept a b)
    (fun _ => RegistryKept.of_data rfl)
    (fun one two => one.trans two)
    (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).registryKept)

/-- A write that keeps the withdrawable epoch keeps it at every position. -/
private theorem withdrawable_setValidatorAt {fork : Fork} {s t : BeaconState preset fork}
    {i : ℕ} {old v : Validator} (found : getValidatorAt s i = .ok old)
    (set : s.setValidatorAt i v = .ok t) (same : v.withdrawableEpoch = old.withdrawableEpoch)
    (j : ℕ) (u : Validator) (read : s.validators.data[j]? = some u) :
    ∃ w, t.validators.data[j]? = some w ∧ w.withdrawableEpoch = u.withdrawableEpoch := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : s.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  by_cases here : j = i
  · subst j
    have eq : u = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    subst u
    exact ⟨v, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      inside], same⟩
  · exact ⟨u, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, here, Ne.symm here] using read, rfl⟩

/-- An upgrade to a fork before PQ keeps the registry.

The upgrade to Electra writes effective balances and eligibility epochs only. -/
private theorem kept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (beforePq : post.val.fork < .pq) :
    RegistryKept pre.state post.val.state := by
  refine RegistryKept.of_withdrawable (registryLifecycle_upgradeNext ok beforePq)
    (.of_upgradeFrame (upgradeFrame_upgradeNext ok)) ?_
  -- Every upgrade but the one to Electra keeps the validators.
  have ofData (same : post.val.state.validators.data = pre.state.validators.data) :
      ∀ (i : ℕ) (v : Validator), pre.state.validators.data[i]? = some v →
        ∃ w, post.val.state.validators.data[i]? = some w ∧
          w.withdrawableEpoch = v.withdrawableEpoch :=
    fun _ v found => ⟨v, by rw [same]; exact found, rfl⟩
  by_cases electra : .pectra ≤ pre.fork
  · exact ofData (upgradeNext_validators_of_electra electra ok beforePq)
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ofData (upgradeToAltair_spec upgraded).1
  · subst ok
    exact ofData rfl
  · subst ok
    exact ofData rfl
  · subst ok
    exact ofData rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    -- Each queued entry keeps its withdrawable epoch.
    have first := foldlM_ok_invariant (fun s : BeaconState preset .pectra =>
        ∀ (i : ℕ) (v : Validator), state.validators.data[i]? = some v →
          ∃ w, s.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch)
      (fun a _ b prior step => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at step
        obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := step
        obtain ⟨_, rfl⟩ := setBalance_ok set₁
        rw [getValidator_eq_getValidatorAt] at found
        rw [setValidator_eq_setValidatorAt] at set₂
        intro i v read
        obtain ⟨w, middle, same⟩ := prior i v read
        obtain ⟨z, final, same'⟩ :=
          withdrawable_setValidatorAt (old := validator) (by exact found) set₂ rfl i w middle
        exact ⟨z, final, same'.trans same⟩)
      (fun _ v read => ⟨v, read, rfl⟩) queued
    -- The excess balances leave the validators unchanged.
    exact foldlM_ok_invariant (fun s : BeaconState preset .pectra =>
        ∀ (i : ℕ) (v : Validator), state.validators.data[i]? = some v →
          ∃ w, s.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch)
      (fun a _ b prior step => by
        have same : b.validators.data = a.validators.data := by
          unfold queueCompoundingExcess at step
          split at step
          · split at step
            · rw [queueExcessActiveBalance_validators (liftAccessor_ok.mp step)]
            · cases step
              rfl
          · cases step
            rfl
        intro i v read
        obtain ⟨w, middle, equal⟩ := prior i v read
        exact ⟨w, by rw [same]; exact middle, equal⟩)
      first compounded
  all_goals exact absurd (by dsimp only; decide) electra

/-- A slot that ends before PQ or starts from PQ keeps the registry. -/
private theorem kept_slot {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w) (sides : w.fork < .pq ∨ .pq ≤ u.fork) :
    RegistryKept u.state w.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨run, afterEq⟩ := advanceSlot_steps slotOk
  have cachedKept : RegistryKept u.state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact RegistryKept.of_data rfl
  have epochKept : RegistryKept run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact kept_processEpoch epochedOk
    · rw [same]
      exact RegistryKept.of_data rfl
  have advancedKept : RegistryKept u.state advanced := by
    rw [afterEq]
    exact cachedKept.trans (epochKept.trans (RegistryKept.of_data rfl))
  rcases sides with early | pq
  -- Before PQ every upgrade on the way ends before PQ.
  · exact processUpgrades_induction (forked := ⟨u.fork, advanced⟩)
      (property := fun z => z.fork < .pq → RegistryKept u.state z.state)
      (fun {_ post} held more before =>
        (held (Nat.lt_trans post.2 before)).trans (kept_upgradeNext more before))
      (fun _ => advancedKept) upgrades early
  -- From PQ no upgrade is due.
  · obtain rfl := processUpgrades_eq_of_pq (forked := ⟨u.fork, advanced⟩) pq upgrades
    exact advancedKept

section BlockLives

open BlockLedger

/-- Later registries, a kept lifecycle and slashed keys kept slashed, as one step relation. -/
private def LivesStep {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  Lives s t ∧ RegistryLifecycle s t ∧ SlashedPersistence s t

private theorem LivesStep.refl {fork : Fork} (s : BeaconState preset fork) : LivesStep s s :=
  ⟨Lives.refl s, .refl s, .refl s⟩

private theorem LivesStep.trans {fork : Fork} {s u t : BeaconState preset fork}
    (one : LivesStep s u) (two : LivesStep u t) : LivesStep s t :=
  ⟨one.1.trans two.1 one.2.1 two.2.2, one.2.1.trans two.2.1, one.2.2.trans two.2.2⟩

private theorem LivesStep.of_validators {fork : Fork} {s t : BeaconState preset fork}
    (same : t.validators = s.validators) : LivesStep s t :=
  ⟨Lives.of_data (congrArg (·.data) same), .of_data (congrArg (·.data) same),
    .of_data (congrArg (·.data) same)⟩

/-- A block's validators live on, at every fork.

Each operation is a step of later registries; none reads the attesting sets for this. -/
private theorem livesStep_processBlock {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine a block = .ok t) : LivesStep a t := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have head : LivesStep a input := started.step_of LivesStep LivesStep.refl
    (fun one two => one.trans two)
    (fun _ paid => ⟨(livesLifecycle_processParentExecutionPayload paid).1,
      (livesLifecycle_processParentExecutionPayload paid).2,
      .of_frame (frame_processParentExecutionPayload paid).toFrame⟩)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact .of_validators rfl)
    (fun _ executed => .of_validators (processBlockExecution_validators executed))
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact .of_validators rfl)
    (fun _ voted => by
      obtain ⟨-, -, same⟩ := processEth1Data_eq voted
      exact .of_validators (by rw [← same]))
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun ok => ⟨lives_processDeposit ok, registryLifecycle_processDeposit ok,
        .of_frame (frame_processDeposit ok).toFrame⟩)
      (fun ok => ⟨lives_processVoluntaryExit ok, registryLifecycle_processVoluntaryExit ok,
        .of_frame (frame_processVoluntaryExit ok).toFrame⟩)
      (fun ok => by
        refine ⟨?_, registryLifecycle_processBlsToExecutionChange ok,
          .of_frame (frame_processBlsToExecutionChange ok).toFrame⟩
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact Lives.setValidator run.validatorOk run.nextOk
          ⟨rfl, fun _ => ⟨UInt64.le_refl _, .inr rfl⟩⟩)
      (fun ok => ⟨lives_processExecutionRequests ok, registryLifecycle_processExecutionRequests ok,
        .of_frame (frame_processExecutionRequests ok).toFrame⟩)
      operated
  have folds := (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processProposerSlashing ok,
        registryLifecycle_processProposerSlashing ok,
        .of_frame (frame_processProposerSlashing ok).toFrame⟩) proposersOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processAttesterSlashing ok,
        registryLifecycle_processAttesterSlashing ok,
        .of_frame (frame_processAttesterSlashing ok).toFrame⟩) slashingsOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_validators (processAttestation_registry ok).1) attestedOk).trans rest
  -- The sync aggregate keeps the registry.
  have tail : LivesStep last t := by
    split at synced
    · obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      exact .of_validators (by rw [syncedEq])
    · cases synced
      exact .refl _
  exact head.trans (folds.trans tail)

end BlockLives

/-- A block keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The block is a checked signed block that succeeds, with no upgrade due.

It no longer reads the matching arrays of its input.

The run still passes them, so `Run.registryKept` keeps its statement. -/
private theorem kept_block {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, a⟩ = false}
    {ok : applySignedBlock config checks engine a signed true = .ok t}
    (_matched : BalancesMatch a) :
    RegistryKept a t := by
  -- Before PQ and from PQ alike, the block keeps the lifecycle.
  have life : RegistryLifecycle a t := by
    by_cases beforePq : fork < .pq
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact registryLifecycle_processBlock beforePq blockRun.processedOk
    · exact RegistryLifecycle.chainStep_of_pq (Step.block engine signed due ok).chainStep
        (Nat.le_of_not_lt beforePq)
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  have processed := blockRun.processedOk
  have frame := frame_processBlock processed
  refine ⟨life, .of_frame frame, ?_⟩
  exact (livesStep_processBlock processed).1.withdrawableKept

/-- A run that does not cross the upgrade to PQ keeps an assigned exit at its epoch and a slashed
key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The state invariant holds at the start. The run ends before PQ or starts from PQ.

A run that crosses the upgrade to PQ can fail two fields. The upgrade lowers an assigned exit after
the PQ fork epoch to that epoch (`upgradePqValidator_lowers_exit`), which breaks `life`. For an
unregistered, unslashed key with an assigned exit, it also sets the withdrawable epoch to the
minimum of the old one and the fork epoch plus the delay (`upgradePqValidator_eq`), which breaks
`withdrawable`. For example, with the fork at epoch 10 and a delay of 4, exit 20 and withdrawable
24 become exit 10 and withdrawable 14. -/
theorem Run.registryKept {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (tail : Run config checks x y)
    (sides : y.fork < .pq ∨ .pq ≤ x.fork) :
    RegistryKept x.state y.state := by
  induction tail with
  | nil => exact RegistryKept.of_data rfl
  | @snoc middle last pre step ih =>
    have before : middle.fork < .pq ∨ .pq ≤ x.fork :=
      sides.imp_left (Nat.lt_of_le_of_lt step.chainStep.fork_le)
    refine (ih before).trans ?_
    cases step with
    | slot ok =>
      exact kept_slot ok (sides.imp_right fun pq =>
        Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
    | block engine signed due ok =>
      -- The invariant at the block's input gives matching validator and balance arrays.
      exact kept_block (engine := engine) (signed := signed) (due := due) (ok := ok)
        (pre.invariant holds).balancesMatch

end EthLib.Consensus
