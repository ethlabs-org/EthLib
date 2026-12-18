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

A run that ends before PQ keeps each assigned exit epoch and each slash at its registry index.

So does a run that starts from PQ.

The upgrade to PQ can lower an assigned exit.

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

/-- An upgrade to a fork before Izar keeps the registry.

The upgrade to Electra writes effective balances and eligibility epochs only. -/
private theorem kept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (beforePq : post.val.fork < .izar) :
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

/-- From Izar an upgrade is the one to PQ, which carries the registry. -/
private theorem kept_upgradeNext_of_izar {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (izar : .izar ≤ pre.fork) :
    RegistryKept pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case izar =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact RegistryKept.of_data (upgradeToPq_carry upgraded).1
  all_goals first
    | exact absurd izar (by dsimp only; decide)
    | (cases ok)

/-- A slot that ends before Izar or starts from Izar keeps the registry. -/
private theorem kept_slot {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w) (sides : w.fork < .izar ∨ .izar ≤ u.fork) :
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
  rcases sides with early | izar
  -- Before Izar every upgrade on the way ends before Izar.
  · exact processUpgrades_induction (forked := ⟨u.fork, advanced⟩)
      (property := fun z => z.fork < .izar → RegistryKept u.state z.state)
      (fun {_ post} held more before =>
        (held (Nat.lt_trans post.2 before)).trans (kept_upgradeNext more before))
      (fun _ => advancedKept) upgrades early
  -- From Izar the only upgrade is the one to PQ, which carries the registry.
  · exact (processUpgrades_induction (forked := ⟨u.fork, advanced⟩)
      (property := fun z => .izar ≤ z.fork ∧ RegistryKept u.state z.state)
      (fun {pre post} held more =>
        ⟨Nat.le_trans held.1 (Nat.le_of_lt post.2),
          held.2.trans (kept_upgradeNext_of_izar more held.1)⟩)
      ⟨izar, advancedKept⟩ upgrades).2

/-- A block keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The block is a checked signed block that succeeds, with no upgrade due. -/
private theorem kept_block {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, a⟩ = false}
    {ok : applySignedBlock config checks engine a signed true = .ok t} :
    RegistryKept a t := by
  -- Before Izar and from Izar alike, the block keeps the lifecycle.
  have life : RegistryLifecycle a t := by
    by_cases beforeIzar : fork < .izar
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact registryLifecycle_processBlock (Nat.lt_trans beforeIzar (by decide))
        blockRun.processedOk
    · exact RegistryLifecycle.chainStep_of_pq (Step.block engine signed due ok).chainStep
        (Nat.le_of_not_lt beforeIzar)
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  have processed := blockRun.processedOk
  have frame := frame_processBlock processed
  refine ⟨life, .of_frame frame, ?_⟩
  exact (livesStep_processBlock processed).1.withdrawableKept

/-- A run that does not cross the upgrade to Izar keeps an assigned exit at its epoch.

Such a run also keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The run ends before Izar or starts from Izar, and it needs no premise on its first state.

A run that crosses the upgrade to Izar can fail two fields.

The upgrade lowers an unregistered key's assigned exit after the Izar fork epoch to that epoch.

This is `upgradePqValidator_lowers_exit`, and it breaks `life`.

Take an unregistered, unslashed key with an assigned exit.

For such a key the upgrade also sets the withdrawable epoch to the minimum of two epochs.

They are the old withdrawable epoch and the fork epoch plus the delay (`upgradePqValidator_eq`).

That breaks `withdrawable`.

For example, take the fork at epoch 10 and a delay of 4.

Then exit 20 and withdrawable 24 become exit 10 and withdrawable 14. -/
theorem Run.registryKept_of_sides {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (sides : y.fork < .izar ∨ .izar ≤ x.fork) :
    RegistryKept x.state y.state := by
  induction tail with
  | nil => exact RegistryKept.of_data rfl
  | @snoc middle last pre step ih =>
    have before : middle.fork < .izar ∨ .izar ≤ x.fork :=
      sides.imp_left (Nat.lt_of_le_of_lt step.chainStep.fork_le)
    refine (ih before).trans ?_
    cases step with
    | slot ok =>
      exact kept_slot ok (sides.imp_right fun pq =>
        Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
    | block engine signed due ok =>
      exact kept_block (engine := engine) (signed := signed) (due := due) (ok := ok)

-- `holds` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- `Run.registryKept_of_sides` from a first state where the state invariant holds.

No step reads that invariant. -/
theorem Run.registryKept {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (tail : Run config checks x y)
    (sides : y.fork < .izar ∨ .izar ≤ x.fork) :
    RegistryKept x.state y.state :=
  tail.registryKept_of_sides sides

end EthLib.Consensus
