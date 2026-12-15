module

public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.UpgradeThresholdCaps
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: from PQ, every sweep threshold is a whole number of increments in range

From PQ every validator's threshold is in range, as pq/beacon-chain.md:1256–1262 says.

The upgrade writes those of its map, and a new validator takes `MAX_EFFECTIVE_BALANCE_ELECTRA`.

Every other write keeps the key fields, the threshold among them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The invariant -/

/-- Each validator of the registry holds a sweep threshold within range. -/
def SweepThresholdsWithin (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, SweepThresholdWithin preset validator.sweepThreshold

/-- A state at PQ or later holds sweep thresholds within range. -/
def ForkedSweepThresholdsWithin (forked : ForkedBeaconState preset) : Prop :=
  .pq ≤ forked.fork → SweepThresholdsWithin forked.state

/-- From PQ a new validator takes the sweep threshold `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem getValidatorFromDeposit_sweepThreshold (pq : .pq ≤ fork) (pubkey : BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) (xmssPubkey vrfRoot : Vector UInt8 36) :
    (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).sweepThreshold = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  simp only [getValidatorFromDeposit, pq, ↓reduceIte]

/-! ## The steps from PQ -/

namespace SweepThresholdsWithin

variable {state after : BeaconState preset fork}

/-- A state with the same validators holds their thresholds. -/
private theorem of_validators (held : SweepThresholdsWithin state)
    (same : after.validators = state.validators) : SweepThresholdsWithin after := by
  intro validator member
  rw [same] at member
  exact held validator member

/-- A registry that keeps the key fields of its validators and adds none keeps their thresholds.
-/
private theorem of_keyFields_prefix (held : SweepThresholdsWithin state)
    (kept : validatorKeyFields state <+: validatorKeyFields after)
    (size : after.validators.data.size ≤ state.validators.data.size) :
    SweepThresholdsWithin after := by
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have before : i < state.validators.data.size := Nat.lt_of_lt_of_le inside size
  obtain ⟨current, found, same⟩ := validators_getElem?_of_validatorKeyFields_prefix kept
    (Array.getElem?_eq_getElem before)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  rw [same.2.2.2]
  exact held _ (Array.getElem_mem before)

/-- Replacing a validator by one with a threshold in range keeps the thresholds in range. -/
private theorem putValidator {index : Nat} {inside : index < state.validators.data.size}
    {validator : Validator} (held : SweepThresholdsWithin state)
    (new : SweepThresholdWithin preset validator.sweepThreshold) :
    SweepThresholdsWithin (state.putValidator index inside validator) := by
  intro other member
  have member : other ∈ state.validators.data.set index validator inside := member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held other old
  · exact new

/-- Appending a validator with a threshold in range keeps the thresholds in range. -/
private theorem push {validator : Validator} (held : SweepThresholdsWithin state)
    (added : after.validators.data = state.validators.data.push validator)
    (new : SweepThresholdWithin preset validator.sweepThreshold) : SweepThresholdsWithin after := by
  intro other member
  rw [added, Array.mem_push] at member
  rcases member with old | rfl
  · exact held other old
  · exact new

end SweepThresholdsWithin

/-- A step that keeps the sweep thresholds in range. -/
private def SweepThresholdsKept (state after : BeaconState preset fork) : Prop :=
  SweepThresholdsWithin state → SweepThresholdsWithin after

namespace SweepThresholdsKept

variable {state after : BeaconState preset fork}

private theorem refl (state : BeaconState preset fork) : SweepThresholdsKept state state :=
  fun held => held

private theorem trans {middle : BeaconState preset fork} (one : SweepThresholdsKept state middle)
    (two : SweepThresholdsKept middle after) : SweepThresholdsKept state after :=
  fun held => two (one held)

/-- A write of other fields keeps the thresholds. -/
private theorem of_validators (same : after.validators = state.validators) :
    SweepThresholdsKept state after :=
  fun held => held.of_validators same

end SweepThresholdsKept

/-- From PQ, a pending deposit keeps the sweep thresholds in range.

A new validator takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem sweepThresholdsKept_applyPendingDeposit (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (run : applyPendingDeposit config checks state deposit = .ok after) :
    SweepThresholdsKept state after := by
  have new := getValidatorFromDeposit_sweepThreshold (preset := preset) pq
    (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
    deposit.withdrawalCredentials deposit.amount (depositRecordKeys fork deposit).1
    (depositRecordKeys fork deposit).2
  have within := sweepThresholdWithin_electra caps aligned
  rcases applyPendingDeposit_cases run with rfl | ⟨_, raised⟩ |
    ⟨-, added, add, same | ⟨index, validator, withdrawable, -, position, read, -, written⟩⟩
  · exact .refl _
  · exact .of_validators (increaseBalance_validators raised)
  · subst same
    exact fun held => held.push (addValidatorToRegistry_validators_eq_push add) (new ▸ within)
  · -- A legacy deposit also exits its validator at once, which keeps the threshold.
    exact fun held => held.push (exitAtOnce_spec add position read written).1 (new ▸ within)

/-- The epoch steps other than a new validator keep the sweep thresholds in range. -/
private theorem thresholdsKeptLaws :
    EpochStepLaws (preset := preset) (fork := fork) SweepThresholdsKept where
  refl := .refl
  trans one two := one.trans two
  setValidatorAt set found key _ _ _ := by
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    simp only [Validator.keyFields, Prod.mk.injEq] at key
    exact fun held => held.putValidator
      (key.2.2.2 ▸ held _ (mem_of_getValidatorAt found))
  increaseBalance ok := .of_validators (increaseBalance_validators ok)
  decreaseBalance ok := .of_validators (decreaseBalance_validators ok)
  initiateValidatorExit ok := fun held => held.of_keyFields_prefix
    (frame_initiateValidatorExit ok).keyFieldsPrefix
    (Nat.le_of_eq (sameSizes_initiateValidatorExit ok).1)
  bookConsolidation _ _ _ _ _ _ _ _ _ := .of_validators rfl
  coreEntryBalance _ _ := .of_validators rfl
  attestingSets _ _ := .of_validators rfl
  eth1DataVotes _ _ := .of_validators rfl
  inactivityScores _ _ := .of_validators rfl
  slashings _ _ := .of_validators rfl
  historicalRoots _ _ := .of_validators rfl
  historicalSummaries _ _ := .of_validators rfl
  participationRecords _ := .of_validators rfl
  pendingConsolidations _ _ := .of_validators rfl
  syncCommittees _ _ _ := .of_validators rfl
  ptcWindow _ _ := .of_validators rfl
  randaoMixes _ _ := .of_validators rfl
  proposerLookahead _ _ := .of_validators rfl
  preregistrationExpiry _ _ := .of_validators rfl

/-- From PQ, each stage of an epoch keeps the sweep thresholds in range. -/
private theorem sweepThresholdsKept_stage (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {k : EpochStage}
    {state after : BeaconState preset fork}
    (action : EpochStage.action config checks k state = .ok after) :
    SweepThresholdsKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of SweepThresholdsKept .refl (fun one two => one.trans two)
      (fun ok => sweepThresholdsKept_applyPendingDeposit pq caps aligned ok)
      (fun _ _ _ => .of_validators rfl) edge
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact thresholdsKeptLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    exact .of_validators (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1
  case payments =>
    rw [processBuilderPendingPayments_eq edge]
    exact .of_validators rfl
  case participation =>
    subst edge
    exact .of_validators rfl
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- From PQ, a slot, with its epoch transition when it ends an epoch, keeps the thresholds. -/
theorem advanceSlot_sweepThresholdsWithin (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (held : SweepThresholdsWithin state) :
    SweepThresholdsWithin after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : SweepThresholdsKept state run.cached := .of_validators (by rw [cached])
  refine (first.trans ?_) held
  change SweepThresholdsKept run.cached run.epoched
  rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
  · exact (processEpoch_trace crossed).transport SweepThresholdsKept .refl
      (fun one two => one.trans two) fun _ _ _ _ action =>
        sweepThresholdsKept_stage pq caps aligned action
  · rw [same]
    exact .refl _

/-- From PQ, a block keeps the sweep thresholds.

It keeps the key fields of the validators it has, and appends none. -/
theorem processBlock_sweepThresholdsWithin (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (held : SweepThresholdsWithin state) : SweepThresholdsWithin after :=
  held.of_keyFields_prefix (frame_processBlock computed).keyFieldsPrefix
    (Nat.le_of_eq (processBlock_validators_size pq computed))

/-! ## The upgrade to PQ -/

/-- On a Heze state, an effective balance within its bound is within `MAX_EFFECTIVE_BALANCE_PQ`.

It is whole increments when the invariant holds. -/
private theorem effectiveWithin_heze (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (holds : Invariant pre) (capped : EffectiveBalancesCapped pre) :
    ∀ v ∈ pre.validators.data, v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  intro v member
  have electra : capMaxAt preset .hegota = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    have pectra : Fork.pectra ≤ Fork.hegota := by decide
    simp only [capMaxAt, notPq, pectra, ↓reduceIte]
  refine ⟨holds.aligned aligned v member, UInt64.le_trans (capped v member) ?_⟩
  refine UInt64.le_trans (capBoundAt_le_capMaxAt_of_lt_pq caps (by decide) v) ?_
  rw [electra]
  exact caps.pq

/-- The upgrade to PQ gives each validator a sweep threshold in range.

It reads the Heze state it upgrades.

Its effective balances are whole increments within bounds, by the invariant of that state.

It reads the cap law only on that Heze state, before the upgrade. -/
theorem upgradeToPq_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (holds : Invariant pre) (capped : EffectiveBalancesCapped pre)
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    SweepThresholdsWithin post := by
  obtain ⟨merged, _, mergeOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at upgraded
  exact computeValidators_sweepThresholdsWithin caps aligned
    (processValidatorPqRegistrations_sweepThresholdsWithin
    (pre := removeUnfinalizedRegistrations pre)
      caps aligned (fun v member => effectiveWithin_heze caps aligned holds capped v member) pass)
    (upgradeToPqMerged_validators upgraded)

/-- An upgrade that reaches PQ gives each validator a sweep threshold in range.

It reads the invariant and the cap law of the state before the upgrade. -/
theorem upgradeNext_sweepThresholdsWithin_of_pq (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : ForkedBeaconState preset}
    (holds : Invariant pre.state) (capped : EffectiveBalancesCapped pre.state)
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (late : .pq ≤ post.val.fork) :
    SweepThresholdsWithin post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToPq_sweepThresholdsWithin caps aligned holds capped upgraded
  all_goals exact absurd late (by dsimp; decide)

/-! ## Along a run -/

/-- A step keeps the sweep thresholds in range from PQ.

A slot may cross into PQ, where the upgrade sets them.

It reads the invariant and the cap law of the state before the step.

It reads them also of each state that the upgrades of the slot reach before PQ. -/
theorem Step.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (holds : Invariant before.state)
    (capped : EffectiveBalancesCapped before.state) (held : ForkedSweepThresholdsWithin before) :
    ForkedSweepThresholdsWithin after := by
  cases step with
  | block engine signed _ ok =>
    intro pq
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_sweepThresholdsWithin pq run.processedOk (held pq)
  | @slot before after computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Before PQ each upgrade of the slot keeps the invariant and the cap law.
    refine (processUpgrades_induction
      (property := fun f => ForkedSweepThresholdsWithin f ∧ Invariant f.state ∧
        (f.fork < .pq → EffectiveBalancesCapped f.state))
      (forked := ⟨before.fork, advanced⟩) ?_ ?_ upgraded).1
    · intro pre next ⟨_, preHolds, preCapped⟩ stepOk
      have early : pre.fork < .pq := fork_lt_pq_of_upgradeNext stepOk
      refine ⟨fun late => upgradeNext_sweepThresholdsWithin_of_pq caps aligned preHolds
          (preCapped early) stepOk late, (upgradeNext_invariant preHolds stepOk).1,
        fun _ => upgradeNext_capped caps stepOk (preCapped early)⟩
    · exact ⟨fun pq => advanceSlot_sweepThresholdsWithin pq caps aligned advancedOk (held pq),
        (advanceSlot_invariant holds advancedOk).1, fun _ => advanceSlot_capped advancedOk capped⟩

/-- Along a run from genesis, each state holds thresholds in range from PQ.

Each step reads the invariant and the cap law of the state before it, which the run gives. -/
theorem Run.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {g last : ForkedBeaconState preset}
    (run : Run config checks g last) (genesis : Genesis config checks g) :
    ForkedSweepThresholdsWithin last := by
  induction run with
  | nil =>
    intro late
    have early := genesis.before
    have altair : Fork.altair ≤ g.fork := Nat.le_trans (by decide) late
    exact absurd early (Nat.not_lt_of_ge altair)
  | snoc prefixRun step ih =>
    exact step.forkedSweepThresholdsWithin caps aligned
      (prefixRun.invariant genesis.invariant)
      (prefixRun.effectiveBalance_le_capBoundAt genesis caps) ih

/-- **From PQ, every validator of a state reached from genesis has a sweep threshold in range.**

It is a whole number of increments, from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`.

That is the note of `get_max_effective_balance` (pq/beacon-chain.md:1256–1262 at 60f972c2b).

The preset must order its caps and align them, as mainnet and minimal do. -/
theorem Run.sweepThresholdsWithin {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (pq : .pq ≤ x.fork) :
    SweepThresholdsWithin x.state := by
  exact run.forkedSweepThresholdsWithin caps aligned genesis pq

/-! ## No step lowers a threshold from PQ -/

/-- From PQ a step keeps the key fields of the registry as a prefix.

A block keeps them, and so does a slot, after which no upgrade is due. -/
private theorem Step.keyFields_prefix_of_pq {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (pq : .pq ≤ x.fork) :
    validatorKeyFields x.state <+: validatorKeyFields y.state := by
  cases step with
  | block engine signed _ ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact (frame_processBlock run.processedOk).keyFieldsPrefix
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    exact keyFields_advanceSlot advancedOk

/-- **From PQ a run keeps the key fields of the registry as a prefix.**

The key fields of a validator are its BLS key, its XMSS key, its VRF root and its sweep threshold.

So each validator keeps them at its position, and a new validator only appends. -/
theorem Run.keyFields_prefix_of_pq {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) : validatorKeyFields x.state <+: validatorKeyFields y.state := by
  induction run with
  | nil => exact List.prefix_refl _
  | snoc pre step ih =>
    exact ih.trans
      (step.keyFields_prefix_of_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)))

/-- From PQ a run keeps each position's sweep threshold: the same validator keys, same threshold.
-/
theorem Run.sweepThreshold_eq_of_pq {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧ w.keyFields = v.keyFields ∧
      w.sweepThreshold = v.sweepThreshold := by
  obtain ⟨w, read, same⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix (run.keyFields_prefix_of_pq pq) found
  refine ⟨w, read, same, ?_⟩
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  exact same.2.2.2

/-- From PQ, no step lowers a validator's sweep threshold (pq-orbit-swarm task 398).

`Run.sweepThreshold_eq_of_pq` gives more: the threshold stays equal. -/
def ThresholdRises (preset : Preset) (config : Config) (checks : SignatureChecks) : Prop :=
  ∀ {x y : ForkedBeaconState preset}, Run config checks x y → .pq ≤ x.fork →
    ∀ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v →
      ∃ w, y.state.validators.data[i]? = some w ∧ v.sweepThreshold ≤ w.sweepThreshold

/-- No step lowers a threshold from PQ, a corollary of `Run.sweepThreshold_eq_of_pq`. -/
theorem thresholdRises : ThresholdRises preset config checks := by
  intro x y run pq i v found
  obtain ⟨w, read, -, same⟩ := run.sweepThreshold_eq_of_pq pq found
  exact ⟨w, read, UInt64.le_of_eq same.symm⟩

end EthLib.Consensus
