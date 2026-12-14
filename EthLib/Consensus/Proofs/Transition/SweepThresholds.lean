module

public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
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
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: from PQ, every sweep threshold is a whole number of increments in range

From PQ the sweep threshold of a compounding validator is its largest effective balance.

The note of `get_max_effective_balance` says how it is bounded (pq/beacon-chain.md:1256–1262).

It is a whole number of increments, from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`.

Every validator holds such a threshold from PQ, whatever its credentials.

The upgrade to PQ writes the thresholds of its map, and `MAX_EFFECTIVE_BALANCE_ELECTRA` elsewhere.

A new validator takes `MAX_EFFECTIVE_BALANCE_ELECTRA`.

Every other write keeps the threshold of the record it changes, as it keeps its key fields.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The invariant -/

/-- A sweep threshold is a whole number of increments.

It is from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`. -/
def SweepThresholdWithin (preset : Preset) (threshold : Gwei) : Prop :=
  threshold % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MIN_ACTIVATION_BALANCE ≤ threshold ∧ threshold ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

/-- Each validator of the registry holds a sweep threshold within range. -/
def SweepThresholdsWithin (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, SweepThresholdWithin preset validator.sweepThreshold

/-- A state at PQ or later holds sweep thresholds within range. -/
def ForkedSweepThresholdsWithin (forked : ForkedBeaconState preset) : Prop :=
  .pq ≤ forked.fork → SweepThresholdsWithin forked.state

/-- The default sweep threshold, `MAX_EFFECTIVE_BALANCE_ELECTRA`, is within range.

The preset orders its caps and aligns them. -/
theorem sweepThresholdWithin_electra (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) :
    SweepThresholdWithin preset preset.MAX_EFFECTIVE_BALANCE_ELECTRA :=
  ⟨aligned.2.2.1, caps.compounding, caps.pq⟩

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

/-- `compute_validators` gives each validator a threshold in range when its map holds only such.

An index absent from the map takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem computeValidators_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei}
    {out : Array Validator}
    (within : ∀ (i : Nat) (threshold : Gwei), sweepThresholds[i]? = some threshold →
      SweepThresholdWithin preset threshold)
    (ok : computeValidators delay pre sweepThresholds = .ok out) :
    ∀ validator ∈ out, SweepThresholdWithin preset validator.sweepThreshold := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  obtain ⟨_, _, eq⟩ := each i (size ▸ inside) inside
  rw [eq, upgradeSweepThreshold_sweepThreshold, Std.TreeMap.getD_eq_getD_getElem?]
  cases found : sweepThresholds[i]? with
  | none => exact sweepThresholdWithin_electra caps aligned
  | some threshold => exact within i threshold found

/-- The upgrade to PQ gives each validator a sweep threshold in range. -/
theorem upgradeToPq_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    SweepThresholdsWithin post := by
  obtain ⟨_, _, _, upgraded, rfl⟩ := upgradeToPq_merged ok
  exact computeValidators_sweepThresholdsWithin caps aligned
    (fun _ _ found => by simp at found) (upgradeToPqMerged_validators upgraded)

/-- An upgrade that reaches PQ gives each validator a sweep threshold in range. -/
theorem upgradeNext_sweepThresholdsWithin_of_pq (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (late : .pq ≤ post.val.fork) :
    SweepThresholdsWithin post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToPq_sweepThresholdsWithin caps aligned upgraded
  all_goals exact absurd late (by dsimp; decide)

/-! ## Along a run -/

/-- A step keeps the sweep thresholds in range from PQ.

A slot may cross into PQ, where the upgrade sets them. -/
theorem Step.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (held : ForkedSweepThresholdsWithin before) :
    ForkedSweepThresholdsWithin after := by
  cases step with
  | block engine signed _ ok =>
    intro pq
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_sweepThresholdsWithin pq run.processedOk (held pq)
  | @slot before after computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine processUpgrades_induction (property := ForkedSweepThresholdsWithin)
      (forked := ⟨before.fork, advanced⟩)
      (fun _ stepOk late => upgradeNext_sweepThresholdsWithin_of_pq caps aligned stepOk late) ?_
      upgraded
    intro pq
    exact advanceSlot_sweepThresholdsWithin pq caps aligned advancedOk (held pq)

/-- Along a run from a state that holds thresholds in range from PQ, each state holds them. -/
theorem Run.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (held : ForkedSweepThresholdsWithin first) :
    ForkedSweepThresholdsWithin last := by
  induction run with
  | nil => exact held
  | snoc _ step ih => exact step.forkedSweepThresholdsWithin caps aligned ih

/-- **From PQ, every validator of a state reached from genesis has a sweep threshold in range.**

It is a whole number of increments, from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`.

That is the note of `get_max_effective_balance` (pq/beacon-chain.md:1256–1262 at 60f972c2b).

The preset must order its caps and align them, as mainnet and minimal do. -/
theorem Run.sweepThresholdsWithin {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (pq : .pq ≤ x.fork) :
    SweepThresholdsWithin x.state := by
  refine run.forkedSweepThresholdsWithin caps aligned (fun late => ?_) pq
  have early := genesis.before
  have altair : Fork.altair ≤ g.fork := Nat.le_trans (by decide) late
  exact absurd early (Nat.not_lt_of_ge altair)

end EthLib.Consensus
