module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: leanXMSS keys and VRF roots fixed along runs

Only the upgrade from Heze to PQ rewrites the leanXMSS key and VRF root of a validator.

Along any other run, each validator keeps both.

From PQ, every accepted RANDAO reveal opens the VRF root held at the start of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The upgrade to Electra keeps the key fields: it writes only balances and eligibility epochs. -/
private theorem keyFields_upgradeToElectra {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    validatorKeyFields pre <+: validatorKeyFields after := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  -- The upgrade first carries the registry, so the two folds start from the same key fields.
  exact ((BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
    (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok)
      compounded)).keyFieldsPrefix

/-- An upgrade to a fork before PQ keeps the key fields of each validator.

The upgrade from Heze to PQ is the only other one, and it rewrites them. -/
private theorem keyFields_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    validatorKeyFields pre.state <+: validatorKeyFields post.val.state := by
  have carried {fork later : Fork} {state : BeaconState preset fork}
      {after : BeaconState preset later} (same : after.validators.data = state.validators.data) :
      validatorKeyFields state <+: validatorKeyFields after := by
    unfold validatorKeyFields
    rw [same]
    exact List.prefix_refl _
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq] at computed
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact carried (upgradeToAltair_spec upgraded).1
  case altair | bellatrix | shapella =>
    subst computed
    exact carried rfl
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact keyFields_upgradeToElectra upgraded
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact carried (upgradeToFulu_spec upgraded).1
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact carried (upgradeToGloas_spec upgraded).1
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact carried rfl
  case hegota =>
    -- This upgrade ends at PQ, which `early` excludes.
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)

/-- A chain step that does not cross into PQ keeps the key fields of each validator. -/
private theorem keyFields_chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) (within : PqUncrossed first.fork last.fork) :
    validatorKeyFields first.state <+: validatorKeyFields last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact (keyFields_advanceSlot slotOk).trans <|
      processUpgrades_induction_within (forked := ⟨first.fork, advanced⟩)
        (property := fun post => validatorKeyFields advanced <+: validatorKeyFields post.state)
        (fun before ok early => before.trans (keyFields_upgradeNext ok early))
        (List.prefix_refl _) upgrades within
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact (frame_processBlock blockRun.processedOk).keyFieldsPrefix

/-- A run that does not cross into PQ keeps the key fields of each validator. -/
private theorem keyFields_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (within : PqUncrossed first.fork last.fork) :
    validatorKeyFields first.state <+: validatorKeyFields last.state := by
  induction run with
  | nil => exact List.prefix_refl _
  | @snoc middle last pre step ih =>
    obtain ⟨before, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    exact (ih before).trans (keyFields_chainStep step.chainStep stepWithin)

/-- A run that does not cross into PQ keeps every validator's leanXMSS key and VRF root.

The upgrade from Heze to PQ rewrites both, and `within` excludes only that step.

Before Izar the specification has neither field, so the content is in the runs from PQ. -/
theorem Run.validator_xmssPubkey_vrfRoot_fixed {first last : ForkedBeaconState preset}
    {index : Nat} {validator : Validator}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run either ends before PQ or starts at PQ or later.
    (within : PqUncrossed first.fork last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index]? = some validator) :
    -- The same index holds a record `later` in `last`
    ∃ later, last.state.validators.data[index]? = some later ∧
      -- with the same leanXMSS public key
      later.xmssPubkey = validator.xmssPubkey ∧
      -- and the same VRF root.
      later.vrfRoot = validator.vrfRoot := by
  obtain ⟨later, laterFound, same⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix (keyFields_run run within) found
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  exact ⟨later, laterFound, same.2⟩

/-- From PQ, a reveal accepted by the RANDAO step opens the proposer's initial VRF root. -/
theorem Run.randaoReveal_opens_initial_vrfRoot {first last : ForkedBeaconState preset}
    {index : ValidatorIndex} {validator : Validator}
    {body : BeaconBlockBody preset last.fork} {after : BeaconState preset last.fork}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run starts at PQ or later.
    (pq : Fork.pq ≤ first.fork)
    -- The end state is at PQ or later, which the run implies and the reveal of the body needs.
    (late : Fork.pq ≤ last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index.toNat]? = some validator)
    -- The beacon proposer of `last` has index `index`.
    (proposes : getBeaconProposerIndex last.state = .ok index)
    -- The RANDAO step of `body` succeeds on `last`.
    (revealed : processRandao config checks last.state body = .ok after) :
    -- The body's VRF reveal is a valid proof against the validator's initial VRF root.
    isValidVrfProof validator.vrfRoot last.state.slot
      (body.vrfReveal (Nat.le_trans (by decide) late)) = true := by
  obtain ⟨step, -⟩ := processRandao_eq revealed
  have same : step.index = index := Except.ok.inj (step.indexOk.symm.trans proposes)
  obtain ⟨later, laterFound, -, root⟩ :=
    Run.validator_xmssPubkey_vrfRoot_fixed run (.of_pq_le pq) found
  have valid := step.revealOk
  rw [randaoRevealValid_of_pq_le (Nat.le_trans (by decide) late), same] at valid
  simpa only [getValidatorVrfRoot, laterFound, root, Except.ok.injEq] using valid

end EthLib.Consensus
