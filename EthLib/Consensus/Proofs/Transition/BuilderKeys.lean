module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.BuilderRegistry
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Builders
import EthLib.Consensus.Proofs.Transition.DepositKeys
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.StateTransition
import Mathlib.Data.List.Nodup
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: every builder key passes key validation, and no two builders share a key

A run that does not cross into Izar keeps each law of the builder keys that a new key keeps.

With the BLS checks, a run to a fork before Izar keeps every key valid.

With any checks, every run keeps the keys distinct, also across the upgrade to Izar.

There a builder without a registration takes a key derived from its BLS key.

So the proof assumes that no registration names such a key, and that no two of them are equal.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A key keeps a law of lists of keys when it joins a list that lacks it.

It may take the place of the key at a position, or come at the end. -/
def JoinsLaw (law : List BLSPubkey → Prop) (key : BLSPubkey) : Prop :=
  ∀ {keys : List BLSPubkey}, law keys → key ∉ keys →
    (∀ i, law (keys.set i key)) ∧ law (keys ++ [key])

/-- A law of lists of builder keys that a new key keeps.

The empty list meets it.

A key that the list lacks, with a deposit signature that the check accepts, keeps it. -/
structure BuilderKeyLaw (config : Config) (checks : SignatureChecks)
    (law : List BLSPubkey → Prop) : Prop where
  /-- The empty list meets the law. -/
  nil : law []
  /-- A new key with an accepted deposit signature may join. -/
  joins {key : BLSPubkey} {domainType : DomainType} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature} :
    isValidDepositMessageSignature config checks domainType key withdrawalCredentials amount
      signature = .ok true →
    JoinsLaw law key

/-- The keys of the builder registry, in order, meet a law; a state before Gloas has none. -/
def BuilderKeysHold (law : List BLSPubkey → Prop) (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, law (builderKeys state gloas)

/-- A step of the registry keeps a law of new keys, since only a new key joins it.

Blocks take such steps before Izar. -/
theorem BuilderKeyLaw.of_registryStep {law : List BLSPubkey → Prop}
    -- The law holds for the empty list and is kept by each new key with an accepted signature.
    (lawful : BuilderKeyLaw config checks law) {epoch : Epoch} {before after : Array Builder}
    -- A step leads from the builders `before` to the builders `after`.
    (step : BuilderRegistryStep config checks epoch before after)
    -- The keys of `before` meet the law.
    (held : law (before.toList.map (·.pubkey))) :
    -- The keys of `after` meet the law.
    law (after.toList.map (·.pubkey)) := by
  obtain ⟨deposited, deposits, kept⟩ := step
  -- A registration holds the key, so the same registrations keep the law.
  have registered {one two : Array Builder}
      (same : two.map Builder.registration = one.map Builder.registration)
      (held : law (one.toList.map (·.pubkey))) : law (two.toList.map (·.pubkey)) := by
    have keys := congrArg (fun builders => builders.toList.map (·.pubkey)) same
    simp only [Array.toList_map, List.map_map] at keys
    exact Eq.mpr (congrArg law keys) held
  refine registered kept ?_
  clear kept
  induction deposits with
  | refl => exact held
  | tail _ step ih =>
    cases step with
    | replaced _ _ joins =>
      obtain ⟨_, _, -, accepted⟩ := joins.accepted
      simpa [Array.toList_set, List.map_set] using (lawful.joins accepted ih joins.fresh).1 _
    | added joins =>
      obtain ⟨_, _, -, accepted⟩ := joins.accepted
      simpa [Array.toList_push] using (lawful.joins accepted ih joins.fresh).2
    | toppedUp _ same _ _ => exact registered (by grind) ih

namespace BuilderKeysHold

variable {law : List BLSPubkey → Prop}

/-- A state before Gloas meets every law. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysHold law state :=
  fun gloas => absurd gloas (Nat.not_le_of_lt early)

/-- A state with the same key at each position of the registry keeps the law. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysHold law after := by
  intro gloas
  have same : builderKeys after gloas = builderKeys state gloas :=
    List.ext_getElem? fun i => by
      simp only [builderKeys, List.getElem?_map, Array.getElem?_toList, keys gloas i]
  rw [same]
  exact held gloas

/-- A state with the same builders keeps the law. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    (builders : after.builders = state.builders) : BuilderKeysHold law after :=
  held.of_keys fun _ _ => by rw [builders]

/-- Writing a builder with the key it had keeps the law. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysHold law state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysHold law (state.putBuilder gloas index inside builder) :=
  held.of_keys fun _ i => by
    by_cases here : index = i
    · subst here
      simp [BeaconState.putBuilder, Array.getElem?_eq_getElem inside, same]
    · simp [BeaconState.putBuilder, here]

/-- Adding a builder with a new key that may join keeps the law. -/
theorem addBuilderToRegistry
    {state after : BeaconState preset fork}
    -- The builder keys of `state` meet the law.
    (held : BuilderKeysHold law state)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- These are the fields of the new builder.
    {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot} {xmssPubkey : XMSSPubkey}
    -- The key is that of no builder of `state`.
    (unknown : findBuilderByPubkey state gloas pubkey = none)
    -- The key may join a list that lacks it.
    (joins : JoinsLaw law pubkey)
    -- Adding the builder to the registry of `state` succeeds with the state `after`.
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot
      xmssPubkey = .ok after) :
    -- The builder keys of `after` meet the law.
    BuilderKeysHold law after := by
  have fresh := findBuilderByPubkey_eq_none_iff.mp unknown
  unfold Consensus.addBuilderToRegistry at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, computed⟩ := computed
  split at computed
  · -- The key replaces the one at a reused position.
    cases computed
    intro _
    simpa [builderKeys, BeaconState.putBuilder, Array.toList_set, List.map_set] using
      (joins (held gloas) fresh).1 _
  · -- The key comes at the end.
    cases computed
    intro _
    simpa [builderKeys, Array.toList_push] using (joins (held gloas) fresh).2

/-- An exit of a builder keeps the law. -/
theorem initiateBuilderExit {state after : BeaconState preset fork}
    (held : BuilderKeysHold law state) {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (exited : initiateBuilderExit config state gloas index = .ok after) :
    BuilderKeysHold law after := by
  simp only [Consensus.initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨builder, found, _, -, set⟩ := exited
  obtain ⟨inside, rfl⟩ := setBuilder_ok set
  refine held.putBuilder_same inside ?_
  have read := getBuilder_eq_ok_iff.mp found
  simp only [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
  rw [read]

/-- A builder deposit request keeps a law of new keys. -/
theorem processBuilderDepositRequest (lawful : BuilderKeyLaw config checks law)
    -- From Izar a new key joins with no signature.
    (unsigned : .izar ≤ fork → ∀ key, JoinsLaw law key)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BuilderKeysHold law after := by
  unfold Consensus.processBuilderDepositRequest applyBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact held
  simp only at computed
  split at computed
  · rename_i unknown
    split at computed
    · -- From Izar the new key joins, and a deposit with a legacy key starts its exit.
      rename_i late
      simp only [late, ↓reduceIte] at unknown
      simp only [bind_ok_iff] at computed
      obtain ⟨_, -, added, addedOk, computed⟩ := computed
      have joined := held.addBuilderToRegistry unknown (unsigned late _) addedOk
      split at computed
      · exact joined.initiateBuilderExit (liftAccessor_ok.mp computed)
      · cases computed
        exact joined
    · -- Before Izar it joins only when the check accepts its signature.
      rename_i early
      simp only [early, ↓reduceIte] at unknown
      simp only [bind_ok_iff] at computed
      obtain ⟨accepted, acceptedOk, computed⟩ := computed
      split at computed
      · rename_i yes
        subst yes
        exact held.addBuilderToRegistry unknown (lawful.joins acceptedOk) computed
      · cases computed
        exact held
  · -- A known key keeps its builder, with a new balance and withdrawable epoch.
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · cases computed
      exact held
    split at computed
    all_goals
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.putBuilder_same _ rfl

/-- A builder exit request keeps the law. -/
theorem processBuilderExitRequest {state after : BeaconState preset fork}
    (held : BuilderKeysHold law state) {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysHold law after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact held
  exact held.initiateBuilderExit exited

/-- The payload of the parent keeps a law of new keys. -/
theorem processParentExecutionPayload (lawful : BuilderKeyLaw config checks law)
    -- From Izar a new key joins with no signature.
    (unsigned : .izar ≤ fork → ∀ key, JoinsLaw law key)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BuilderKeysHold law after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · exact held
  -- The payment and the requests of validators keep the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have consolidated := (held.of_eq (settleParentPayment_builders settledOk)).of_eq frame.builders
  -- The requests of builders keep the law one at a time.
  have deposited := foldlM_ok_invariant (BuilderKeysHold law)
    (fun _ _ _ before ok => before.processBuilderDepositRequest lawful unsigned ok) consolidated
    buildersOk
  exact (foldlM_ok_invariant (BuilderKeysHold law)
    (fun _ _ _ before ok => before.processBuilderExitRequest ok) deposited exitsOk).of_eq rfl

/-- A block keeps a law of new keys. -/
theorem processBlock (lawful : BuilderKeyLaw config checks law)
    -- From Izar a new key joins with no signature.
    (unsigned : .izar ≤ fork → ∀ key, JoinsLaw law key)
    {state after : BeaconState preset fork} (held : BuilderKeysHold law state)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    BuilderKeysHold law after := by
  refine if gloas : .glamsterdam ≤ fork then ?_ else of_lt after (Nat.lt_of_not_le gloas)
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, afterFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have parentedHeld := held.processParentExecutionPayload lawful unsigned parentOk
  -- The header writes no builder.
  have headedHeld : BuilderKeysHold law headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact parentedHeld.of_eq rfl
  -- The withdrawals write only balances of builders.
  have withdrawnHeld : BuilderKeysHold law withdrawn :=
    headedHeld.of_keys fun gloas' i =>
      processWithdrawals_builderKeys (gloas := gloas') withdrawnOk i
  have biddedHeld := withdrawnHeld.of_eq (processExecutionPayloadBid_builders gloas biddedOk)
  have votedHeld := biddedHeld.of_eq votedFrame.builders
  have operatedHeld := votedHeld.of_eq (processOperations_builders gloas operatedOk)
  exact operatedHeld.of_eq afterFrame.builders

/-- Onboarding one pending deposit keeps a law of new keys. -/
theorem onboardDeposit (lawful : BuilderKeyLaw config checks law)
    {validatorKeys : List BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (held : BuilderKeysHold law pair.1)
    (computed : onboardDeposit config checks validatorKeys pair deposit = .ok after) :
    BuilderKeysHold law after.1 := by
  obtain ⟨state, kept⟩ := pair
  dsimp only [Consensus.onboardDeposit] at computed
  split at computed
  · cases computed
    exact held
  split at computed
  · -- A known builder keeps its key, with a new balance.
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    cases computed
    exact held.putBuilder_same _ rfl
  · -- A new key joins only when the check accepts its signature, in the deposit domain.
    rename_i unknown
    obtain ⟨accepted, acceptedOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · rename_i yes
      subst yes
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.addBuilderToRegistry unknown (lawful.joins acceptedOk) addedOk
    -- Otherwise the deposit stays in the queue or is dropped, and the state is kept.
    · split at computed
      · cases computed
        exact held
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      split at computed <;> cases computed <;> exact held

/-- The upgrade to Gloas meets a law of new keys. -/
theorem upgradeToGloas (lawful : BuilderKeyLaw config checks law)
    {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) : BuilderKeysHold law after := by
  simp only [Consensus.upgradeToGloas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨root, -, window, -, onboarded⟩ := computed
  unfold onboardBuildersFromPendingDeposits at onboarded
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp onboarded
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- The registry starts empty, and each pending deposit keeps the law.
  have empty : BuilderKeysHold law
      { upgradeGloasFields config pre root with ptcWindow := fun _ => window } := by
    intro gloas
    simpa [builderKeys, upgradeGloasFields] using lawful.nil
  have onboardedHeld := foldlM_ok_invariant (fun pair => BuilderKeysHold law pair.1)
    (fun _ _ _ before ok => before.onboardDeposit lawful ok) empty foldedOk
  exact onboardedHeld.of_eq rfl

/-- An upgrade to a fork before Izar keeps a law of new keys. -/
theorem upgradeNext (lawful : BuilderKeyLaw config checks law) {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (early : post.val.fork < .izar)
    (held : BuilderKeysHold law pre.state) (computed : upgradeNext config checks pre = .ok post) :
    BuilderKeysHold law post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.altair < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.bellatrix < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.shapella < .glamsterdam by decide)
  · subst computed
    exact of_lt _ (show Fork.dencun < .glamsterdam by decide)
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.pectra < .glamsterdam by decide)
  · obtain ⟨_, -, rfl⟩ := computed
    exact of_lt _ (show Fork.fusaka < .glamsterdam by decide)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToGloas lawful upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro _
    exact held (show Fork.glamsterdam ≤ .glamsterdam by decide)
  · -- The upgrade from Heze ends at PQ, which comes after Izar.
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (show ¬ Fork.pq < .izar by decide)

/-- A step that does not cross into Izar keeps a law of new keys. -/
theorem step (lawful : BuilderKeyLaw config checks law) {x y : ForkedBeaconState preset}
    -- The step ends before Izar, or starts from Izar on.
    (uncrossed : IzarUncrossed x.fork y.fork)
    -- From Izar a new key joins with no signature.
    (unsigned : .izar ≤ x.fork → ∀ key, JoinsLaw law key)
    (step : Step config checks x y) (held : BuilderKeysHold law x.state) :
    BuilderKeysHold law y.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- A slot keeps the builders, and each upgrade keeps the law.
    have slot : BuilderKeysHold law advanced :=
      held.of_keys fun gloas _ => by rw [advanceSlot_builders gloas advancedOk]
    rcases uncrossed with early | late
    · exact processUpgrades_induction
        (property := fun u => u.fork < .izar → BuilderKeysHold law u.state)
        (fun {_ post} before stepOk early =>
          (before (Nat.lt_trans post.property early)).upgradeNext lawful early stepOk)
        (fun _ => slot) upgraded early
    · -- From Izar no upgrade follows.
      have same := fork_eq_of_chainSteps_of_izar (.single (.slot computed)) late
      rw [processUpgrades_eq_of_fork_le upgraded (Nat.le_of_eq (congrArg Fork.ctorIdx same))]
      exact slot
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact held.processBlock lawful unsigned blockRun.processedOk

end BuilderKeysHold

/-- A run that does not cross into Izar keeps a law of new keys.

A key joins the registry only when no builder has it, and every other step keeps the keys.

Before Izar a key joins only with a deposit signature that the check accepts.

The start of the run must meet the law, as every state before Gloas does. -/
theorem Run.builderKeysHold {law : List BLSPubkey → Prop}
    (lawful : BuilderKeyLaw config checks law)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- The run ends before Izar, or starts from Izar on.
    (uncrossed : IzarUncrossed x.fork y.fork)
    -- From Izar a new key joins with no signature.
    (unsigned : .izar ≤ x.fork → ∀ key, JoinsLaw law key)
    (start : BuilderKeysHold law x.state) : BuilderKeysHold law y.state := by
  induction run with
  | nil => exact start
  | snoc pre step ih =>
    have forward := fork_le_of_chainSteps pre.chainSteps
    have back := step.chainStep.fork_le
    refine BuilderKeysHold.step lawful (uncrossed.suffix forward) (fun late => unsigned ?_) step
      (ih (uncrossed.prefix back))
    -- A run that ends before Izar has no state from Izar.
    exact uncrossed.resolve_left fun early =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le early (Nat.le_trans late back))

/-- Each key of a list passes key validation. -/
def KeysPassValidation (keys : List BLSPubkey) : Prop :=
  ∀ key ∈ keys, ∃ point, G1.keyValidatePoint key.bytes = .ok point

/-- With the BLS checks, a new key keeps the keys valid, since its signature verifies under it. -/
theorem BuilderKeyLaw.keysPassValidation : BuilderKeyLaw config .bls KeysPassValidation where
  nil := by simp [KeysPassValidation]
  joins signed _ held _ := by
    refine ⟨fun i key member => ?_, fun key member => ?_⟩
    · rcases List.mem_or_eq_of_mem_set member with old | rfl
      · exact held key old
      · exact keyValidatePoint_of_isValidDepositMessageSignature signed
    · rcases List.mem_append.mp member with old | single
      · exact held key old
      · rw [List.mem_singleton.mp single]
        exact keyValidatePoint_of_isValidDepositMessageSignature signed

/-- Every key of the builder registry passes key validation; a state before Gloas has none. -/
def BuilderKeysValid (state : BeaconState preset fork) : Prop :=
  BuilderKeysHold KeysPassValidation state

namespace BuilderKeysValid

/-- The keys are valid exactly when the key of each builder of the registry passes validation. -/
theorem iff_forall_mem {state : BeaconState preset fork} :
    BuilderKeysValid state ↔
      ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data,
        ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point := by
  simp [BuilderKeysValid, BuilderKeysHold, builderKeys, KeysPassValidation]

/-- A state before Gloas has valid builder keys. -/
theorem of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysValid state :=
  BuilderKeysHold.of_lt state early

/-- A state with the same key at each position of the registry keeps the validity. -/
theorem of_keys {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (keys : ∀ gloas : .glamsterdam ≤ fork, ∀ i : Nat,
      ((after.builders gloas).data[i]?).map (·.pubkey) =
        ((state.builders gloas).data[i]?).map (·.pubkey)) :
    BuilderKeysValid after :=
  BuilderKeysHold.of_keys held keys

/-- A state with the same builders keeps their validity. -/
theorem of_eq {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    (builders : after.builders = state.builders) : BuilderKeysValid after :=
  BuilderKeysHold.of_eq held builders

/-- Writing a builder with a valid key at a position keeps the validity. -/
theorem putBuilder {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (valid : ∃ point, G1.keyValidatePoint builder.pubkey.bytes = .ok point) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) := by
  rw [iff_forall_mem] at held ⊢
  intro gloas' member found
  rcases Array.mem_or_eq_of_mem_set (w := inside) found with old | rfl
  · exact held gloas' _ old
  · exact valid

/-- Writing a builder with the key it had keeps the validity. -/
theorem putBuilder_same {state : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (same : builder.pubkey = ((state.builders gloas).data[index]).pubkey) :
    BuilderKeysValid (state.putBuilder gloas index inside builder) :=
  BuilderKeysHold.putBuilder_same held inside same

/-- Adding a builder with a valid key keeps the validity. -/
theorem addBuilderToRegistry {state after : BeaconState preset fork} (held : BuilderKeysValid state)
    {gloas : .glamsterdam ≤ fork} {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    (valid : ∃ point, G1.keyValidatePoint pubkey.bytes = .ok point)
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot =
      .ok after) :
    BuilderKeysValid after := by
  unfold Consensus.addBuilderToRegistry at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, computed⟩ := computed
  split at computed
  · cases computed
    exact held.putBuilder _ valid
  · cases computed
    rw [iff_forall_mem] at held ⊢
    intro gloas' builder member
    rcases Array.mem_push.mp member with old | rfl
    · exact held gloas' builder old
    · exact valid

/-- With the BLS checks, before Izar, a builder deposit request keeps the validity. -/
theorem processBuilderDepositRequest (early : fork < .izar) {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config .bls state gloas request = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBuilderDepositRequest BuilderKeyLaw.keysPassValidation
    (fun late => absurd late (Nat.not_le_of_lt early)) held computed

/-- A builder exit request keeps the validity. -/
theorem processBuilderExitRequest {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBuilderExitRequest held computed

/-- With the BLS checks, before Izar, the payload of the parent keeps the validity. -/
theorem processParentExecutionPayload (early : fork < .izar) {state after : BeaconState preset fork}
    (held : BuilderKeysValid state) {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config .bls state gloas body = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processParentExecutionPayload BuilderKeyLaw.keysPassValidation
    (fun late => absurd late (Nat.not_le_of_lt early)) held computed

/-- With the BLS checks, before Izar, a block keeps the validity. -/
theorem processBlock (early : fork < .izar) {state after : BeaconState preset fork}
    (held : BuilderKeysValid state)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config .bls engine state block = .ok after) :
    BuilderKeysValid after :=
  BuilderKeysHold.processBlock BuilderKeyLaw.keysPassValidation
    (fun late => absurd late (Nat.not_le_of_lt early)) held computed

/-- With the BLS checks, onboarding one pending deposit keeps the validity. -/
theorem onboardDeposit {validatorKeys : List BLSPubkey}
    {pair after : BeaconState preset .glamsterdam × Array PendingDeposit} {deposit : PendingDeposit}
    (held : BuilderKeysValid pair.1)
    (computed : onboardDeposit config .bls validatorKeys pair deposit = .ok after) :
    BuilderKeysValid after.1 :=
  BuilderKeysHold.onboardDeposit BuilderKeyLaw.keysPassValidation held computed

/-- With the BLS checks, the upgrade to Gloas makes every builder key valid. -/
theorem upgradeToGloas {pre : BeaconState preset .fusaka} {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config .bls pre = .ok after) : BuilderKeysValid after :=
  BuilderKeysHold.upgradeToGloas BuilderKeyLaw.keysPassValidation computed

/-- With the BLS checks, an upgrade to a fork before Izar keeps the validity. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (early : post.val.fork < .izar) (held : BuilderKeysValid pre.state)
    (computed : upgradeNext config .bls pre = .ok post) :
    BuilderKeysValid post.val.state :=
  BuilderKeysHold.upgradeNext BuilderKeyLaw.keysPassValidation early held computed

/-- With the BLS checks, a step to a fork before Izar keeps the validity. -/
theorem step {x y : ForkedBeaconState preset} (early : y.fork < .izar) (step : Step config .bls x y)
    (held : BuilderKeysValid x.state) : BuilderKeysValid y.state :=
  BuilderKeysHold.step BuilderKeyLaw.keysPassValidation (.inl early)
    (fun late => absurd (Nat.le_trans late step.chainStep.fork_le) (Nat.not_le_of_lt early))
    step held

end BuilderKeysValid

/-- With the BLS checks, a run to a fork before Izar keeps every builder key valid.

Its start must have valid builder keys, as every state before Gloas has. -/
theorem Run.builderKeysValid {x y : ForkedBeaconState preset} (run : Run config .bls x y)
    (early : y.fork < .izar) (start : BuilderKeysValid x.state) : BuilderKeysValid y.state :=
  run.builderKeysHold BuilderKeyLaw.keysPassValidation (.inl early) (fun late => absurd
    (Nat.le_trans late (fork_le_of_chainSteps run.chainSteps)) (Nat.not_le_of_lt early)) start

/-- A key that a list lacks keeps its keys distinct. -/
theorem JoinsLaw.nodup (key : BLSPubkey) : JoinsLaw List.Nodup key := by
  intro keys held fresh
  refine ⟨fun _ => List.Nodup.set held fresh, List.nodup_append.mpr ⟨held, by simp, ?_⟩⟩
  intro old member other single same
  rw [List.mem_singleton.mp single] at same
  exact fresh (same ▸ member)

/-- A new key keeps the keys distinct, with or without a signature. -/
theorem BuilderKeyLaw.nodup : BuilderKeyLaw config checks List.Nodup where
  nil := List.nodup_nil
  joins _ := JoinsLaw.nodup _

/-- No two builders of the registry share a key; a state before Gloas has no builders.

A builder may still share its key with a validator.

The two registries are keyed independently. -/
def BuilderKeysDistinct (state : BeaconState preset fork) : Prop :=
  BuilderKeysHold List.Nodup state

/-- A state before Gloas has distinct builder keys. -/
theorem BuilderKeysDistinct.of_lt (state : BeaconState preset fork) (early : fork < .glamsterdam) :
    BuilderKeysDistinct state :=
  BuilderKeysHold.of_lt state early

/-! ## Distinct keys across the upgrade to Izar -/

/-- No registration names the key that the upgrade to Izar derives for another builder.

The upgrade writes the registered key over the derived one without a comparison.

The specification says of validators that a registered key can never be a derived one.

There it relies on the proof of possession that the registration contract checks.

For builders we rely on the same check, which EIP-8483 asks of their registrations too. -/
def BuilderRegistrationsPossessed (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  ∀ r ∈ (state.builderPqRegistrations heze).data,
    ∀ b ∈ (state.builders (Nat.le_trans (by decide) heze.1)).data,
      b.pubkey ≠ r.builderPubkey → r.pqData ≠ computeLegacyXmssPubkey b.pubkey.bytes

/-- Only a step that crosses from Heze into Izar asks it, of the state after the slot. -/
def Step.BuilderRegistrationsPossessed {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => .izar ≤ after.fork → ∀ advanced,
      advanceSlot config checks before.state = .ok advanced →
      ∀ heze : .hegota ≤ before.fork ∧ before.fork < .izar,
        EthLib.Consensus.BuilderRegistrationsPossessed advanced heze
  | .block (fork := _fork) .. => True

/-- Every step of a run that crosses into Izar holds `Step.BuilderRegistrationsPossessed`. -/
def Run.BuilderRegistrationsPossessed {first last : ForkedBeaconState preset} :
    Run config checks first last → Prop
  | .nil => True
  | .snoc pre step => pre.BuilderRegistrationsPossessed ∧ step.BuilderRegistrationsPossessed

/-- The key that the upgrade to Izar reads for a builder key is that of one of its registrations. -/
private theorem registration_of_builderKeys {pre : BeaconState preset .hegota} {key : BLSPubkey}
    {data : XMSSPubkey} (read : (IzarUpgrade.builderKeys pre)[key]? = some data) :
    ∃ r ∈ (pre.builderPqRegistrations (by decide)).data,
      r.builderPubkey = key ∧ r.pqData = data := by
  unfold IzarUpgrade.builderKeys at read
  dsimp only at read
  rw [← Array.foldl_toList] at read
  -- Each entry of the map comes from a registration that the fold has read.
  have entries : ∀ (rs : List BuilderPQRegistration)
      (live : Std.TreeSet BLSPubkey) (keys : Std.TreeMap BLSPubkey XMSSPubkey) (P : Prop),
      (keys[key]? = some data → P) →
      (∀ r ∈ rs, r.builderPubkey = key → r.pqData = data → P) →
      (rs.foldl (fun keys r => if live.contains r.builderPubkey then
        keys.insert r.builderPubkey r.pqData else keys) keys)[key]? = some data → P := by
    intro rs live
    induction rs with
    | nil => intro keys P start _ found; exact start found
    | cons r rest ih =>
      intro keys P start each found
      refine ih _ P (fun here => ?_) (fun q member => each q (List.mem_cons_of_mem _ member)) found
      dsimp only at here
      split at here
      · rw [Std.TreeMap.getElem?_insert] at here
        split at here
        · rename_i same
          exact each r List.mem_cons_self (by simpa using same) (Option.some.inj here)
        · exact start here
      · exact start here
  refine entries _ _ _ _ (fun empty => by
    rw [Std.TreeMap.getElem?_emptyc] at empty
    cases empty) (fun r member owner same => ?_) read
  exact ⟨r, Array.mem_toList_iff.mp member, owner, same⟩

/-- The upgrade to Izar keeps the builder keys distinct, unless two of them derive one key.

The registrations must hold distinct keys, and name no key derived for another builder. -/
theorem upgradeToIzar1880_builderKeysDistinct {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    -- The upgrade succeeds.
    (ok : upgradeToIzar1880 config pre = .ok post)
    -- No two builders share a key before the upgrade.
    (distinct : BuilderKeysDistinct pre)
    -- The registrations hold distinct keys.
    (keys : PqKeysDistinct pre (by decide))
    -- No registration names the key derived for another builder.
    (possessed : BuilderRegistrationsPossessed pre (by decide)) :
    -- No two builders share a key after the upgrade, or two builder keys derive one key.
    BuilderKeysDistinct post ∨ LegacyKeyCollision (builderKeys pre (by decide)) := by
  by_cases collision : LegacyKeyCollision (builderKeys pre (by decide))
  · exact .inr collision
  refine .inl fun _ => ?_
  obtain ⟨-, -, paid, -⟩ := upgradeToIzar1880_builderFields ok
  obtain ⟨_, -, builders, -, -⟩ := buildersAndPayments_ok paid
  -- The new key depends only on the old one.
  let next (key : BLSPubkey) : XMSSPubkey :=
    ((IzarUpgrade.builderKeys pre)[key]?).getD (computeLegacyXmssPubkey key.bytes)
  have mapped : builderKeys post (by decide) =
      (builderKeys pre (by decide)).map fun key => requestPubkey (next key) := by
    simp only [builderKeys, builders, Array.toList_map, List.map_map]
    rfl
  change (builderKeys post (by decide)).Nodup
  rw [mapped]
  refine List.Nodup.map_on ?_ (distinct (by decide))
  intro one oneIn other otherIn same
  have same : next one = next other := requestPubkey_injective same
  by_contra differ
  obtain ⟨oneBuilder, oneHeld, rfl⟩ := List.mem_map.mp oneIn
  obtain ⟨otherBuilder, otherHeld, rfl⟩ := List.mem_map.mp otherIn
  cases oneRead : (IzarUpgrade.builderKeys pre)[oneBuilder.pubkey]? with
  | none =>
    cases otherRead : (IzarUpgrade.builderKeys pre)[otherBuilder.pubkey]? with
    | none =>
      -- Two derived keys meet only on a collision.
      simp only [next, oneRead, otherRead, Option.getD_none] at same
      exact collision ⟨_, oneIn, _, otherIn, differ, same⟩
    | some data =>
      obtain ⟨r, member, owner, rfl⟩ := registration_of_builderKeys otherRead
      simp only [next, oneRead, otherRead, Option.getD_none, Option.getD_some] at same
      exact possessed r member _ (Array.mem_toList_iff.mp oneHeld) (owner ▸ differ) same.symm
  | some data =>
    obtain ⟨r, member, owner, rfl⟩ := registration_of_builderKeys oneRead
    cases otherRead : (IzarUpgrade.builderKeys pre)[otherBuilder.pubkey]? with
    | none =>
      simp only [next, oneRead, otherRead, Option.getD_none, Option.getD_some] at same
      exact possessed r member _ (Array.mem_toList_iff.mp otherHeld)
        (fun equal => differ (owner.symm.trans equal.symm)) same
    | some data' =>
      -- Two registered keys belong to two registrations, which hold distinct keys.
      obtain ⟨r', member', owner', rfl⟩ := registration_of_builderKeys otherRead
      simp only [next, oneRead, otherRead, Option.getD_some] at same
      have equal := List.inj_on_of_nodup_map keys.2.2 (Array.mem_toList_iff.mpr member)
        (Array.mem_toList_iff.mpr member') same
      exact differ (owner.symm.trans (equal ▸ owner'))

/-- What the upgrades of one slot keep on the way to Izar, from the state after the slot. -/
private structure BuildersReach (config : Config) {f : Fork} (advanced : BeaconState preset f)
    (s : ForkedBeaconState preset) : Prop where
  /-- The fork has not moved back, and the slot is the same. -/
  forward : f ≤ s.fork
  slot : s.state.slot = advanced.slot
  /-- No two builders share a key. -/
  distinct : BuilderKeysDistinct s.state
  /-- The registrations hold distinct keys. -/
  registered : ∀ heze : .hegota ≤ s.fork ∧ s.fork < .izar, PqKeysDistinct s.state heze
  /-- No registration names the key derived for another builder. -/
  possessed : ∀ heze : .hegota ≤ s.fork ∧ s.fork < .izar,
    EthLib.Consensus.BuilderRegistrationsPossessed s.state heze
  /-- From Gloas the builder keys are those after the slot, or Gloas started at this slot. -/
  keys : ∀ gloas : .glamsterdam ≤ s.fork, s.fork < .izar →
    (∃ before : .glamsterdam ≤ f, builderKeys s.state gloas = builderKeys advanced before) ∨
      (f < .glamsterdam ∧ computeEpochAtSlot preset advanced.slot = config.GLOAS_FORK_EPOCH)

/-- An upgrade into Heze starts with no registration of a builder. -/
private theorem upgradeNext_builderRegistrationsPossessed {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (heze : .hegota ≤ y.val.fork ∧ y.val.fork < .izar) :
    EthLib.Consensus.BuilderRegistrationsPossessed y.val.state heze := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro r member
    simp [upgradeHezeFields] at member
  case altair | bellatrix | shapella =>
    subst ok
    exact absurd heze.1 (by dsimp; decide)
  all_goals
    obtain ⟨_, _, rfl⟩ := ok
    first
      | exact absurd heze.1 (by dsimp; decide)
      | exact absurd heze.2 (by dsimp; decide)

/-- A due upgrade to a fork before Izar keeps what `BuildersReach` lists. -/
private theorem BuildersReach.upgradeNext {f : Fork} {advanced : BeaconState preset f}
    {s : ForkedBeaconState preset} {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (reach : BuildersReach config advanced s) (due : upgradeDue config s = true)
    (ok : Consensus.upgradeNext config checks s = .ok t) (early : t.val.fork < .izar) :
    BuildersReach config advanced t.val where
  forward := Nat.le_trans reach.forward (Nat.le_of_lt t.property)
  slot := (upgradeFrame_upgradeNext ok).slot.trans reach.slot
  distinct := BuilderKeysHold.upgradeNext (BuilderKeyLaw.nodup (config := config)
    (checks := checks)) early reach.distinct ok
  registered heze := upgradeNext_pqKeysDistinct ok (fun l b => reach.registered ⟨l, b⟩) heze.1 early
  possessed heze := upgradeNext_builderRegistrationsPossessed ok heze
  keys gloas _ := by
    by_cases before : .glamsterdam ≤ s.fork
    · -- Only Heze follows Gloas before Izar, and its upgrade carries the builders.
      have sEarly := Nat.lt_trans t.property early
      obtain ⟨fork, state⟩ := s
      cases fork <;> try exact absurd before (by dsimp; decide)
      all_goals simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
      · obtain ⟨_, upgraded, rfl⟩ := ok
        obtain rfl := upgradeToHeze_ok_iff.mp upgraded
        exact reach.keys before sEarly
      · obtain ⟨_, _, rfl⟩ := ok
        exact absurd early (by dsimp; decide)
    · -- The upgrade to Gloas is due, so its fork epoch is that of the slot.
      right
      refine ⟨Nat.lt_of_le_of_lt reach.forward (Nat.lt_of_not_le before), ?_⟩
      have same := reach.slot
      obtain ⟨fork, state⟩ := s
      cases fork <;> try exact (before (by dsimp; decide)).elim
      all_goals simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
      case fusaka =>
        rw [← same]
        simpa [upgradeDue, Config.nextConsensusFork] using
          (Bool.and_eq_true_iff.mp due).2
      case altair | bellatrix | shapella =>
        subst ok
        exact absurd gloas (by dsimp; decide)
      all_goals
        obtain ⟨_, _, rfl⟩ := ok
        exact absurd gloas (by dsimp; decide)

/-- **A run keeps the builder keys distinct, also across the upgrade to Izar.**

From Izar a new builder needs no signature, but its key must still be that of no builder. -/
theorem Run.builderKeysDistinct {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- No two builders share a key at the start, as at every state before Gloas.
    (start : BuilderKeysDistinct x.state)
    -- A run from Heze into Izar starts with distinct registered keys, as runs from genesis have.
    (registered : .izar ≤ y.fork →
      ∀ heze : .hegota ≤ x.fork ∧ x.fork < .izar, PqKeysDistinct x.state heze)
    -- At the upgrade to Izar, no registration names the key derived for another builder.
    (possessed : run.BuilderRegistrationsPossessed)
    -- No two BLS keys that the upgrade reads derive one key.
    (clear : NoLegacyKeyCollision run)
    -- Gloas and Izar do not start at the same slot of a run from before Gloas.
    (separate : x.fork < .glamsterdam → .izar ≤ y.fork →
      config.GLOAS_FORK_EPOCH ≠ config.IZAR_FORK_EPOCH) :
    -- No two builders share a key at the end.
    BuilderKeysDistinct y.state := by
  induction run with
  | nil => exact start
  | @snoc middle last pre step ih =>
    have forward := fork_le_of_chainSteps pre.chainSteps
    have back := step.chainStep.fork_le
    have here := ih (fun late => registered (Nat.le_trans late back)) possessed.1
      (fun collision => clear (collision.mono (List.subset_append_left _ _)))
      fun early late => separate early (Nat.le_trans late back)
    by_cases uncrossed : IzarUncrossed middle.fork last.fork
    · exact BuilderKeysHold.step BuilderKeyLaw.nodup uncrossed (fun _ => JoinsLaw.nodup) step here
    have early : middle.fork < .izar := Nat.lt_of_not_le fun late => uncrossed (.inr late)
    have late : .izar ≤ last.fork := Nat.le_of_not_lt fun early => uncrossed (.inl early)
    cases step with
    | block => exact absurd late (Nat.not_le_of_lt early)
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      have registrations := pre.pqKeysDistinct (registered late)
      -- What the slot leaves, before the upgrades that are due at it.
      have first : BuildersReach config advanced ⟨middle.fork, advanced⟩ :=
        { forward := Nat.le_refl _
          slot := rfl
          distinct := here.of_keys fun gloas _ => by rw [advanceSlot_builders gloas advancedOk]
          registered := fun heze => advanceSlot_pqKeysDistinct advancedOk
            (registrations heze.1 heze.2)
          possessed := fun heze => possessed.2 late advanced advancedOk heze
          keys := fun gloas _ => .inl ⟨gloas, rfl⟩ }
      refine (processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun s => (s.fork < .izar → BuildersReach config advanced s) ∧
          (.izar ≤ s.fork → BuilderKeysDistinct s.state))
        (fun {s t} due held ok => ⟨fun tEarly =>
          (held.1 (Nat.lt_trans t.property tEarly)).upgradeNext due ok tEarly, fun tLate => ?_⟩)
        ⟨fun _ => first, fun late => absurd late (Nat.not_le_of_lt early)⟩ upgraded).2 late
      -- Only the upgrade from Heze reaches Izar.
      have reached := held.1
      obtain ⟨fork, state⟩ := s
      cases fork <;>
        simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
      case hegota =>
        obtain ⟨post, izar, rfl⟩ := ok
        have reach := reached (show Fork.hegota < .izar by decide)
        refine (upgradeToIzar1880_builderKeysDistinct izar reach.distinct
          (reach.registered (by dsimp; decide)) (reach.possessed (by dsimp; decide))).resolve_right
            fun collision => ?_
        rcases reach.keys (by dsimp; decide) (by dsimp; decide) with
          ⟨before, same⟩ | ⟨before, atGloas⟩
        · -- The keys that the upgrade reads are those that the run lists.
          have listed : LegacyKeyCollision (builderKeys advanced before) := same ▸ collision
          refine clear (listed.mono ?_)
          intro key member
          simp only [Run.legacyKeys, Step.legacyKeys, early, late, and_self, ↓reduceIte,
            advancedOk, before, ↓reduceDIte]
          exact List.mem_append_right _ (List.mem_append_right _ member)
        · -- Gloas and Izar would start at the same slot.
          refine separate (Nat.lt_of_le_of_lt forward before) late (atGloas.symm.trans ?_)
          rw [← reach.slot]
          simpa [upgradeDue, Config.nextConsensusFork] using (Bool.and_eq_true_iff.mp due).2
      case altair | bellatrix | shapella =>
        subst ok
        exact absurd tLate (by dsimp; decide)
      all_goals
        obtain ⟨_, _, rfl⟩ := ok
        exact absurd tLate (by dsimp; decide)

end EthLib.Consensus
