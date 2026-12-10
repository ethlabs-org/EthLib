module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.ForkChoice.RingStore
public import EthLib.Consensus.Proofs.ForkChoice.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold

/-!
# Proofs: the head of the fork choice can be computed

The head of a store that the handlers build can be computed, before and from Gloas.

This is part of [#2060][issue].

[issue]: https://github.com/ethereum/EthLib/issues/2060
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- From Gloas, the head reads that fit 64 bits for active stakes up to a cap.

A slot longer than one millisecond leaves room to name the slot after a held block.

The reorg threshold, a share of the stake up to the cap, fits too. -/
structure Config.HeadWeightsFit (config : Config) (preset : Preset) (cap : ℕ) : Prop where
  /-- A slot lasts more than one millisecond. -/
  slots : 1 < config.SLOT_DURATION_MS
  /-- The reorg threshold of a stake up to the cap fits in 64 bits. -/
  reorg : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat cap *
    config.REORG_HEAD_WEIGHT_THRESHOLD.toNat < 2 ^ 64

/-- The mainnet head reads fit for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.headWeightsFit_mainnet :
    Config.mainnet.HeadWeightsFit Preset.mainnet (2 * 10 ^ 17) := by
  constructor <;> decide

/-- The minimal head reads fit for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.headWeightsFit_minimal :
    Config.minimal.HeadWeightsFit Preset.minimal (2 * 10 ^ 17) := by
  constructor <;> decide

/-- Every equivocator of a store has a place in a state, when it is active in a held block's state.

It is active there at the epoch of that block's slot.

The weak-head test reads the justified state's balance of each equivocator in a held committee. -/
def ActiveEquivocatorsRegistered (store : Store preset fork) (state : BeaconState preset fork) :
    Prop :=
  ∀ (root : Root) (block : BeaconBlock preset fork) (held : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some held →
    ∀ i ∈ store.equivocatingIndices, ∀ validator : Validator,
      held.validators.data[i.toNat]? = some validator →
      isActiveValidator validator (computeEpochAtSlot preset block.slot) →
      i.toNat < state.validators.data.size

/-- The longest seed lookahead of mainnet exceeds the shortest. -/
theorem Preset.seedLookahead_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- The longest seed lookahead of minimal exceeds the shortest. -/
theorem Preset.seedLookahead_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ Preset.minimal.MAX_SEED_LOOKAHEAD.toNat := by
  decide

namespace Store

variable {config : Config} {store : Store preset fork}

/-- A supporter of a node is among the active indices of the state that counts it.

The registry of the state must stay within the limit of the preset.

From PQ the voters of fork choice must attest in the state's epoch. -/
private theorem mem_active_of_supporter {state : BeaconState preset fork} {node : ForkChoiceNode}
    {v : ValidatorIndex} (within : state.RegistryWithinLimit)
    (votersAttest : store.ForkChoiceVotersAttest config state)
    (member : v ∈ store.supportersOf config state node) :
    v ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  obtain ⟨validator, found, attesting⟩ :=
    attesting_of_mem_supportersOf within votersAttest member
  exact mem_getActiveValidatorIndices_of_attesting found attesting

/-- From PQ each supporter of a held node is among the active indices of a state's epoch.

Only the supporters that the head reads count, not every voter of fork choice.
An on-time voter that is only in the next attesting set need not attest now (r860).
`supportersActive_of_votersAttest` shows that `ForkChoiceVotersAttest` suffices. -/
def SupportersActive (store : Store preset fork) (config : Config)
    (state : BeaconState preset fork) : Prop :=
  .pq ≤ fork → ∀ (node : ForkChoiceNode) (block : BeaconBlock preset fork),
    store.blocks[node.root]? = some block → ∀ v ∈ store.supportersOf config state node,
      v ∈ getActiveValidatorIndices state (getCurrentEpoch state)

/-- Voters of fork choice that attest in a state's epoch make its supporters active there. -/
theorem supportersActive_of_votersAttest {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit)
    (votersAttest : store.ForkChoiceVotersAttest config state) :
    store.SupportersActive config state :=
  fun _ _ _ _ _ member => mem_active_of_supporter within votersAttest member

/-- A supporter of a held node is among the active indices of the state that counts it. -/
private theorem mem_active_of_held_supporter {state : BeaconState preset fork}
    {node : ForkChoiceNode} {block : BeaconBlock preset fork} {v : ValidatorIndex}
    (within : state.RegistryWithinLimit) (supporters : store.SupportersActive config state)
    (found : store.blocks[node.root]? = some block)
    (member : v ∈ store.supportersOf config state node) :
    v ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  by_cases pq : Fork.pq ≤ fork
  · exact supporters pq node block found v member
  · exact mem_active_of_supporter within (ForkChoiceVotersAttest.of_lt (Nat.lt_of_not_le pq) state)
      member

/-- The votes for a held node can be read from any state of small enough stake.

The registry of that state must be within its limit.

The score is the stake of the supporters of the node, at most the active stake of that state. -/
private theorem getAttestationScore_exists
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {balances : List (ValidatorIndex × Gwei)}
    (balancesOk : store.forkChoiceBalances config state = .ok balances)
    (supporters : store.SupportersActive config state)
    (small : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset < 2 ^ 64) :
    ∃ score, store.getAttestationScore config node state = .ok score ∧
      score.toNat ≤ stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
      score.toNat = stake (fun v => balanceAt state v.toNat)
        (store.supportersOf config state node) := by
  -- Each counted vote names a held block, so its check can be computed.
  have checked : ∀ entry ∈ balances, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ d, (store.getSupportedNode message >>= (store.isAncestor · node)) = .ok d := by
    intro entry _ message latest _
    obtain ⟨attestation, rfl, origin⟩ := forward.votesHaveOrigins latest
    obtain ⟨voted, votedFound, -⟩ := origin.voted
    obtain ⟨supported, supportedOk⟩ := getSupportedNode_exists (store := store)
      (message := LatestMessage.ofAttestation attestation) votedFound
    obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le
      (forward.reachable.parentsBelow anchorSlot unknown) found
      (fun _ _ f orphan => forward.reachable.orphans_le anchorSlot f orphan found)
      (start := supported) (by rw [getSupportedNode_root supportedOk]; exact votedFound)
    exact ⟨d, by rw [supportedOk]; exact dOk⟩
  -- The counted balances are the stake of the supporters, all of them active.
  have bound : (balances.map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum ≤
      stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    rw [← stake_supportersOf_eq_sum within balancesOk]
    exact stake_mono fun v member =>
      List.mem_toFinset.mpr (mem_active_of_held_supporter within supporters found member)
  rw [store.getAttestationScore_eq_of_checked balancesOk checked]
  dsimp only
  have fits : ¬ 2 ^ 64 ≤ (balances.map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by omega
  simp only [fits, ↓reduceIte]
  have scoreEq := UInt64.toNat_ofNat_of_lt' (n := (balances.map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum)
    (by simp only [UInt64.size]; omega)
  exact ⟨_, rfl, by rw [scoreEq]; exact bound,
    by rw [scoreEq, stake_supportersOf_eq_sum within balancesOk]⟩

/-- The walk from a held node can be computed when every held node weighs and has a tiebreaker. -/
private theorem getHeadFrom_exists (lower : store.ParentsBelow)
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    (weighs : ∀ (n : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[n.root]? = some block → ∃ w, store.getWeight config tally n = .ok w)
    (breaks : ∀ (n : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[n.root]? = some block → ∃ t, store.tiebreaker config n = .ok t) :
    ∀ (head : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[head.root]? = some block →
      ∃ result, store.getHeadFrom config tally nodes head = .ok result := by
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro block found
  obtain ⟨children, childrenOk, held⟩ := getNodeChildren_held lower found
  -- Every child among the nodes weighs.
  obtain ⟨weighted, weightedOk⟩ :
      ∃ weighted, (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) =
        .ok weighted := by
    refine mapM_exists_ok fun c mem => ?_
    obtain ⟨cBlock, cFound, -⟩ := held c (List.mem_filter.mp mem).1
    obtain ⟨w, wOk⟩ := weighs c cBlock cFound
    obtain ⟨t, tOk⟩ := breaks c cBlock cFound
    exact ⟨(c, w, t), weighNode_ok_iff.mpr ⟨rfl, wOk, tOk⟩⟩
  have heaviest : store.heaviestChild config tally nodes head =
      .ok (chooseHeaviest weighted) := by
    simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]
  rw [getHeadFrom, heaviest]
  cases choice : chooseHeaviest weighted with
  | none => exact ⟨head, by simp [bind, Except.bind, pure, Except.pure]⟩
  | some child =>
    obtain ⟨key, mem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ mem
    obtain ⟨rfl, -, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cBlock, cFound, lowerRank⟩ := held _ (List.mem_filter.mp cMem).1
    simp only [bind, Except.bind, lowerRank, ↓reduceDIte]
    exact ih _ lowerRank cBlock cFound

/-- Every proposer score is at most `(2^64 - 1) / 100`.

It is a 64-bit product divided by 100. -/
private theorem computeProposerScore_le {config : Config} {state : BeaconState preset fork}
    {score : Gwei}
    (computed : computeProposerScore config state = .ok score) :
    score.toNat ≤ (2 ^ 64 - 1) / 100 := by
  unfold computeProposerScore calculateCommitteeFraction at computed
  -- From PQ the total reads the next attesting set; the score is the same quotient either way.
  have tail : ∀ {balances : List (ValidatorIndex × Gwei)},
      (do
        let total ← (getTotalBalance state (balances.map (·.1))).mapError .accessor
        let committeeWeight ← (divChecked total preset.SLOTS_PER_EPOCH).mapError .arith
        return (← (mulChecked committeeWeight config.PROPOSER_SCORE_BOOST).mapError .arith) / 100 :
        Except ForkChoiceError Gwei) = .ok score → score.toNat ≤ (2 ^ 64 - 1) / 100 := by
    intro balances ok
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, product, -, rfl⟩ := ok
    rw [UInt64.toNat_div]
    have := product.toNat_lt
    exact Nat.div_le_div_right (by omega)
  dsimp only at computed
  split at computed
  · obtain ⟨_, -, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
    exact tail rest
  · obtain ⟨_, -, rest⟩ := bind_ok_iff.mp computed
    exact tail rest

/-! ## The boosted root is zero or a held block -/

/-- Updating the checkpoints keeps the boost. -/
theorem updateCheckpoints_boost (j f : Checkpoint) :
    (store.updateCheckpoints j f).proposerBoostRoot = store.proposerBoostRoot := by
  rw [updateCheckpoints_eq]

private theorem updateUnrealizedCheckpoints_boost (j f : Checkpoint) :
    (store.updateUnrealizedCheckpoints j f).proposerBoostRoot = store.proposerBoostRoot := by
  rw [updateUnrealizedCheckpoints_eq]

private theorem onTickPerSlot_boost {checks : SignatureChecks}
    {timeMs : UInt64} {after : Store preset fork}
    (ticked : store.onTickPerSlot config timeMs checks = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨
      after.proposerBoostRoot = Vector.replicate 32 0 := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked
      · obtain ⟨_, rfl⟩ := updateCheckpointsPq_eq ticked
        simp [updateCheckpoints_boost]
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        simp

private theorem storeTargetCheckpointState_boost {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset fork}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold storeTargetCheckpointState at stored
  split at stored
  · simp only [pure, Except.pure, Except.ok.injEq] at stored; subst stored; rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stored
    obtain ⟨_, _, rfl⟩ := stored; rfl

/-- An attestation keeps the boost. -/
theorem onAttestation_boost {checks : SignatureChecks}
    {attestation : Attestation preset fork}
    {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  have := storeTargetCheckpointState_boost storing
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact this
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- An attester slashing keeps the boost. -/
theorem onAttesterSlashing_boost {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  rfl

/-- Recording the timeliness of a block keeps the boost. -/
theorem recordBlockTimeliness_boost {root : Root} {after : Store preset fork}
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨_, _, _, _, _, _, _, _, recorded⟩ := recorded
  split at recorded
  · simp only [bind_ok_iff, Except.ok.injEq] at recorded
    obtain ⟨_, _, rfl⟩ := recorded
    rfl
  · cases recorded
    rfl

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  unfold updateProposerBoostRoot at updated
  split at updated
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  simp only [bind_ok_iff, pure_bind] at updated
  obtain ⟨_, _, _, _, _, _, updated⟩ := updated
  split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
    subst updated <;> simp

/-- Pulling up the checkpoints of a block keeps the boost. -/
theorem computePulledUpTip_boost {checks : SignatureChecks}
    {root : Root} {after : Store preset fork}
    (pulled : store.computePulledUpTip config root checks = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, found, counted, countedOk, block, -, epoch, -, pulled⟩ := pulled
  split at pulled
  · obtain ⟨_, rfl⟩ := updateCheckpointsPq_eq pulled
    simp [updateCheckpoints_boost, updateUnrealizedCheckpoints_boost]
  · simp only [pure, Except.pure, Except.ok.injEq] at pulled
    subst pulled
    simp [updateUnrealizedCheckpoints_boost]

/-- The boosted root of a reachable store is zero, or a held block whose parent is held.

The anchor store has none, a new slot drops it, and a block can only boost itself.

A new block's parent is held, since the store holds its state.

The other handlers keep the boost and the blocks. -/
private theorem Reachable.boostHeld {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : Reachable config anchorState anchorBlock store) :
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset fork}, s'.proposerBoostRoot = s.proposerBoostRoot →
      s'.blocks = s.blocks →
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent) →
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s'.blocks[s'.proposerBoostRoot]? = some block ∧
          s'.blocks[block.parentRoot]? = some parent) := by
    intro s s' boost blocks holds
    rw [boost, blocks]; exact holds
  induction reachable with
  | anchor made =>
    left
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    rfl
  | tick _ ticked ih =>
    obtain ⟨tickSlot, caught, -, caughtUp, last⟩ := onTick_ok ticked
    have caughtHolds := catchUp_preserves (P := fun s : Store preset fork =>
        s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
          s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent)
      (fun holds tick => by
        rcases onTickPerSlot_boost tick with same | zero
        · exact keep same (onTickPerSlot_frame tick).2.2.2.1 holds
        · exact .inl zero) ih caughtUp
    rcases onTickPerSlot_boost last with same | zero
    · exact keep same (onTickPerSlot_frame last).2.2.2.1 caughtHolds
    · exact .inl zero
  | @block s a c src sg prior added ih =>
    cases rootOk : Serialization.Ssz.SszType.hashTreeRoot sg.message with
    | error e => simp [onBlock, rootOk, bind, Except.bind, Except.mapError] at added
    | ok blockRoot =>
    by_cases known : s.blocks.contains blockRoot
    · rw [onBlock_known rootOk known, Except.ok.injEq] at added
      subst added
      exact ih
    obtain ⟨-, pre, -, preFound, -⟩ := onBlock_insert rootOk known added
    obtain ⟨parent, parentFound⟩ := prior.known_of_blockState preFound
    simp only [onBlock, rootOk, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    unfold addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨state, -, head, -, recorded, recordedOk, timed, timedOk, boosted, boostedOk, moved,
      movedOk, pulledOk⟩ := added
    obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes recordedOk
    have tBoost := recordBlockTimeliness_boost timedOk
    have tBlocks := (recordBlockTimeliness_frame timedOk).2.1
    have bBoost := updateProposerBoostRoot_boost boostedOk
    have bBlocks := (updateProposerBoostRoot_frame boostedOk).2.1
    have pBoost := computePulledUpTip_boost pulledOk
    have pBlocks := (computePulledUpTip_frame pulledOk).2.1
    have mBoost : moved.proposerBoostRoot = boosted.proposerBoostRoot := by
      obtain ⟨_, rfl⟩ := updateCheckpointsPq_eq movedOk
      exact updateCheckpoints_boost _ _
    rw [pBoost, pBlocks, mBoost, (updateCheckpointsPq_frame movedOk).1, bBlocks, tBlocks]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : BeaconBlock preset fork}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot sg.message)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨sg.message, by simp [eq]⟩
      · exact ⟨b, by simp [Std.TreeMap.getElem?_insert, eq, found]⟩
    rcases bBoost with same | inserted
    · rw [same, tBoost]
      rcases ih with zero | ⟨b, p, held, parentHeld⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ s.proposerBoostRoot := fun eq =>
          known (Std.TreeMap.contains_iff_mem.mpr
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [eq, held]; rfl)))
        obtain ⟨p', parentHeld'⟩ := kept parentHeld
        exact ⟨b, p', by simp [Std.TreeMap.getElem?_insert, fresh, held], parentHeld'⟩
    · right
      obtain ⟨p', parentHeld'⟩ := kept parentFound
      exact ⟨sg.message, p', by simp [inserted], parentHeld'⟩
  | attestation _ attested ih =>
    exact keep (onAttestation_boost attested) (onAttestation_frame attested).2.1 ih
  | attesterSlashing _ slashed ih =>
    exact keep (onAttesterSlashing_boost slashed) (onAttesterSlashing_frame slashed).2.1 ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- Before Gloas, the weight of a held node can be computed from the tally of the justified state.

The store must hold that state, with active stake at most `2 * 10^17` Gwei.

The proposer boost must fit that cap. -/
theorem getWeight_exists (before : fork < .glamsterdam)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) :
    ∃ weight, store.getWeight config (store.justifiedTally config) node = .ok weight := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- The votes for a held block can be read.
  --
  -- Each latest vote names a held block, whose walk succeeds.
  --
  -- Their sum is at most the active stake, so it stays below `2^64`.
  have beforePq : fork < .pq := Nat.lt_trans before (by decide)
  -- Before PQ the voters are the unslashed active validators, which attest.
  have balancesOk : store.forkChoiceBalances config state = .ok (unslashedActiveList state) := by
    rw [forkChoiceBalances_of_lt store beforePq, unslashedActiveBalances_ok
      (AttestingSetHeld.of_lt beforePq state _)]
    rfl
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists (config := config) forward
    anchorSlot unknown found (BeaconState.registryWithinLimit_of_lt before state) balancesOk
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq)) (by omega)
  have scoreOk : store.scoreFromTally (store.tallyVotes config state) node = .ok votes := votesOk
  rw [justifiedTally_of_state stateOk]
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨votes, by simp [getWeight, notGloas, zero, scoreOk, bind, Except.bind, pure,
      Except.pure]⟩
  -- The boosted root is zero or a held block, so its walk succeeds too.
  obtain ⟨boostBlock, -, boostFound, -⟩ := forward.reachable.boostHeld.resolve_left zero
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le
    (forward.reachable.parentsBelow anchorSlot unknown) found
    (fun _ _ f orphan => forward.reachable.orphans_le anchorSlot f orphan found)
    (start := ⟨_, .pending⟩) boostFound
  obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists beforePq fits positive
    (BeaconState.registryWithinLimit_of_lt before state) bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  cases d
  · refine ⟨votes + 0, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]
  · refine ⟨votes + proposer, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, getOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt sumLt]

/-- Before Gloas, the head of a store that the handlers build can be computed. -/
theorem getHead_exists (before : fork < .glamsterdam) {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    ∃ head, store.getHead config = .ok head := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- An empty tree of viable nodes gives the empty node of the justified block.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  -- The walk weighs only children among the viable nodes, and each of them is a held block.
  --
  -- A held child sits at a later slot than its held parent, so the walk descends and ends.
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := nodes)
    (forward.reachable.parentsBelow anchorSlot unknown)
    (fun n b f => getWeight_exists before forward anchorSlot unknown positive fits
      stateOk bounded f)
    (fun n _ _ => ⟨0, by simp [tiebreaker, notGloas, pure, Except.pure]⟩) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, notGloas, headOk, bind, Except.bind]⟩

/-! ## From Gloas: the payload decisions and the tiebreaker -/

/-- A held block of a forward store sits at or before its current slot, whose next slot fits.

A slot must last more than one millisecond. -/
private theorem nextSlot_of_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    {root : Root} {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ current, store.getCurrentSlot config = .ok current ∧ block.slot ≤ current ∧
      addChecked block.slot 1 = .ok (block.slot + 1) := by
  have long := UInt64.lt_iff_toNat_lt.mp slots
  obtain ⟨current, currentOk, blocksLe, -⟩ :=
    forward.slots_le_current (UInt64.lt_trans (by decide) slots) anchorSlot
  have below := blocksLe root block found
  have bound := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have fits : block.slot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    have := UInt64.le_iff_toNat_le.mp below
    have : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat ≤ (2 ^ 64 - 1) / 2 :=
      Nat.div_le_div_left (by simp at long; omega) (by omega)
    simp only [UInt64.toNat_one]
    omega
  exact ⟨current, currentOk, below, addChecked_of_lt fits⟩

/-- The decision on the payload of a held node can be computed. -/
private theorem isPreviousSlotPayloadDecision_ok {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      addChecked block.slot 1 = .ok (block.slot + 1) ∧
      store.isPreviousSlotPayloadDecision config node = .ok
        ((block.slot + 1 == current) &&
          (node.payloadStatus == .empty || node.payloadStatus == .full)) := by
  obtain ⟨current, currentOk, -, nextOk⟩ := nextSlot_of_held forward anchorSlot slots found
  refine ⟨current, currentOk, nextOk, ?_⟩
  simp [isPreviousSlotPayloadDecision, block_ok_iff.mpr found, nextOk, currentOk, bind,
    Except.bind, pure, Except.pure, Except.mapError]

/-- From Gloas, whether to extend the payload of a held block of the previous slot can be computed.

The votes of the payload committee, the boosted block and its parent are held. -/
private theorem shouldExtendPayload_ok {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) {current : Slot}
    (currentOk : store.getCurrentSlot config = .ok current)
    (previous : addChecked block.slot 1 = .ok current) :
    ∃ extend, store.shouldExtendPayload config gloas root = .ok extend := by
  have contains : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]; rfl
  obtain ⟨timely, timelyFound⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadTimelinessVote_isSome contains gloas)
  obtain ⟨available, availableFound⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadDataAvailabilityVote_isSome contains gloas)
  have timelyRead : ptcVotes (store.payloadTimelinessVote gloas) root = .ok timely := by
    simp [ptcVotes, timelyFound, pure, Except.pure]
  have availableRead :
      ptcVotes (store.payloadDataAvailabilityVote gloas) root = .ok available := by
    simp [ptcVotes, availableFound, pure, Except.pure]
  have timelyOk : ∀ b, ∃ v, store.payloadTimeliness gloas root b = .ok v := by
    intro b
    unfold payloadTimeliness
    rw [timelyRead]
    by_cases verified : store.isPayloadVerified gloas root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  have availableOk : ∀ b, ∃ v, store.payloadDataAvailability gloas root b = .ok v := by
    intro b
    unfold payloadDataAvailability
    rw [availableRead]
    by_cases verified : store.isPayloadVerified gloas root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  obtain ⟨t, tOk⟩ := timelyOk true
  obtain ⟨a, aOk⟩ := availableOk true
  -- The boosted block and its parent are held.
  have boosted : store.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ boostBlock,
      store.block store.proposerBoostRoot = .ok boostBlock ∧
        ∃ parent, store.block boostBlock.parentRoot = .ok parent := by
    rcases reachable.boostHeld with zero | ⟨boostBlock, parent, held, parentHeld⟩
    · exact .inl zero
    · exact .inr ⟨boostBlock, block_ok_iff.mpr held, parent, block_ok_iff.mpr parentHeld⟩
  unfold shouldExtendPayload
  simp only [block_ok_iff.mpr found, previous, currentOk, Except.mapError, bind, Except.bind,
    ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases verified : store.isPayloadVerified gloas root = true
  · simp only [verified, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- From PQ an extension also reads the votes of the committee, which the store holds.
    simp only [tOk, aOk, timelyRead, availableRead]
    rcases boosted with zero | ⟨boostBlock, boostOk, parent, parentOk⟩
    · repeat' split
      all_goals exact ⟨_, rfl⟩
    · simp only [boostOk]
      repeat' split
      all_goals first
        | exact ⟨_, rfl⟩
        | exact ⟨parentPayloadStatus boostBlock parent == .full, by
            simp [isParentNodeFull, getParentPayloadStatus, parentOk, bind, Except.bind, pure,
              Except.pure]⟩
  · simp [verified, pure, Except.pure]

/-- From Gloas, the payload-status tiebreaker of a held node can be computed. -/
private theorem tiebreaker_exists_of_gloas {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) :
    ∃ t, store.tiebreaker config node = .ok t := by
  obtain ⟨current, currentOk, nextOk, decided⟩ :=
    isPreviousSlotPayloadDecision_ok forward anchorSlot slots found
  simp only [tiebreaker, gloas, ↓reduceDIte, getPayloadStatusTiebreaker, decided, bind,
    Except.bind]
  split
  · rename_i decision
    split
    · exact ⟨_, rfl⟩
    have same : block.slot + 1 = current := by
      simp only [Bool.and_eq_true, beq_iff_eq] at decision
      exact decision.1
    obtain ⟨extend, extendOk⟩ := shouldExtendPayload_ok gloas forward.reachable found currentOk
      (same ▸ nextOk)
    simp only [extendOk]
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## The weak-head test -/

variable (store) in
/-- Every set of validators active in a state or known to equivocate weighs at most a cap there.

The store says which validators are known to equivocate.

The weak-head test adds such weights: the votes for a block and the equivocators of its committees.
-/
def HeadWeightAtMost (cap : ℕ) (state : BeaconState preset fork) : Prop :=
  ∀ T : Finset ValidatorIndex, (∀ v ∈ T,
      v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∨
        v ∈ store.equivocatingIndices) →
    stake (fun v => balanceAt state v.toNat) T ≤ cap

variable (store) in
/-- A cap on the effective balances of a whole registry caps each weight of the weak-head test.

Any set of validators weighs at most the sum of the registry's effective balances. -/
theorem headWeightAtMost_of_effectiveBalanceSum_le {cap : ℕ} {state : BeaconState preset fork}
    (supply : effectiveBalanceSum state ≤ cap) : store.HeadWeightAtMost cap state := by
  intro T _
  refine le_trans ?_ supply
  have whole : stake (balanceAt state) (Finset.range state.validators.data.size) =
      effectiveBalanceSum state := by
    rw [effectiveBalanceSum_eq_sum_range, stake, ← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext
    simp
  rw [← whole]
  unfold stake
  rw [← Finset.sum_image (f := balanceAt state) (g := UInt64.toNat)
    (fun a _ b _ same => UInt64.toNat_inj.mp same)]
  -- A position outside the registry weighs nothing.
  refine Finset.sum_le_sum_of_ne_zero fun n _ nonzero => Finset.mem_range.mpr ?_
  refine Nat.lt_of_not_le fun outside => nonzero ?_
  simp [balanceAt, Array.getElem?_eq_none outside]

/-- Effective balances that sum to at most a cap bound the unslashed members of the next set.

So they suffice for `nextStake`, as `headWeightAtMost_of_effectiveBalanceSum_le` does for `heads`.

The cap on the effective balances is an assumption on the run, as `RunBounded` takes it. -/
theorem nextStake_of_effectiveBalanceSum_le {state : BeaconState preset fork} {cap : ℕ}
    (supply : effectiveBalanceSum state ≤ cap) :
    .pq ≤ fork → ∀ e, addChecked (getCurrentEpoch state) 1 = .ok e →
      stake (fun v => balanceAt state v.toNat)
        ((unslashedBalancesOf state (some (getActiveValidatorIndices state e))).map
          (·.1)).toFinset ≤ cap :=
  fun _ e _ =>
    unslashedStake_le_of_effectiveBalanceSum_le supply (getActiveValidatorIndices state e)

/-- The equivocator weight of some validators sums the stake of each equivocator among them. -/
private theorem equivocatorWeight_eq (equivocators : List ValidatorIndex)
    (state : BeaconState preset fork) (validators : List ValidatorIndex) :
    equivocatorWeight equivocators state validators =
      ((validators.filter equivocators.contains).map fun v => balanceAt state v.toNat).sum := by
  unfold equivocatorWeight
  generalize validators.filter equivocators.contains = members
  induction members with
  | nil => rfl
  | cons v rest ih =>
    cases found : state.validators.data[v.toNat]? <;>
      simp_all [balanceAt]

/-- Before PQ the voters of fork choice, the unslashed active validators, are read. -/
theorem forkChoiceBalances_exists_of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    ∃ balances, store.forkChoiceBalances config state = .ok balances := by
  refine ⟨unslashedActiveList state, ?_⟩
  rw [forkChoiceBalances_of_lt store before, unslashedActiveBalances_ok
    (AttestingSetHeld.of_lt before state _)]
  rfl

/-- The justified state's epoch has a successor even when `get_fork_choice_indices`
returns the core before checking that successor (ring PQ `bc90a2e25`). -/
private theorem nextEpoch_of_forkChoiceBalances {anchorState state : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state) (pq : .pq ≤ fork)
    {balances : List (ValidatorIndex × Gwei)}
    (balancesOk : store.forkChoiceBalances config state = .ok balances) :
    ∃ e, addChecked (getCurrentEpoch state) 1 = .ok e := by
  by_cases early : store.justifiedCheckpoint.epoch < config.PQ_FORK_EPOCH
  · obtain ⟨base, start, baseFound, boundary, origin⟩ :=
      forward.reachable.checkpointStatesFromBlocks (checkpointState_ok_iff.mp stateOk)
    rcases origin with ⟨_, rfl⟩ | ⟨_, _, _, processed⟩
    · -- The clock bounds the slot of an unadvanced block state.
      obtain ⟨current, currentOk, _, statesLe⟩ :=
        forward.slots_le_current (UInt64.lt_trans (by decide) slots) anchorSlot
      have le := UInt64.le_iff_toNat_le.mp (statesLe _ _ baseFound)
      have bound := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
      have long := UInt64.lt_iff_toNat_lt.mp slots
      have half : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat ≤ (2 ^ 64 - 1) / 2 :=
        Nat.div_le_div_left (by simp at long; omega) (by omega)
      exact addChecked_getCurrentEpoch_one_total _ (by omega)
    · -- An advanced state stops at the boundary of the strictly pre-fork epoch.
      have epoch : getCurrentEpoch state = store.justifiedCheckpoint.epoch := by
        rw [getCurrentEpoch, (processSlots_slot processed).2]
        exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) boundary
      have lt := UInt64.lt_iff_toNat_lt.mp early
      have limit := config.PQ_FORK_EPOCH.toNat_lt
      exact ⟨_, addChecked_of_lt (by rw [epoch]; simp only [UInt64.toNat_one]; omega)⟩
  rcases forkChoiceBalances_ok_cases balancesOk with ⟨notPq, -⟩ | ⟨_, indices, indicesOk, -⟩
  · exact absurd pq notPq
  cases nextOk : addChecked (getCurrentEpoch state) 1 with
  | error e => simp [getForkChoiceIndices, early, nextOk, Except.mapError, bind, Except.bind] at indicesOk
  | ok e => exact ⟨e, rfl⟩

/-- The weak-head test of a held block can be computed. -/
private theorem isHeadWeak_exists {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The head reads must fit.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state and each held state must have their registry within the limit.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store)
    -- The anchor state's attesting sets are well formed, which each held state inherits.
    (ring : AttestingSetsWellFormed anchorState)
    -- From PQ the seed lookahead keeps them well formed; `Preset.seedLookahead_mainnet` gives it.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ the preset keeps three attesting sets around the current epoch.
    (window : .pq ≤ fork → RingWindow preset)
    -- The anchor state holds that window, and the attesting set of its block's epoch.
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorHeld : AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot))
    -- The voters of fork choice of the justified state are read.
    --
    -- From PQ the supporters of each held node are active in its epoch.
    {balances : List (ValidatorIndex × Gwei)}
    (balancesOk : store.forkChoiceBalances config state = .ok balances)
    (supporters : store.SupportersActive config state)
    -- From PQ the unslashed members of the next attesting set weigh at most `2 * 10^17` Gwei.
    (nextStake : .pq ≤ fork → ∀ e, addChecked (getCurrentEpoch state) 1 = .ok e →
      stake (fun v => balanceAt state v.toNat)
        ((unslashedBalancesOf state (some (getActiveValidatorIndices state e))).map
          (·.1)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- Take an equivocator active in a held block's state, at its epoch.
    --
    -- It needs a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ weak, store.isHeadWeak config root = .ok weak := by
  have justifiedFound := checkpointState_ok_iff.mp stateOk
  have bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17 :=
    heads _ fun _ active => .inl active
  obtain ⟨headState, headFound, -, -⟩ := forward.reachable.blockStatesFromParents found
  have headWithin := held root headState headFound
  -- The head state's attesting sets are well formed, since the anchor's are.
  have headSets : AttestingSetsWellFormed headState := by
    by_cases pq : Fork.pq ≤ fork
    · exact forward.reachable.attestingSetsWellFormed_of_blockState (lookahead pq) ring headFound
    · exact .of_lt (Nat.lt_of_not_le pq) _
  have headHeld : AttestingSetHeld headState (computeEpochAtSlot preset block.slot) := by
    by_cases pq : Fork.pq ≤ fork
    · exact forward.reachable.attestingSetHeld_of_blockState (window pq) anchor anchorHeld found
        headFound
    · exact .of_lt (Nat.lt_of_not_le pq) _ _
  -- The reorg threshold is the proposer score of a config whose boost is that threshold.
  obtain ⟨threshold, thresholdOk⟩ : ∃ threshold, computeProposerScore
      { config with PROPOSER_SCORE_BOOST := config.REORG_HEAD_WEIGHT_THRESHOLD } state =
        .ok threshold := by
    by_cases pq : Fork.pq ≤ fork
    · obtain ⟨e, eOk⟩ := nextEpoch_of_forkChoiceBalances forward anchorSlot weights.slots
        fit.positive stateOk pq balancesOk
      have eHeld := forward.reachable.attestingSetHeld_next_of_checkpointState (window pq) anchor
        stateOk eOk
      have eBound := nextStake pq e eOk
      exact computeProposerScore_exists_of_pq_unslashed pq ⟨by decide, weights.reorg⟩ fit.positive
        within eOk eHeld eBound
    · exact computeProposerScore_exists (Nat.lt_of_not_le pq) ⟨by decide, weights.reorg⟩
        fit.positive within bounded
  obtain ⟨votes, votesOk, -, votesEq⟩ := getAttestationScore_exists (config := config) forward
    anchorSlot unknown (node := ⟨root, .pending⟩) found within balancesOk supporters (by omega)
  -- The committees of the block's slot read from its state, whose epoch is not past the clock.
  obtain ⟨current, currentOk, slotLe, -⟩ := nextSlot_of_held forward anchorSlot weights.slots found
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have seedRoom : (computeEpochAtSlot preset block.slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    have slotNat := UInt64.le_iff_toNat_le.mp slotLe
    have epochLe : (computeEpochAtSlot preset block.slot).toNat ≤
        (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
      rw [computeEpochAtSlot, UInt64.toNat_div, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    have := fit.seeds
    omega
  have committeeRoom : headState.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ headWithin))
      fit.committees
  obtain ⟨committees, mapped⟩ := mapM_exists_ok (xs := List.range
      (getCommitteeCountPerSlot headState (computeEpochAtSlot preset block.slot)).toNat)
    (f := fun index => getBeaconCommittee headState block.slot index.toUInt64) fun i mem => by
      have lt := List.mem_range.mp mem
      refine getBeaconCommittee_exists seedRoom fit.lookahead (Nat.le_trans headWithin fit.registry)
        committeeRoom fit.positive headHeld headSets.nodup headSets.inRange
        (Base.Uint64.toUInt64_lt_of_lt lt)
  -- From PQ the voters are the indices that the read of the balances took; before PQ, none.
  obtain ⟨voters, votersOk⟩ : ∃ voters, (if pq : .pq ≤ fork then
      store.getForkChoiceIndices config state pq >>= fun indices => .ok (some indices)
      else .ok none) = .ok voters := by
    rcases forkChoiceBalances_ok_cases balancesOk with ⟨pq, -⟩ | ⟨pq, indices, indicesOk, -⟩
    · exact ⟨none, by simp [pq]⟩
    · exact ⟨some indices, by simp [pq, indicesOk, bind, Except.bind]⟩
  set counted := (committees.flatMap Array.toList).filter (fun v => voters.all (·.contains v))
  -- Each equivocating member is active in the block's state, so the justified state holds it.
  have known : ∀ v ∈ counted,
      store.equivocatingIndices.contains v = true → state.validators.data[v.toNat]?.isSome := by
    intro v mem equivocates
    obtain ⟨c, cMem, vIn⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨i, -, cOk⟩ := mapM_ok_mem mapped c cMem
    obtain ⟨validator, vFound, active⟩ := (mem_getActiveValidatorIndices headWithin
      headSets.inRange).mp
      (mem_getActiveValidatorIndices_of_getBeaconCommittee cOk (Array.mem_toList_iff.mp vIn))
    have lt := registered root block headState found headFound v (List.elem_iff.mp equivocates)
      validator vFound (isActiveValidator_of_isAttestingAtFork headSets.active vFound active)
    simp [lt]
  -- The votes leave out the equivocators, and the members are distinct, so the sum is a stake.
  have distinct := getBeaconCommittees_nodup headWithin headSets.nodup
    (committeeCount_fits (computeEpochAtSlot preset block.slot) headSets.nodup headSets.inRange
      committeeRoom).2 mapped
  set members := counted.filter store.equivocatingIndices.contains
  have weightEq : equivocatorWeight store.equivocatingIndices state counted =
      stake (fun v => balanceAt state v.toNat) members.toFinset := by
    rw [equivocatorWeight_eq, stake, List.sum_toFinset _ ((distinct.filter _).filter _)]
  have apart : Disjoint (store.supportersOf config state ⟨root, .pending⟩) members.toFinset := by
    rw [Finset.disjoint_left]
    intro v supporter equivocator
    have counts := voteCountsFor_of_mem_supportersOf supporter
    have contained := (List.mem_filter.mp (List.mem_toFinset.mp equivocator)).2
    simp only [voteCountsFor] at counts
    split at counts <;> simp_all
  have sumLe :
      votes.toNat + equivocatorWeight store.equivocatingIndices state counted ≤ 2 * 10 ^ 17 := by
    rw [votesEq, weightEq, stake, stake, ← Finset.sum_union apart]
    -- Each supporter is active, and each counted member is a known equivocator.
    refine heads _ fun v member => ?_
    rcases Finset.mem_union.mp member with supporter | equivocator
    · left
      exact List.mem_toFinset.mpr (mem_active_of_held_supporter within supporters found supporter)
    · exact .inr (List.elem_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp equivocator)).2)
  exact ⟨_, isHeadWeak_ok_iff.mpr ⟨state, threshold, headState, block, votes, voters, committees,
    justifiedFound, thresholdOk, headFound, found, votesOk, votersOk, mapped, known,
    Nat.lt_of_le_of_lt sumLe (by omega), rfl⟩⟩

/-! ## From Gloas: the weight of a held node -/

/-- From Gloas, whether the boost applies can be computed, under the premises of the weak-head test.
-/
private theorem shouldApplyProposerBoost_exists {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (fit : config.CommitteeWindowsFit preset)
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store)
    (ring : AttestingSetsWellFormed anchorState)
    -- From PQ the seed lookahead keeps them well formed; `Preset.seedLookahead_mainnet` gives it.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ the preset keeps three attesting sets around the current epoch.
    (window : .pq ≤ fork → RingWindow preset)
    -- The anchor state holds that window, and the attesting set of its block's epoch.
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorHeld : AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot))
    {balances : List (ValidatorIndex × Gwei)}
    (balancesOk : store.forkChoiceBalances config state = .ok balances)
    (supporters : store.SupportersActive config state)
    -- From PQ the unslashed members of the next attesting set weigh at most `2 * 10^17` Gwei.
    (nextStake : .pq ≤ fork → ∀ e, addChecked (getCurrentEpoch state) 1 = .ok e →
      stake (fun v => balanceAt state v.toNat)
        ((unslashedBalancesOf state (some (getActiveValidatorIndices state e))).map
          (·.1)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    (registered : ActiveEquivocatorsRegistered store state) :
    ∃ apply, store.shouldApplyProposerBoost config gloas = .ok apply := by
  rcases forward.reachable.boostHeld with zero | ⟨block, parent, found, parentFound⟩
  · exact ⟨false, shouldApplyProposerBoost_of_zero gloas zero⟩
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨false, shouldApplyProposerBoost_of_zero gloas zero⟩
  -- The slot after each held block fits in 64 bits.
  have nextFits : ∀ (root : Root) (other : BeaconBlock preset fork),
      store.blocks[root]? = some other → other.slot.toNat + 1 < 2 ^ 64 := by
    intro root other otherFound
    obtain ⟨-, -, -, nextOk⟩ := nextSlot_of_held forward anchorSlot weights.slots otherFound
    exact (Uint64.addChecked_ok_iff.mp nextOk).1
  have fits := nextFits _ parent parentFound
  -- The boost asks whether the parent of the boosted block is weak.
  --
  -- It asks only when that parent is from the slot just before the boosted block.
  by_cases old : parent.slot.toNat + 1 < block.slot.toNat
  · exact ⟨true, shouldApplyProposerBoost_of_old_parent gloas zero found parentFound old⟩
  -- That test adds the equivocators of the parent's committees to its votes.
  --
  -- So the justified state must cap each set of validators active or known to equivocate.
  --
  -- It must also hold each equivocator active in a held block's state, at that block's epoch.
  --
  -- Each held state must have its registry within the limit, so that its committees can be read.
  obtain ⟨weak, weakOk⟩ := isHeadWeak_exists forward anchorSlot unknown fit weights stateOk within
    held ring lookahead window anchor anchorHeld balancesOk supporters nextStake heads registered
    parentFound
  cases weak
  · exact ⟨true, shouldApplyProposerBoost_of_not_weak gloas zero found parentFound
      (by omega) fits weakOk⟩
  -- After a weak parent, every held block has its timeliness for the payload committee.
  classical
  refine ⟨decide (∀ (root : Root) (other : BeaconBlock preset fork),
      store.blocks[root]? = some other → (store.ptcTimeliness gloas)[root]? = some true →
      other.proposerIndex = parent.proposerIndex →
      other.slot.toNat + 1 = block.slot.toNat → root = block.parentRoot),
    (shouldApplyProposerBoost_eq_ok_iff gloas).mpr (.inr ⟨zero, block, parent, found,
      parentFound, fits, .inr ⟨by omega, .inr ⟨weakOk, fun root other otherFound => ?_,
        decide_eq_true_iff⟩⟩⟩)⟩
  have contains : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, otherFound]
    rfl
  obtain ⟨timely, timelyFound⟩ :=
    Option.isSome_iff_exists.mp (forward.reachable.ptcTimeliness_isSome contains gloas)
  exact ⟨timely, timelyFound, fun _ _ => nextFits root other otherFound⟩

/-- From Gloas, the weight of a held node can be computed from the tally of the justified state.

The premises are those of the weak-head test, and the proposer boost must fit the same cap. -/
theorem getWeight_exists_of_gloas {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state and each held state must have their registries within the limit.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store)
    -- The anchor state's attesting sets are well formed, which each held state inherits.
    (ring : AttestingSetsWellFormed anchorState)
    -- From PQ the seed lookahead keeps them well formed; `Preset.seedLookahead_mainnet` gives it.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ the preset keeps three attesting sets around the current epoch.
    (window : .pq ≤ fork → RingWindow preset)
    -- The anchor state holds that window, and the attesting set of its block's epoch.
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorHeld : AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot))
    -- The voters of fork choice of the justified state are read.
    --
    -- From PQ the supporters of each held node are active in its epoch.
    (balancesOk : ∃ balances, store.forkChoiceBalances config state = .ok balances)
    (supporters : store.SupportersActive config state)
    -- From PQ the unslashed members of the next attesting set weigh at most `2 * 10^17` Gwei.
    (nextStake : .pq ≤ fork → ∀ e, addChecked (getCurrentEpoch state) 1 = .ok e →
      stake (fun v => balanceAt state v.toNat)
        ((unslashedBalancesOf state (some (getActiveValidatorIndices state e))).map
          (·.1)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork} (found : store.blocks[node.root]? = some block) :
    ∃ weight, store.getWeight config (store.justifiedTally config) node = .ok weight := by
  -- The active stake is one of the weights that the head bounds.
  have bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17 :=
    heads _ fun _ active => .inl active
  obtain ⟨balances, balancesOk⟩ := balancesOk
  obtain ⟨_, _, _, decided⟩ :=
    isPreviousSlotPayloadDecision_ok forward anchorSlot weights.slots found
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists (config := config) forward
    anchorSlot unknown found within balancesOk supporters (by omega)
  have scoreOk : store.scoreFromTally (store.tallyVotes config state) node = .ok votes := votesOk
  obtain ⟨apply, applyOk⟩ := shouldApplyProposerBoost_exists gloas forward anchorSlot unknown fit
    weights stateOk within held ring lookahead window anchor anchorHeld balancesOk supporters
    nextStake heads registered
  obtain ⟨proposer, proposerOk⟩ : ∃ proposer, computeProposerScore config state = .ok proposer := by
    by_cases pq : Fork.pq ≤ fork
    · obtain ⟨e, eOk⟩ := nextEpoch_of_forkChoiceBalances forward anchorSlot weights.slots
        fit.positive stateOk pq balancesOk
      have eHeld := forward.reachable.attestingSetHeld_next_of_checkpointState (window pq) anchor
        stateOk eOk
      have eBound := nextStake pq e eOk
      exact computeProposerScore_exists_of_pq_unslashed pq fits fit.positive within eOk eHeld eBound
    · exact computeProposerScore_exists (Nat.lt_of_not_le pq) fits fit.positive within bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  rw [justifiedTally_of_state stateOk]
  simp only [getWeight, gloas, ↓reduceIte, ↓reduceDIte, decided, scoreOk, applyOk, bind,
    Except.bind]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  -- The boost applies only to a boosted block, which the store holds.
  rcases forward.reachable.boostHeld with zero | ⟨boostBlock, -, boostFound, -⟩
  · rw [shouldApplyProposerBoost_of_zero gloas zero, Except.ok.injEq] at applyOk
    subst applyOk
    simp_all
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le
    (forward.reachable.parentsBelow anchorSlot unknown) found
    (fun _ _ f orphan => forward.reachable.orphans_le anchorSlot f orphan found)
    (start := ⟨_, .pending⟩) boostFound
  cases d
  · exact ⟨votes + 0, by simp [dOk, pure, Except.pure, Except.mapError,
      addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]⟩
  · exact ⟨votes + proposer, by simp [dOk, getOk, Except.mapError, addChecked_of_lt sumLt]⟩

/-- From Gloas, the head of a store that the handlers build can be computed. -/
theorem getHead_exists_of_gloas (gloas : .glamsterdam ≤ fork)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    --
    -- Each held state must have its registry within the limit too.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store)
    -- The anchor state's attesting sets are well formed, which each held state inherits.
    (ring : AttestingSetsWellFormed anchorState)
    -- From PQ the seed lookahead keeps them well formed; `Preset.seedLookahead_mainnet` gives it.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ the preset keeps three attesting sets around the current epoch.
    (window : .pq ≤ fork → RingWindow preset)
    -- The anchor state holds that window, and the attesting set of its block's epoch.
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorHeld : AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot))
    -- The voters of fork choice of the justified state are read.
    --
    -- From PQ the supporters of each held node are active in its epoch.
    (balancesOk : ∃ balances, store.forkChoiceBalances config state = .ok balances)
    (supporters : store.SupportersActive config state)
    -- From PQ the unslashed members of the next attesting set weigh at most `2 * 10^17` Gwei.
    (nextStake : .pq ≤ fork → ∀ e, addChecked (getCurrentEpoch state) 1 = .ok e →
      stake (fun v => balanceAt state v.toNat)
        ((unslashedBalancesOf state (some (getActiveValidatorIndices state e))).map
          (·.1)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- Take an equivocator active in a held block's state, at its epoch.
    --
    -- It needs a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) :
    ∃ head, store.getHead config = .ok head := by
  cases nodes with
  | nil => exact ⟨_, getHead_of_empty gloas tree⟩
  | cons first rest =>
  -- A tree that is not empty is walked from the justified node, with every weight and tiebreaker.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := first :: rest)
    (forward.reachable.parentsBelow anchorSlot unknown)
    (fun _ _ f => getWeight_exists_of_gloas gloas forward anchorSlot unknown fit fits weights
      stateOk within held ring lookahead window anchor anchorHeld balancesOk supporters nextStake
        heads registered f)
    (fun _ _ f => tiebreaker_exists_of_gloas gloas forward anchorSlot weights.slots f) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, headOk, bind, Except.bind]⟩

end Store

end EthLib.Consensus
