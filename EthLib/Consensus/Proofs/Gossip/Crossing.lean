module

public import EthLib.Consensus.Gossip.Crossing
public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Gossip.Bid
public import EthLib.Consensus.Proofs.Gossip.Block
public import EthLib.Consensus.Proofs.Gossip.IzarSwitch
public import EthLib.Consensus.Proofs.Gossip.Message
public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Gossip.ProposerPreferences
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: Izar gossip while a node still reads Heze blocks and states

- On a view with no Heze block, each check gives what the check on an Izar store gives.
- A Heze state read at an Izar slot went through the upgrade.
- Which state gives the committee, the key and the proposer that each check reads.
- The upgraded state has no committee member for the last Heze epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## States across the switch -/

/-- An Izar state advances as on a store of Izar alone, since no fork follows Izar. -/
theorem ForkedBeaconState.izarStateAt_of_izar {state : BeaconState preset .pq} {slot : Slot} :
    (⟨.pq, state⟩ : ForkedBeaconState preset).izarStateAt config checks slot =
      (processSlots config checks state slot).mapError .transition := by
  unfold ForkedBeaconState.izarStateAt
  rw [processSlotsAcross_of_before (by simp [Config.nextConsensusFork])]
  cases processSlots config checks state slot <;> rfl

/-- Izar states advance alone, whatever the count of slots. -/
private theorem advanceSlotsAcross_of_izar : ∀ (count : Nat) (state : BeaconState preset .pq),
    advanceSlotsAcross config checks count ⟨.pq, state⟩ =
      (advanceSlots config checks count state).map (ForkedBeaconState.mk .pq)
  | 0, _ => rfl
  | count + 1, state => by
    simp only [advanceSlotsAcross, advanceSlots]
    rw [advanceSlotAcross_of_before (by simp [Config.nextConsensusFork])]
    cases advanceSlot config checks state with
    | error => rfl
    | ok after => exact advanceSlotsAcross_of_izar count after

/-- Upgrades that take a Heze state to Izar are the one upgrade, at the first slot of `F`. -/
private theorem processUpgrades_heze {state : BeaconState preset .hegota}
    {after : ForkedBeaconState preset}
    (computed : processUpgrades config checks ⟨.hegota, state⟩ = .ok after) :
    after = ⟨.hegota, state⟩ ∨ ∃ post, after = ⟨.pq, post⟩ ∧
      upgradeToIzar1880 config state = .ok post ∧
      computeEpochAtSlot preset state.slot = config.IZAR_FORK_EPOCH ∧
      state.slot % preset.SLOTS_PER_EPOCH = 0 := by
  rw [processUpgrades] at computed
  split at computed
  · rename_i due
    obtain ⟨next, nextOf, rest⟩ := bind_ok_iff.mp computed
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOf
    obtain ⟨post, upgraded, rfl⟩ := nextOf
    have done : upgradeDue config (⟨.pq, post⟩ : ForkedBeaconState preset) = false := by
      simp [upgradeDue, Config.nextConsensusFork]
    rw [processUpgrades_of_not_due done] at rest
    cases rest
    simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
      beq_iff_eq] at due
    exact .inr ⟨post, rfl, upgraded, due.2, due.1⟩
  · cases computed
    exact .inl rfl

/-- **A Heze state read at an Izar slot went through the upgrade at the first slot of `F`.**

The upgraded state then advances as an Izar state for the slots that are left. -/
theorem ForkedBeaconState.izarStateAt_crosses {state : BeaconState preset .hegota} {slot : Slot}
    {reached : BeaconState preset .pq}
    -- The Heze state, read at the slot, gives the Izar state `reached`.
    (computed : (⟨.hegota, state⟩ : ForkedBeaconState preset).izarStateAt config checks slot =
      .ok reached) :
    -- Some Heze state `pre` upgrades to the Izar state `post`.
    ∃ pre post count, upgradeToIzar1880 config pre = .ok post ∧
      -- The state `pre` is in the epoch `F`.
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      -- It is at the first slot of its epoch.
      pre.slot % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The state `post` advances by some count of slots to `reached`.
      advanceSlots config checks count post = .ok reached := by
  have loop : ∀ (count : Nat) (state : BeaconState preset .hegota),
      advanceSlotsAcross config checks count ⟨.hegota, state⟩ = .ok ⟨.pq, reached⟩ →
      ∃ pre post left, upgradeToIzar1880 config pre = .ok post ∧
        computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
        pre.slot % preset.SLOTS_PER_EPOCH = 0 ∧
        advanceSlots config checks left post = .ok reached := by
    intro count
    induction count with
    | zero => intro state ok; cases ok
    | succ count more =>
      intro state ok
      obtain ⟨middle, middleOf, rest⟩ := bind_ok_iff.mp ok
      obtain ⟨next, -, upgrades⟩ := bind_ok_iff.mp middleOf
      rcases processUpgrades_heze upgrades with rfl | ⟨post, rfl, upgraded, epoch, first⟩
      · exact more next rest
      · refine ⟨next, post, count, upgraded, epoch, first, ?_⟩
        rw [advanceSlotsAcross_of_izar] at rest
        cases left : advanceSlots config checks count post with
        | error => rw [left] at rest; cases rest
        | ok last => rw [left] at rest; cases rest; rfl
  unfold ForkedBeaconState.izarStateAt at computed
  obtain ⟨⟨fork, after⟩, advanced, typed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, slots⟩ := bind_ok_iff.mp (mapError_ok_iff.mp advanced)
  unfold ForkedBeaconState.toIzar at typed
  split at typed
  · rename_i izar
    dsimp only at izar
    subst izar
    cases typed
    exact loop _ state slots
  · cases typed

/-- **A Heze state from before `S` that reaches a slot from `S` on is an Izar state there.** -/
theorem ForkedBeaconState.izarStateAt_of_processSlotsAcross {state : BeaconState preset .hegota}
    {slot : Slot} {after : ForkedBeaconState preset}
    -- The Heze state is at a slot before `S`, the first slot of the epoch `F`.
    (before : state.slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slot reached is `S` or later.
    (izar : config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat)
    -- Processing the slots across the switch gives the state `after`.
    (computed : processSlotsAcross config checks ⟨.hegota, state⟩ slot = .ok after) :
    -- Reading the Heze state at the slot gives an Izar state `reached`.
    ∃ reached : BeaconState preset .pq,
      (⟨.hegota, state⟩ : ForkedBeaconState preset).izarStateAt config checks slot = .ok reached ∧
        -- The state `after` is that Izar state.
        after = ⟨.pq, reached⟩ := by
  have loop : ∀ (count : Nat) (state : BeaconState preset .hegota),
      state.slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat →
      config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ state.slot.toNat + count →
      advanceSlotsAcross config checks count ⟨.hegota, state⟩ = .ok after →
      ∃ reached, after = ⟨.pq, reached⟩ := by
    intro count
    induction count with
    | zero => intro state low high; omega
    | succ count more =>
      intro state low high ok
      obtain ⟨middle, middleOf, rest⟩ := bind_ok_iff.mp ok
      obtain ⟨next, nextOf, upgrades⟩ := bind_ok_iff.mp middleOf
      have step := advanceSlot_slot nextOf
      dsimp only at step
      rcases processUpgrades_heze upgrades with rfl | ⟨post, rfl, -⟩
      · by_cases reaches : next.slot.toNat =
            config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat
        · -- The upgrade is due at `S`, so the state cannot stay a Heze state.
          exfalso
          have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
            rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
            · rw [zero, Nat.mul_zero] at low; omega
            · exact positive
          have due : upgradeDue config (⟨.hegota, next⟩ : ForkedBeaconState preset) = true := by
            simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
              beq_iff_eq]
            refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
            · rw [UInt64.toNat_mod, reaches]; simp
            · unfold computeEpochAtSlot
              rw [UInt64.toNat_div, reaches, Nat.mul_div_cancel _ positive]
          rw [processUpgrades, ite_eq_left due] at upgrades
          obtain ⟨upgraded, upgradedOf, after⟩ := bind_ok_iff.mp upgrades
          simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgradedOf
          obtain ⟨post, -, rfl⟩ := upgradedOf
          rw [processUpgrades_of_not_due (by simp [upgradeDue, Config.nextConsensusFork])] at after
          cases after
        · exact more next (by omega) (by omega) rest
      · rw [advanceSlotsAcross_of_izar] at rest
        cases left : advanceSlots config checks count post with
        | error => rw [left] at rest; cases rest
        | ok last => rw [left] at rest; cases rest; exact ⟨last, rfl⟩
  have whole := computed
  unfold processSlotsAcross at computed
  obtain ⟨_, -, slots⟩ := bind_ok_iff.mp computed
  obtain ⟨reached, equal⟩ := loop _ state before (by dsimp only; omega) slots
  subst equal
  refine ⟨reached, ?_, rfl⟩
  simp [izarStateAt, whole, toIzar, bind, Except.bind, Except.mapError]

/-! ## Votes for the last Heze epoch, read in the upgraded state -/

/-- **R1: the upgrade leaves no attesting set for the epoch before `F`.**

The ring holds three epochs, as on mainnet and minimal, and `F` is not genesis. -/
theorem getAttestingSet_before_upgrade {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (three : preset.ATTESTING_SET_EPOCHS = 3)
    (upgraded : upgradeToIzar1880 config pre = .ok post)
    (late : GENESIS_EPOCH < getCurrentEpoch post) :
    getAttestingSet post (Nat.le_refl _) (getCurrentEpoch post - 1) =
      .ok (.empty (getCurrentEpoch post - 1)) := by
  obtain ⟨p, q, sets, -, same⟩ := upgradeToIzar1880_attestingSets upgraded
  have frame := upgradeAttestingSets_frame sets
  have slot : post.slot = p.slot := by rw [same, frame]
  have ring : post.attestingSets (Nat.le_refl _) = q.attestingSets (Nat.le_refl _) := by rw [same]
  have epoch : getCurrentEpoch post = getCurrentEpoch p := by simp only [getCurrentEpoch, slot]
  rw [epoch] at late ⊢
  unfold upgradeAttestingSets at sets
  obtain ⟨middle, middleOf, sets⟩ := bind_ok_iff.mp sets
  obtain ⟨core, -, sets⟩ := bind_ok_iff.mp sets
  obtain ⟨next, nextOf, sets⟩ := bind_ok_iff.mp sets
  obtain ⟨-, nextNat⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp nextOf)
  simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at sets
  obtain ⟨first, firstOf, second, secondOf, last⟩ := sets
  cases last
  unfold writeUpgradePreviousSet at middleOf
  simp only [late, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at middleOf
  obtain ⟨ring0, wrote0, rfl⟩ := middleOf
  unfold writeUpgradeAttestingSetWith at firstOf secondOf
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at firstOf secondOf
  obtain ⟨set1, -, ring1, wrote1, rfl⟩ := firstOf
  obtain ⟨set2, -, ring2, wrote2, rfl⟩ := secondOf
  -- The epoch before the upgrade, the upgrade epoch and the next have three places in the ring.
  have positive : 0 < (getCurrentEpoch p).toNat := UInt64.lt_iff_toNat_lt.mp late
  have before : (getCurrentEpoch p - 1).toNat = (getCurrentEpoch p).toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [UInt64.toNat_one]; exact positive))]
    rfl
  have three' : preset.ATTESTING_SET_EPOCHS.toNat = 3 := by rw [three]; rfl
  rw [UInt64.toNat_one] at nextNat
  have other1 : getCurrentEpoch p % preset.ATTESTING_SET_EPOCHS ≠
      (getCurrentEpoch p - 1) % preset.ATTESTING_SET_EPOCHS := fun equal => by
    have := congrArg UInt64.toNat equal
    rw [UInt64.toNat_mod, UInt64.toNat_mod, three', before] at this
    omega
  have other2 : next % preset.ATTESTING_SET_EPOCHS ≠
      (getCurrentEpoch p - 1) % preset.ATTESTING_SET_EPOCHS := fun equal => by
    have := congrArg UInt64.toNat equal
    rw [UInt64.toNat_mod, UInt64.toNat_mod, three', before, nextNat] at this
    omega
  unfold getAttestingSet
  rw [ring]
  dsimp only
  rw [readCircular_writeCircular_of_ne wrote2 other2,
    readCircular_writeCircular_of_ne wrote1 other1, readCircular_writeCircular wrote0]
  simp [AttestingSet.empty, bind, Except.bind, pure, Except.pure]

/-- **R1: read in the upgraded state, every committee of the epoch before `F` is empty.**

So a late vote for that epoch, checked against that state, is of no committee member.

The specification does not say which state the Heze topics read once the head is upgraded. -/
theorem getBeaconCommittee_before_upgrade {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (three : preset.ATTESTING_SET_EPOCHS = 3)
    (upgraded : upgradeToIzar1880 config pre = .ok post)
    (late : GENESIS_EPOCH < getCurrentEpoch post) {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (before : computeEpochAtSlot preset slot = getCurrentEpoch post - 1)
    (committeeOf : getBeaconCommittee post slot index = .ok committee) : committee = #[] := by
  have none : getActiveValidatorIndicesChecked post (computeEpochAtSlot preset slot) = .ok [] := by
    unfold getActiveValidatorIndicesChecked
    rw [dite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _), before,
      getAttestingSet_before_upgrade three upgraded late]
    simp [AttestingSet.members_eq_mergeSort, AttestingSet.empty, bind, Except.bind, pure,
      Except.pure]
  have active := getActiveValidatorIndicesChecked_ok none
  have size := size_of_getBeaconCommittee committeeOf
  rw [← active] at size
  exact Array.eq_empty_of_size_eq_zero (by simpa using size)

namespace CrossingView

variable {view : CrossingView preset}

/-- Whether a view holds no Heze block, as on a node that started from an Izar block. -/
structure OnlyIzar (view : CrossingView preset) : Prop where
  /-- It knows no Heze block. -/
  blocks : ∀ root : Root, view.heze.blocks[root]? = none
  /-- It holds no Heze state. -/
  states : ∀ root : Root, view.heze.blockStates[root]? = none
  /-- It holds no payload of a Heze block. -/
  payloads : ∀ root : Root, view.heze.isPayloadVerified (by decide) root = false

section Agreement

variable (only : view.OnlyIzar)
include only

theorem header?_of_onlyIzar (root : Root) :
    view.header? root =
      (view.izar.blocks[root]?).map fun block => (block.slot, block.parentRoot) := by
  unfold header?
  cases view.izar.blocks[root]? <;> simp [only.blocks]

theorem state?_of_onlyIzar (root : Root) :
    view.state? root = (view.izar.blockStates[root]?).map (ForkedBeaconState.mk .pq) := by
  unfold state?
  cases view.izar.blockStates[root]? <;> simp [only.states]

theorem blockState_of_onlyIzar (root : Root) :
    view.blockState root = (view.izar.blockState root).map (ForkedBeaconState.mk .pq) := by
  unfold blockState Store.blockState
  rw [state?_of_onlyIzar only]
  cases view.izar.blockStates[root]? <;> rfl

theorem isPayloadVerified_of_onlyIzar (root : Root) :
    view.isPayloadVerified root = view.izar.isPayloadVerified (by decide) root := by
  simp [isPayloadVerified, only.payloads]

theorem ancestor_of_onlyIzar (root : Root) (slot : Slot) (status : PayloadStatus) :
    view.ancestor root slot = (view.izar.getAncestor ⟨root, status⟩ slot).map (·.root) := by
  fun_induction view.ancestor root slot generalizing status with
  | case1 root missing =>
    rw [header?_of_onlyIzar only, Option.map_eq_none_iff] at missing
    rw [Store.getAncestor]
    split <;> simp_all [throw, throwThe, MonadExceptOf.throw, Except.map]
  | case2 root blockSlot parentRoot found low =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found
    obtain ⟨block, known, same⟩ := found
    cases same
    rw [Store.getAncestor]
    split <;> simp_all [pure, Except.pure, Except.map]
  | case3 root blockSlot parentRoot found high missing =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found
    obtain ⟨block, known, same⟩ := found
    cases same
    rw [header?_of_onlyIzar only, Option.map_eq_none_iff] at missing
    rw [Store.getAncestor]
    split
    · simp_all
    · rename_i other same
      rw [known, Option.some.injEq] at same
      subst same
      rw [ite_eq_right high]
      split
      · rfl
      · simp_all
  | case4 root blockSlot parentRoot found high parentSlot snd parentFound lower ih =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found parentFound
    obtain ⟨block, known, same⟩ := found
    cases same
    obtain ⟨parent, parentKnown, same⟩ := parentFound
    cases same
    rw [Store.getAncestor_step (node := ⟨root, status⟩) known high parentKnown lower]
    exact ih _
  | case5 root blockSlot parentRoot found high parentSlot snd parentFound notLower =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found parentFound
    obtain ⟨block, known, same⟩ := found
    cases same
    obtain ⟨parent, parentKnown, same⟩ := parentFound
    cases same
    rw [Store.getAncestor]
    split
    · simp_all
    · rename_i other same
      rw [known, Option.some.injEq] at same
      subst same
      rw [ite_eq_right high]
      split
      · simp_all
      · rename_i above same
        rw [parentKnown, Option.some.injEq] at same
        subst same
        rw [dite_eq_right notLower]
        rfl

theorem checkpointBlock_of_onlyIzar (root : Root) (epoch : Epoch) :
    view.checkpointBlock root epoch = view.izar.getCheckpointBlock root epoch := by
  unfold checkpointBlock Store.getCheckpointBlock
  cases computeStartSlotAtEpoch preset epoch with
  | error => rfl
  | ok start =>
    simp only [Except.mapError, bind, Except.bind, ancestor_of_onlyIzar only root start .pending]
    cases view.izar.getAncestor ⟨root, .pending⟩ start <;> rfl

theorem votedBlockOutcome_of_onlyIzar (root : Root) :
    view.votedBlockOutcome root = EthLib.Consensus.votedBlockOutcome view.izar root := by
  unfold votedBlockOutcome EthLib.Consensus.votedBlockOutcome
  rw [header?_of_onlyIzar only, state?_of_onlyIzar only, Option.isSome_map, Option.isSome_map]
  simp [Std.TreeMap.isSome_getElem?_eq_contains]

theorem voteOutcome_of_onlyIzar (statuses : PayloadStatuses) (data : AttestationData) :
    view.voteOutcome statuses data =
      EthLib.Consensus.voteOutcome view.izar statuses data := by
  unfold voteOutcome payloadOutcome EthLib.Consensus.voteOutcome voteAncestryOutcome
    attestationPayloadOutcome
    Store.block
  simp only [checkpointBlock_of_onlyIzar only, header?_of_onlyIzar only,
    isPayloadVerified_of_onlyIzar only]
  cases view.izar.getCheckpointBlock data.beaconBlockRoot data.target.epoch with
  | error => rfl
  | ok target =>
    cases view.izar.getCheckpointBlock data.beaconBlockRoot
        view.izar.finalizedCheckpoint.epoch with
    | error =>
      by_cases same : (target == data.target.root) = true <;>
        simp [same, bind, Except.bind, rejectUnless, andThenM, pure, Except.pure]
    | ok finalized =>
      by_cases same : (target == data.target.root) = true <;>
        by_cases final : (finalized == view.izar.finalizedCheckpoint.root) = true <;>
        cases view.izar.blocks[data.beaconBlockRoot]? <;>
        simp (config := { decide := true }) [same, final, bind, Except.bind, rejectUnless,
          ignoreUnless, andThenM, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **On an Izar store the crossing checks of a vote are the checks of the Izar topic.**

The head is the one of the fork choice. -/
theorem validateSingleAttestation_of_onlyIzar {seen : Seen} {statuses : PayloadStatuses}
    {attestation : SingleAttestationPq} {currentTimeMs subnetId : UInt64} {node : ForkChoiceNode}
    (headOf : view.izar.getHead config = .ok node) (same : node.root = view.head) :
    view.validateSingleAttestation config checks seen statuses attestation currentTimeMs subnetId =
      validateSingleAttestationPq config checks seen view.izar statuses (by decide) attestation
        currentTimeMs subnetId := by
  have state : ∀ (head : BeaconState preset .pq) (target : Epoch),
      headStateAtEpoch config checks ⟨.pq, head⟩ target =
        gossipStateAtEpoch config checks head target := by
    intro head target
    unfold headStateAtEpoch gossipStateAtEpoch
    simp only [ForkedBeaconState.izarStateAt_of_izar]
    rfl
  unfold validateSingleAttestation validateSingleAttestationPq gossipHeadState
  simp only [votedBlockOutcome_of_onlyIzar only, voteOutcome_of_onlyIzar only,
    blockState_of_onlyIzar only, headOf, same, bind, Except.bind]
  cases view.izar.blockState view.head with
  | error => rfl
  | ok head => simp only [Except.map, state]

/-- On an Izar store with a head from `F` on, the head state is the one that the store gives. -/
theorem headState_of_onlyIzar {node : ForkChoiceNode}
    (headOf : view.izar.getHead config = .ok node) (same : node.root = view.head)
    (late : ∀ state, view.izar.blockStates[view.head]? = some state →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch state) :
    view.headState config = view.izar.getHeadState config := by
  unfold headState Store.getHeadState
  simp only [blockState_of_onlyIzar only, headOf, same, bind, Except.bind]
  unfold Store.blockState
  cases held : view.izar.blockStates[view.head]? with
  | none => rfl
  | some state =>
    have notEarly : ¬ getCurrentEpoch state < config.IZAR_FORK_EPOCH :=
      UInt64.not_lt.mpr (late state held)
    simp only [Except.map, pure, Except.pure, notEarly, and_false, ↓reduceIte]
    rfl

/-- **On an Izar store the crossing checks of a payload vote are those of the Izar topic.** -/
theorem validatePayloadAttestationMessage_of_onlyIzar {seen : Seen}
    {message : PayloadAttestationMessage .pq} {currentTimeMs : UInt64} {node : ForkChoiceNode}
    -- The Izar store gives the head node `node`.
    (headOf : view.izar.getHead config = .ok node)
    -- Its root is the head of the view.
    (same : node.root = view.head)
    -- Each Izar state held for the head is in the epoch `F` or later.
    (late : ∀ state, view.izar.blockStates[view.head]? = some state →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch state) :
    -- The check on the view gives what the check on the Izar store gives.
    view.validatePayloadAttestationMessage config checks seen message currentTimeMs =
      EthLib.Consensus.validatePayloadAttestationMessage config checks seen view.izar (by decide)
        message currentTimeMs := by
  unfold validatePayloadAttestationMessage EthLib.Consensus.validatePayloadAttestationMessage
  simp only [headState_of_onlyIzar only headOf same late, header?_of_onlyIzar only,
    state?_of_onlyIzar only]
  cases view.izar.blocks[message.data.beaconBlockRoot]? <;>
    cases view.izar.blockStates[message.data.beaconBlockRoot]? <;> rfl

/-- **On an Izar store the crossing checks of a block are those of the Izar topic.** -/
theorem validateBeaconBlock_of_onlyIzar {seen : Seen} {signed : SignedBeaconBlock preset .pq}
    {currentTimeMs : UInt64} {node : ForkChoiceNode}
    (headOf : view.izar.getHead config = .ok node) (same : node.root = view.head)
    (late : ∀ state, view.izar.blockStates[view.head]? = some state →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch state) :
    view.validateBeaconBlock config checks seen signed currentTimeMs =
      validateGloasBeaconBlock config checks seen view.izar (by decide) signed currentTimeMs := by
  have hash : view.bidBlockHash? signed.message.parentRoot =
      (view.izar.blocks[signed.message.parentRoot]?).map fun block =>
        (block.body.signedExecutionPayloadBid (by decide)).message.blockHash := by
    unfold bidBlockHash?
    cases view.izar.blocks[signed.message.parentRoot]? <;> simp [only.blocks]
  have counts : decide (Fork.pq < Fork.pq ∨ hasValidSignatureCounts signed.message.body = true) =
      hasValidSignatureCounts signed.message.body := by
    cases hasValidSignatureCounts signed.message.body <;> decide
  unfold validateBeaconBlock validateGloasBeaconBlock
  simp only [headState_of_onlyIzar only headOf same late, header?_of_onlyIzar only,
    state?_of_onlyIzar only, hash, isPayloadVerified_of_onlyIzar only,
    checkpointBlock_of_onlyIzar only, counts]
  cases known : view.izar.blocks[signed.message.parentRoot]? with
  | none => rfl
  | some parent =>
    cases view.izar.blockStates[signed.message.parentRoot]? with
    | none => rfl
    | some parentState =>
      have full : (Store.parentPayloadStatus signed.message parent == .full) =
          ((signed.message.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash ==
            (parent.body.signedExecutionPayloadBid (by decide)).message.blockHash) := by
        unfold Store.parentPayloadStatus
        by_cases equal : (signed.message.body.signedExecutionPayloadBid
            (by decide)).message.parentBlockHash =
              (parent.body.signedExecutionPayloadBid (by decide)).message.blockHash <;>
          simp (config := { decide := true }) [equal]
      have steps : processSlotsAcross config checks ⟨.pq, parentState⟩ signed.message.slot =
          (processSlots config checks parentState signed.message.slot).map
            (ForkedBeaconState.mk .pq) :=
        processSlotsAcross_of_before (by simp [Config.nextConsensusFork])
      simp only [Option.map_some, steps, full]
      cases processSlots config checks parentState signed.message.slot <;> rfl

theorem shufflingDependentRoot_of_onlyIzar (root : Root) (epoch : Epoch) :
    view.shufflingDependentRoot root epoch = view.izar.getShufflingDependentRoot root epoch := by
  unfold shufflingDependentRoot Store.getShufflingDependentRoot
  cases computeShufflingDependentSlot preset epoch with
  | error => rfl
  | ok start =>
    simp only [Except.mapError, bind, Except.bind, ancestor_of_onlyIzar only root start .pending]
    cases view.izar.getAncestor ⟨root, .pending⟩ start <;> rfl

theorem isBidCompatibleWithHead_of_onlyIzar {status : PayloadStatus}
    (headOf : view.izar.getHead config = .ok { root := view.head, payloadStatus := status })
    (bid : ExecutionPayloadBid preset .pq) :
    view.isBidCompatibleWithHead status bid =
      view.izar.isBidCompatibleWithHead config (by decide) bid := by
  unfold isBidCompatibleWithHead Store.isBidCompatibleWithHead
  simp only [headOf, bind, Except.bind]
  split
  · rfl
  · rename_i unknown
    have missing : view.izar.blocks[view.head]? = none := by simpa using unknown
    simp [isBidCompatibleAt, Store.block, only.blocks, missing, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw]

theorem builderMayExit_of_onlyIzar (state : BeaconState preset .pq)
    (bid : ExecutionPayloadBid preset .pq) (builder : Builder) :
    view.builderMayExit state bid builder =
      EthLib.Consensus.builderMayExit view.izar (by decide) state bid builder := by
  have missing : (view.heze.payloads (by decide))[bid.parentBlockRoot]? = none := by
    have absent : ∀ map : Std.TreeMap Root (ExecutionPayloadEnvelope preset .hegota),
        map.contains bid.parentBlockRoot = false → map[bid.parentBlockRoot]? = none := by
      intro map absent
      cases found : map[bid.parentBlockRoot]? with
      | none => rfl
      | some =>
        have := Std.TreeMap.isSome_getElem?_eq_contains (t := map) (a := bid.parentBlockRoot)
        simp [found, absent] at this
    exact absent _ (only.payloads bid.parentBlockRoot)
  unfold builderMayExit EthLib.Consensus.builderMayExit
  cases (view.izar.payloads (by decide))[bid.parentBlockRoot]? <;>
    simp [missing, pure, Except.pure]

/-- **On an Izar store the crossing checks of a bid are those of the Izar topic.** -/
theorem validateExecutionPayloadBid_of_onlyIzar {seen : Seen} {status : PayloadStatus}
    {signed : SignedExecutionPayloadBid preset .pq} {currentTimeMs : UInt64}
    (headOf : view.izar.getHead config = .ok { root := view.head, payloadStatus := status }) :
    view.validateExecutionPayloadBid config checks seen status signed currentTimeMs =
      EthLib.Consensus.validateExecutionPayloadBid config checks seen view.izar (by decide) signed
        currentTimeMs := by
  unfold validateExecutionPayloadBid EthLib.Consensus.validateExecutionPayloadBid
  simp only [header?_of_onlyIzar only, state?_of_onlyIzar only,
    shufflingDependentRoot_of_onlyIzar only, isBidCompatibleWithHead_of_onlyIzar only headOf,
    builderMayExit_of_onlyIzar only]
  cases view.izar.blocks[signed.message.parentBlockRoot]? <;>
    cases view.izar.blockStates[signed.message.parentBlockRoot]? <;>
    simp only [Option.map_some, Option.map_none, ForkedBeaconState.izarStateAt_of_izar]
  rfl

/-- **On an Izar store the crossing checks of preferences are those of the Izar topic.** -/
theorem validateProposerPreferences_of_onlyIzar {seen : Seen}
    {signed : SignedProposerPreferences .pq} {currentTimeMs : UInt64} {node : ForkChoiceNode}
    (headOf : view.izar.getHead config = .ok node) (same : node.root = view.head)
    (empty : view.heze.blocks.toList = []) :
    view.validateProposerPreferences config checks seen signed currentTimeMs =
      EthLib.Consensus.validateProposerPreferences config checks seen view.izar (by decide) signed
        currentTimeMs := by
  have possible : ∀ root slot, view.izar.isValidDependentRoot config root slot =
      .ok (view.isValidDependentRoot root slot) := by
    intro root slot
    unfold Store.isValidDependentRoot isValidDependentRoot
    simp only [headOf, same, empty, bind, Except.bind, pure, Except.pure, List.any_nil,
      Bool.or_false]
    by_cases equal : root = view.head <;> simp [equal]
  have lookahead : ∀ (state : BeaconState preset .pq) (start : Slot),
      (⟨.pq, state⟩ : ForkedBeaconState preset).izarLookaheadState config checks start =
        lookaheadState config checks state start := by
    intro state start
    unfold ForkedBeaconState.izarLookaheadState lookaheadState
    rw [ForkedBeaconState.izarStateAt_of_izar]
    rfl
  unfold validateProposerPreferences EthLib.Consensus.validateProposerPreferences
  simp only [header?_of_onlyIzar only, state?_of_onlyIzar only, possible]
  cases view.izar.blocks[signed.message.dependentRoot]? <;>
    cases view.izar.blockStates[signed.message.dependentRoot]? <;>
    simp only [Option.map_some, Option.map_none, lookahead]
  rfl

/-- **On an Izar store the crossing checks of a proposer slashing are those of the topic.** -/
theorem validateProposerSlashing_of_onlyIzar {seen : Seen} {slashing : ProposerSlashing .pq}
    {node : ForkChoiceNode} (headOf : view.izar.getHead config = .ok node)
    (same : node.root = view.head)
    (late : ∀ state, view.izar.blockStates[view.head]? = some state →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch state) :
    view.validateProposerSlashing config checks seen slashing =
      EthLib.Consensus.validateProposerSlashing config checks seen view.izar slashing := by
  unfold validateProposerSlashing EthLib.Consensus.validateProposerSlashing
  rw [headState_of_onlyIzar only headOf same late]
  rfl

/-- **On an Izar store the crossing checks of an attester slashing are those of the topic.** -/
theorem validateAttesterSlashing_of_onlyIzar {seen : Seen}
    {slashing : AttesterSlashing preset .pq} {currentTimeMs : UInt64} {node : ForkChoiceNode}
    -- The Izar store gives the head node `node`.
    (headOf : view.izar.getHead config = .ok node)
    -- Its root is the head of the view.
    (same : node.root = view.head)
    -- Each Izar state held for the head is in the epoch `F` or later.
    (late : ∀ state, view.izar.blockStates[view.head]? = some state →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch state) :
    -- The check on the view gives what the check on the Izar store gives.
    view.validateAttesterSlashing config checks seen slashing currentTimeMs =
      EthLib.Consensus.validateAttesterSlashing config checks seen view.izar slashing
        currentTimeMs := by
  unfold validateAttesterSlashing EthLib.Consensus.validateAttesterSlashing
  rw [headState_of_onlyIzar only headOf same late]
  rfl

end Agreement

/-! ## What each check reads of the head, the parent and the dependent block -/

section Reads

variable {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs subnetId : UInt64}

/-- **R2: the committee and the key of an accepted vote come from the head, not the voted block.**

The state is that of the head, processed to the target epoch.

So two nodes with different heads can give one vote different verdicts. -/
theorem vote_accept_reads_head {vote : SingleAttestationPq}
    -- The view accepts the vote.
    (accepted : view.validateSingleAttestation config checks seen statuses vote currentTimeMs
      subnetId = .ok accept) :
    -- The view holds the state `head` of its head.
    ∃ head state committee attester signingRoot,
      view.blockState view.head = .ok head ∧
      -- That state, processed to the target epoch when it is earlier, is `state`.
      headStateAtEpoch config checks head vote.data.target.epoch = .ok state ∧
      -- In `state`, the committee of the vote is `committee`.
      getBeaconCommittee state vote.data.slot vote.committeeIndex = .ok committee ∧
      -- The attester is in that committee.
      vote.attesterIndex ∈ committee ∧
      -- In `state`, the attester is the validator `attester`.
      getValidator state vote.attesterIndex = .ok attester ∧
      -- In `state`, the vote data has the signing root `signingRoot`.
      signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER vote.data.target.epoch vote.data =
        .ok signingRoot ∧
      -- The XMSS check passes for the key of the attester, the message of that root and the vote.
      checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot) vote.signature =
        true := by
  unfold validateSingleAttestation at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨time, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨timeAccept, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨head, headOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨next, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨count, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨committee, committeeOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨member, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨attester, attesterOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signingRoot, rootOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signed, -⟩ := andThenM_eq_ok_accept.mp accepted
  exact ⟨head, state, committee, attester, signingRoot, headOf, stateOf,
    mapError_ok_iff.mp committeeOf, by simpa using member, mapError_ok_iff.mp attesterOf, rootOf,
    by simpa using signed⟩

/-- **R2: a vote whose attester is not in the head's committee is rejected.**

That holds also when the committee in the state of the voted block has the attester.

The vote passes the checks before the committee, and its slot is in its target epoch. -/
theorem vote_rejected_of_not_in_head_committee {vote : SingleAttestationPq}
    {head : ForkedBeaconState preset} {state : BeaconState preset .pq} {next : Epoch}
    {committees : UInt64} {committee : Array ValidatorIndex}
    -- No vote of the attester for the target epoch was seen.
    (fresh : (vote.data.target.epoch, vote.attesterIndex) ∉ seen.attestationValidatorEpochs)
    -- The index in the vote data is valid for Izar.
    (index : isValidDataIndex .pq vote.data.index = true)
    -- The view knows the voted block.
    (known : (view.header? vote.data.beaconBlockRoot).isSome = true)
    -- The view holds a state for the voted block.
    (valid : (view.state? vote.data.beaconBlockRoot).isSome = true)
    -- The checks of the clock on the slot of the vote accept it.
    (clock : voteTimeOutcome config view.izar vote.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot of the vote.
    (sameEpoch : vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot)
    -- The target epoch is `F` or later.
    (izar : config.IZAR_FORK_EPOCH ≤ vote.data.target.epoch)
    -- The view holds the state `head` of its head.
    (headOf : view.blockState view.head = .ok head)
    -- The target epoch plus one is `next`, with no overflow.
    (nextOf : addChecked vote.data.target.epoch 1 = .ok next)
    -- The epoch of the head state is at most `next`.
    (recent : getCurrentEpoch head.state ≤ next)
    -- The head state, processed to the target epoch when it is earlier, is `state`.
    (stateOf : headStateAtEpoch config checks head vote.data.target.epoch = .ok state)
    -- In `state`, the target epoch has `committees` committees per slot.
    (countOf : getCommitteeCountPerSlotChecked state vote.data.target.epoch = .ok committees)
    -- The committee index of the vote is below that count.
    (inRange : vote.committeeIndex < committees)
    -- In `state`, the committee of the vote is `committee`.
    (committeeOf : getBeaconCommittee state vote.data.slot vote.committeeIndex = .ok committee)
    -- The attester is not in that committee.
    (absent : vote.attesterIndex ∉ committee) :
    -- The view rejects the vote on subnet 0, as its attester is not in the committee.
    view.validateSingleAttestation config checks seen statuses vote currentTimeMs 0 =
      .ok (.reject "attester is not a member of the committee") := by
  have notOld : ¬ next < getCurrentEpoch head.state := UInt64.not_lt.mpr recent
  have same : (vote.data.target.epoch == computeEpochAtSlot preset vote.data.slot) = true := by
    simp [sameEpoch]
  unfold validateSingleAttestation votedBlockOutcome
  simp [dataIndexOutcome, fresh, index, known, valid, clock, same, izar, headOf, nextOf, notOld,
    stateOf, countOf, inRange, committeeOf, absent, bind, Except.bind, pure, Except.pure,
    Except.mapError, ignoreUnless, rejectUnless, andThenM, andThen]

/-- **ATT-7: a node that accepted a Heze vote for an epoch before `F` ignores its Izar form.**

The Heze part of the view accepted the vote, at an earlier or a later time.

The Izar vote has the same data, with any attester, committee, signature and subnet.

The messages seen can hold the Heze vote or not. -/
theorem vote_ignored_of_accepted_hezeVote {hezeSeen : Seen} {hezeTimeMs hezeSubnet : UInt64}
    {old : SingleAttestation} {new : SingleAttestationPq} {time : ValidationResult}
    -- The Heze part of the view accepted the Heze vote `old`.
    (accepted : EthLib.Consensus.validateSingleAttestation config checks hezeSeen view.heze statuses
      (by decide) old hezeTimeMs hezeSubnet = .ok accept)
    -- Its target epoch is before `F`.
    (before : old.data.target.epoch < config.IZAR_FORK_EPOCH)
    -- The Izar vote `new` has the same data.
    (sameData : new.data = old.data)
    -- The checks of the clock on the slot of the vote, on the Izar part, give some result.
    (clock : voteTimeOutcome config view.izar old.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time) :
    -- The view ignores the Izar vote, for some reason.
    ∃ reason, view.validateSingleAttestation config checks seen statuses new currentTimeMs
      subnetId = .ok (.ignore reason) := by
  obtain ⟨-, index, known, valid, -, same⟩ :=
    Proofs.Gossip.IzarSwitch.hezeVote_accept accepted
  have seenBlock : (view.header? old.data.beaconBlockRoot).isSome = true := by
    unfold header?
    split
    · rfl
    · simpa using known
  have seenState : (view.state? old.data.beaconBlockRoot).isSome = true := by
    unfold state?
    split
    · rfl
    · simpa using valid
  have index' : isValidDataIndex .pq old.data.index = true := index
  have sameEpoch : (old.data.target.epoch == computeEpochAtSlot preset old.data.slot) = true := by
    simp [same]
  have early : ¬ config.IZAR_FORK_EPOCH ≤ old.data.target.epoch := UInt64.not_le.mpr before
  unfold validateSingleAttestation votedBlockOutcome
  simp only [sameData]
  by_cases fresh : (old.data.target.epoch, new.attesterIndex) ∈ seen.attestationValidatorEpochs
  · exact ⟨"already seen attestation for this epoch and validator", by
      simp [fresh, pure, Except.pure]⟩
  · cases time with
    | reject reason => exact absurd clock voteTimeOutcome_ne_reject
    | ignore reason =>
      exact ⟨reason, by
        simp [dataIndexOutcome, fresh, index', seenBlock, seenState, clock, bind, Except.bind,
          pure, Except.pure, ignoreUnless, rejectUnless, andThenM, andThen]⟩
    | accept =>
      exact ⟨"attestation epoch is before the izar upgrade", by
        simp [dataIndexOutcome, fresh, index', seenBlock, seenState, clock, sameEpoch, early, bind,
          Except.bind, pure, Except.pure, ignoreUnless, rejectUnless, andThenM, andThen]⟩

/-- **ATT-7 at one moment: the two topics of a node that could exist give accept, then ignore.**

It is `vote_ignored_of_accepted_hezeVote` where both votes meet the same clock.

A consistent view has one genesis time, so the clock passes for the Izar vote as well. -/
theorem vote_ignored_of_accepted_hezeVote_together {hezeSeen : Seen} {hezeSubnet : UInt64}
    {old : SingleAttestation} {new : SingleAttestationPq}
    -- The view is consistent.
    (consistent : view.isConsistent config = true)
    -- The Heze part of the view accepts the Heze vote `old` at the same time.
    (accepted : EthLib.Consensus.validateSingleAttestation config checks hezeSeen view.heze statuses
      (by decide) old currentTimeMs hezeSubnet = .ok accept)
    -- Its target epoch is before `F`.
    (before : old.data.target.epoch < config.IZAR_FORK_EPOCH)
    -- The Izar vote `new` has the same data.
    (sameData : new.data = old.data) :
    -- The view ignores the Izar vote, for some reason.
    ∃ reason, view.validateSingleAttestation config checks seen statuses new currentTimeMs
      subnetId = .ok (.ignore reason) := by
  have genesis : view.heze.genesisTimeMs = view.izar.genesisTimeMs := by
    simp only [isConsistent, Bool.and_eq_true, beq_iff_eq] at consistent
    exact consistent.1.1.1.1.1.1
  obtain ⟨-, -, -, -, time, -⟩ := Proofs.Gossip.IzarSwitch.hezeVote_accept accepted
  refine vote_ignored_of_accepted_hezeVote (time := accept) accepted before sameData ?_
  rw [← time]
  unfold voteTimeOutcome Store.isCurrentOrPreviousEpoch Store.isWithinEpoch
    Store.isWithinSlotRange Store.isFutureSlot
  simp only [genesis]
  rfl

/-- **WIN-3 on a view: an accepted Heze vote silences the Izar vote of its validator.**

Only the validator can cause that, since the Heze vote carries its own BLS signature.

It does so with a client that did not upgrade, or with two clients.

The Izar vote is for the same target epoch, with any data, committee and signature.

It holds for every view, so also for each view that a node could hold.

For a target epoch from `F` on, `lake exe known-answers` runs such a view.

There the Heze vote is accepted, and the Izar vote is accepted only without it. -/
theorem vote_silenced_by_hezeVote {setup : Cryptography.Kzg.TrustedSetup}
    {blockHashOf : BlockHashOf preset .hegota} {hezeSeen after : Seen}
    {hezeSubnet hezeTimeMs : UInt64} {old : SingleAttestation} {new : SingleAttestationPq}
    -- The Heze part accepts the Heze vote `old`, and the messages seen become `after`.
    (accepted : validateGossipMessage config checks setup blockHashOf hezeSeen view.heze statuses
      hezeTimeMs (.singleAttestation (by decide) old hezeSubnet) = .ok (accept, after))
    -- The Izar vote `new` has the same target epoch.
    (sameTarget : new.data.target.epoch = old.data.target.epoch)
    -- It has the same attester.
    (sameAttester : new.attesterIndex = old.attesterIndex) :
    -- With the messages seen `after`, the view ignores the Izar vote as already seen.
    view.validateSingleAttestation config checks after statuses new currentTimeMs subnetId =
      .ok (.ignore "already seen attestation for this epoch and validator") := by
  have validated := validateGossipMessage_outcome accepted
  have recorded := validateGossipMessage_of_accept validated
    (after := hezeSeen.recordAttestation old.data.target.epoch old.attesterIndex) rfl
  rw [accepted, Except.ok.injEq, Prod.mk.injEq] at recorded
  unfold validateSingleAttestation
  simp [recorded.2, Seen.recordAttestation, sameTarget, sameAttester, pure, Except.pure]

/-- **R2: with a Heze head, a vote from `F` on reads the upgraded head state.** -/
theorem headStateAtEpoch_crosses {head : BeaconState preset .hegota} {target : Epoch}
    {state : BeaconState preset .pq}
    (stateOf : headStateAtEpoch config checks ⟨.hegota, head⟩ target = .ok state) :
    ∃ pre post count, upgradeToIzar1880 config pre = .ok post ∧
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      pre.slot % preset.SLOTS_PER_EPOCH = 0 ∧
      advanceSlots config checks count post = .ok state := by
  unfold headStateAtEpoch at stateOf
  split at stateOf
  · obtain ⟨_, -, stateOf⟩ := bind_ok_iff.mp stateOf
    exact ForkedBeaconState.izarStateAt_crosses stateOf
  · cases stateOf

/-- **R3: the committee and the key of an accepted payload vote come from the head.**

The state is that of the head, and of the first slot of `F` when the head is a Heze block. -/
theorem payloadVote_accept_reads_head {message : PayloadAttestationMessage .pq}
    -- The view accepts the payload vote.
    (accepted : view.validatePayloadAttestationMessage config checks seen message currentTimeMs =
      .ok accept) :
    -- The head state of the view is `state`.
    ∃ state validator committee, view.headState config = .ok state ∧
      -- In `state`, the voter is the validator `validator`.
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      -- In `state`, the payload committee of the slot is `committee`.
      getPtc config state (by decide) message.data.slot = .ok committee ∧
      -- The voter is in that committee.
      message.validatorIndex ∈ committee.toList ∧
      -- In `state`, the voter signed the vote data, under the key of `validator`.
      isValidForkSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER message.data.slot
        message.data validator.pubkey message.validatorIndex message.signature
        message.xmssSignature = .ok true := by
  unfold validatePayloadAttestationMessage at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨current, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
      obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
      split at accepted
      · cases accepted
      · rename_i validator found
        obtain ⟨committee, committeeOf, accepted⟩ := bind_ok_iff.mp accepted
        obtain ⟨member, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨valid, validOf, accepted⟩ := bind_ok_iff.mp accepted
        have isValid : valid = true := by simpa [pure, Except.pure] using accepted
        exact ⟨state, validator, committee, stateOf, found, mapError_ok_iff.mp committeeOf,
          by simpa using member, isValid ▸ validOf⟩

/-- **R3: a payload vote too far after the head state gets no verdict.**

With a Heze head the state is of epoch `F`, and the lookahead is one epoch.

So a payload vote for `F + 2` or later is an error, where the specification fails an assertion. -/
theorem payloadVote_far_from_head_error {message : PayloadAttestationMessage .pq}
    {state : BeaconState preset .pq} {validator : Validator} {parent : Root} {last : Epoch}
    -- The slot of the vote is in the epoch `F` or later.
    (floor : config.IZAR_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot)
    -- No payload vote of the voter for the slot was seen.
    (fresh : (message.data.slot, message.validatorIndex) ∉ seen.payloadAttestationValidators)
    -- The slot of the vote is the current slot of the clock.
    (clock : view.izar.isCurrentSlot config message.data.slot currentTimeMs = .ok true)
    -- The view knows the voted block, at the slot of the vote, with the parent `parent`.
    (known : view.header? message.data.beaconBlockRoot = some (message.data.slot, parent))
    -- The view holds a state for the voted block.
    (valid : (view.state? message.data.beaconBlockRoot).isSome = true)
    -- The head state of the view is `state`.
    (stateOf : view.headState config = .ok state)
    -- In `state`, the voter is the validator `validator`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The slot of the vote is in the Gloas fork epoch or later.
    (ordered : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot)
    -- The epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `last`, with no overflow.
    (lastOf : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok last)
    -- The epoch of the slot of the vote is after `last`.
    (far : last < computeEpochAtSlot preset message.data.slot) :
    -- The check fails with an error: the slot is out of range of the payload committees.
    view.validatePayloadAttestationMessage config checks seen message currentTimeMs =
      .error (.accessor (.ptcSlotOutOfRange message.data.slot state.slot)) := by
  obtain ⟨blockState, held⟩ := Option.isSome_iff_exists.mp valid
  have after : ¬ computeEpochAtSlot preset message.data.slot < getCurrentEpoch state := by
    have := (addChecked_ok_iff.mp lastOf).2
    rw [UInt64.lt_iff_toNat_lt] at far ⊢
    omega
  have past : ¬ computeEpochAtSlot preset message.data.slot ≤ last := UInt64.not_le.mpr far
  have seat : getPtc config state (by decide) message.data.slot =
      .error (.ptcSlotOutOfRange message.data.slot state.slot) := by
    unfold getPtc ptcWindowPosition
    simp [ordered, after, lastOf, past, liftArith, Except.mapError, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw]
  unfold validatePayloadAttestationMessage
  simp (config := { decide := true }) [payloadAttestationEpochFloor, floor, fresh, clock, known,
    held, stateOf, found, seat, bind, Except.bind, Except.mapError, ignoreUnless, rejectUnless,
    andThenM]

/-- **R4 and R5: what an accepted block reads.**

Its signature is checked with the key of its proposer in the head state.

Its proposer is the one of the parent state at the slot of the block.

`processSlotsAcross` gives that state, and it runs the upgrade only at the first slot of `F`. -/
theorem block_accept_reads {signed : SignedBeaconBlock preset .pq}
    -- The view accepts the block.
    (accepted : view.validateBeaconBlock config checks seen signed currentTimeMs = .ok accept) :
    -- The head state of the view is `state`.
    ∃ state proposer parentState advanced, view.headState config = .ok state ∧
      -- In `state`, the proposer is the validator `proposer`.
      state.validators.data[signed.message.proposerIndex.toNat]? = some proposer ∧
      -- In `state`, the proposer signed the block, under the key of `proposer`.
      isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER signed.message.slot
        signed.message proposer.pubkey signed.message.proposerIndex signed.signature
        signed.xmssSignature = .ok true ∧
      -- The view holds the state `parentState` of the parent.
      view.state? signed.message.parentRoot = some parentState ∧
      -- That state, processed to the slot of the block, is `advanced`.
      processSlotsAcross config checks parentState signed.message.slot = .ok advanced ∧
      -- In `advanced`, the proposer of the slot is the proposer of the block.
      getBeaconProposerIndex advanced.state = .ok signed.message.proposerIndex := by
  unfold validateBeaconBlock at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨future, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨finalizedSlot, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i parentState held
      obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
      split at accepted
      · cases accepted
      · rename_i proposer found
        obtain ⟨valid, validOf, accepted⟩ := bind_ok_iff.mp accepted
        obtain ⟨signatureOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨finalizedBlock, -, accepted⟩ := bind_ok_iff.mp accepted
        obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
        obtain ⟨advanced, advancedOf, accepted⟩ := bind_ok_iff.mp accepted
        obtain ⟨expected, expectedOf, accepted⟩ := bind_ok_iff.mp accepted
        obtain ⟨same, -⟩ := andThenM_eq_ok_accept.mp accepted
        have isValid : valid = true := by simpa using signatureOk
        have isExpected : signed.message.proposerIndex = expected := by simpa using same
        exact ⟨state, proposer, parentState, advanced, stateOf, found, isValid ▸ validOf, held,
          mapError_ok_iff.mp advancedOf, isExpected ▸ mapError_ok_iff.mp expectedOf⟩

/-- **R5: from `S` on, a block on a Heze parent has the proposer that the upgrade drew.**

It is read in the upgraded state, not in the lookahead that a node cached before the upgrade.

The two can still name the same validator. -/
theorem block_accept_crosses {signed : SignedBeaconBlock preset .pq}
    {parent : BeaconState preset .hegota}
    -- The view accepts the block.
    (accepted : view.validateBeaconBlock config checks seen signed currentTimeMs = .ok accept)
    -- The state of its parent is the Heze state `parent`.
    (parentOf : view.state? signed.message.parentRoot = some ⟨.hegota, parent⟩)
    -- That state is at a slot before `S`.
    (before : parent.slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The block is at `S` or later.
    (izar : config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      signed.message.slot.toNat) :
    -- Some Heze state `pre` upgrades to the Izar state `post`.
    ∃ (pre : BeaconState preset .hegota) (post advanced : BeaconState preset .pq) (count : Nat),
      upgradeToIzar1880 config pre = .ok post ∧
      -- The state `pre` is in the epoch `F`.
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      -- The state `post` advances by some count of slots to `advanced`.
      advanceSlots config checks count post = .ok advanced ∧
      -- In `advanced`, the proposer of the slot is the proposer of the block.
      getBeaconProposerIndex advanced = .ok signed.message.proposerIndex := by
  obtain ⟨-, -, other, advanced, -, -, -, same, advancedOf, proposer⟩ :=
    block_accept_reads accepted
  rw [parentOf, Option.some.injEq] at same
  subst same
  obtain ⟨state, stateOf, equal⟩ :=
    ForkedBeaconState.izarStateAt_of_processSlotsAcross before izar advancedOf
  subst equal
  obtain ⟨pre, post, count, upgraded, epoch, -, rest⟩ :=
    ForkedBeaconState.izarStateAt_crosses stateOf
  exact ⟨pre, post, state, count, upgraded, epoch, rest, proposer⟩

/-- **BID: what an accepted bid reads, with a parent of either fork.**

The builder and its key come from the state of the parent at the slot of the bid.

A Heze parent is read across the upgrade there (`ForkedBeaconState.izarStateAt_crosses`).

The RANDAO mix comes from the state of the parent as it is.

The preferences are those seen for the slot, on either topic. -/
theorem bid_accept_reads {signed : SignedExecutionPayloadBid preset .pq} {status : PayloadStatus}
    -- The view accepts the bid.
    (accepted : view.validateExecutionPayloadBid config checks seen status signed currentTimeMs =
      .ok accept) :
    -- The view holds the state `parentState` of the parent block.
    ∃ parentState state builder root preferences,
      view.state? signed.message.parentBlockRoot = some parentState ∧
      -- The RANDAO mix of that state, at its own epoch, is the one in the bid.
      getRandaoMix parentState.state (getCurrentEpoch parentState.state) =
        .ok signed.message.prevRandao ∧
      -- The dependent root of the parent, for the epoch of the slot of the bid, is `root`.
      view.shufflingDependentRoot signed.message.parentBlockRoot
        (computeEpochAtSlot preset signed.message.slot) = .ok root ∧
      -- The preferences seen for the slot and that root are `preferences`.
      seen.proposerPreferencesFor (signed.message.slot, root) = some preferences ∧
      -- The parent state, read as an Izar state at the slot of the bid, is `state`.
      parentState.izarStateAt config checks signed.message.slot = .ok state ∧
      -- In `state`, the builder of the bid is `builder`.
      (state.builders (by decide)).data[signed.message.builderIndex.toNat]? = some builder ∧
      -- In `state`, that builder is active.
      isActiveBuilder state (by decide) signed.message.builderIndex = .ok true ∧
      -- In `state`, the signature of the bid is valid.
      verifyExecutionPayloadBidSignature config checks state (by decide) signed = .ok true := by
  unfold validateExecutionPayloadBid at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨timely, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨due, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  rename_i parentState parentOf
  obtain ⟨lookahead, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨root, rootOf, accepted⟩ := bind_ok_iff.mp accepted
  split at accepted
  · cases accepted
  rename_i preferences held
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  obtain ⟨compatible, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨onHead, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨randao, randaoOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨mix, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
  split at accepted
  · cases accepted
  rename_i builder builderOf
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨active, activeOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨isActive, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨limit, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨covered, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨exiting, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨valid, validOf, accepted⟩ := bind_ok_iff.mp accepted
  have isValid : valid = true := by simpa [pure, Except.pure] using accepted
  have same : signed.message.prevRandao = randao := by simpa using mix
  have isActive : active = true := by simpa using isActive
  subst isValid isActive same
  exact ⟨parentState, state, builder, root, preferences, parentOf, mapError_ok_iff.mp randaoOf,
    rootOf, held, stateOf, builderOf, mapError_ok_iff.mp activeOf, mapError_ok_iff.mp validOf⟩

/-- **BID with a Heze parent: a bid from `F` on is checked in the upgraded state of its parent.**

A Heze head or parent is no reason to reject it. -/
theorem bid_accept_crosses {signed : SignedExecutionPayloadBid preset .pq} {status : PayloadStatus}
    {parent : BeaconState preset .hegota}
    -- The state of the parent block is the Heze state `parent`.
    (parentOf : view.state? signed.message.parentBlockRoot = some ⟨.hegota, parent⟩)
    -- The view accepts the bid.
    (accepted : view.validateExecutionPayloadBid config checks seen status signed currentTimeMs =
      .ok accept) :
    -- Some Heze state `pre` upgrades to the Izar state `post`.
    ∃ pre post count state, upgradeToIzar1880 config pre = .ok post ∧
      -- The state `pre` is in the epoch `F`.
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      -- The state `post` advances by some count of slots to `state`.
      advanceSlots config checks count post = .ok state ∧
      -- In `state`, the signature of the bid is valid.
      verifyExecutionPayloadBidSignature config checks state (by decide) signed = .ok true := by
  obtain ⟨other, state, -, -, -, same, -, -, -, stateOf, -, -, valid⟩ := bid_accept_reads accepted
  rw [parentOf, Option.some.injEq] at same
  subst same
  obtain ⟨pre, post, count, upgraded, epoch, -, rest⟩ :=
    ForkedBeaconState.izarStateAt_crosses stateOf
  exact ⟨pre, post, count, state, upgraded, epoch, rest, valid⟩

/-- **R8 with a Heze head: without preferences from the Heze topic, no bid for `F` passes.** -/
theorem bid_for_switch_not_accepted {signed : SignedExecutionPayloadBid preset .pq}
    {status : PayloadStatus}
    (without : Proofs.Gossip.IzarSwitch.NoSwitchPreferences preset config seen)
    (atSwitch : computeEpochAtSlot preset signed.message.slot = config.IZAR_FORK_EPOCH) :
    view.validateExecutionPayloadBid config checks seen status signed currentTimeMs ≠
      .ok accept := fun accepted => by
  obtain ⟨-, -, -, root, preferences, -, -, -, held, -⟩ := bid_accept_reads accepted
  exact without _ root preferences held atSwitch

/-- **From `S` on, preferences for a slot before `S` are ignored on an Izar topic.**

So the check never reaches a Heze state at a Heze slot, and it neither accepts nor rejects them.

The clock disparity is below a slot. -/
theorem preferences_before_switch_ignored {view : CrossingView preset} {seen : Seen}
    {signed : SignedProposerPreferences .pq} {currentTimeMs : UInt64} {past : Bool}
    -- The Izar part computes whether the proposal slot is past, with no error.
    (computed : view.izar.isPastSlot config signed.message.proposalSlot currentTimeMs =
      .ok past)
    -- The clock disparity is below the length of a slot.
    (small : config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < config.SLOT_DURATION_MS.toNat)
    -- The time is at or after the start of `S`, the first slot of Izar.
    (reached : Proofs.Gossip.IzarSwitch.switchMs preset config view.izar.genesisTimeMs ≤
      currentTimeMs.toNat)
    -- The proposal slot is before `S`.
    (before : signed.message.proposalSlot.toNat <
      config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The view ignores the preferences, for some reason.
    ∃ reason, view.validateProposerPreferences config checks seen signed currentTimeMs =
      .ok (.ignore reason) := by
  have isPast := Proofs.Gossip.IzarSwitch.isPastSlot_of_before_switch computed small reached before
  subst isPast
  unfold CrossingView.validateProposerPreferences
  simp only [ignoreUnless_andThenM, computed, bind, Except.bind]
  split
  · split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **R9: the proposer and the key of accepted preferences come from the dependent block.**

The state is that of the dependent block at the start of the lookahead.

For `F + 1` that start is the first slot of `F`, so a Heze state is read across the upgrade. -/
theorem preferences_accept_reads_dependent {signed : SignedProposerPreferences .pq}
    -- The view accepts the preferences.
    (accepted : view.validateProposerPreferences config checks seen signed currentTimeMs =
      .ok accept) :
    -- The view holds the state `dependentState` of the dependent block.
    ∃ dependentState start state, view.state? signed.message.dependentRoot = some dependentState ∧
      -- The lookahead for the epoch of the proposal slot starts at the slot `start`.
      computeShufflingLookaheadStartSlot preset
        (computeEpochAtSlot preset signed.message.proposalSlot) = .ok start ∧
      -- The dependent state, read as an Izar state for that lookahead, is `state`.
      dependentState.izarLookaheadState config checks start = .ok state ∧
      -- In the lookahead of `state`, the proposer of the slot is the signer of the preferences.
      lookaheadProposer state (by decide) start signed.message.proposalSlot =
        .ok signed.message.validatorIndex ∧
      -- In `state`, the signature of the preferences is valid.
      isValidProposerPreferencesSignature config checks state signed = .ok true := by
  unfold validateProposerPreferences at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨past, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨start, startOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨future, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · rename_i dependentState held
      obtain ⟨dependentSlot, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
      obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
      obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨proposer, proposerOf, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨same, accepted⟩ := andThenM_eq_ok_accept.mp accepted
      obtain ⟨valid, validOf, accepted⟩ := bind_ok_iff.mp accepted
      have isValid : valid = true := by simpa [pure, Except.pure] using accepted
      have isProposer : proposer = signed.message.validatorIndex := by simpa using same
      exact ⟨dependentState, start, state, held, mapError_ok_iff.mp startOf, stateOf,
        isProposer ▸ proposerOf, isValid ▸ validOf⟩

/-- **R9: a Heze dependent block is read across the upgrade.** -/
theorem izarLookaheadState_crosses {dependent : BeaconState preset .hegota} {start : Slot}
    {state : BeaconState preset .pq}
    -- The Heze dependent state, read as an Izar state for the lookahead, is `state`.
    (stateOf : (⟨.hegota, dependent⟩ : ForkedBeaconState preset).izarLookaheadState config checks
      start = .ok state) :
    -- Some Heze state `pre` upgrades to the Izar state `post`.
    ∃ pre post count, upgradeToIzar1880 config pre = .ok post ∧
      -- The state `pre` is in the epoch `F`.
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      -- It is at the first slot of its epoch.
      pre.slot % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The state `post` advances by some count of slots to `state`.
      advanceSlots config checks count post = .ok state := by
  unfold ForkedBeaconState.izarLookaheadState at stateOf
  split at stateOf
  · exact ForkedBeaconState.izarStateAt_crosses stateOf
  · cases stateOf

/-- **With a Heze head from before `F`, `headState` is the head's state across the upgrade.** -/
theorem headState_crosses {head : BeaconState preset .hegota} {state : BeaconState preset .pq}
    (headOf : view.blockState view.head = .ok ⟨.hegota, head⟩)
    (stateOf : view.headState config = .ok state) :
    ∃ pre post count, upgradeToIzar1880 config pre = .ok post ∧
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      pre.slot % preset.SLOTS_PER_EPOCH = 0 ∧
      advanceSlots config .bls count post = .ok state := by
  unfold headState at stateOf
  simp only [headOf, bind, Except.bind] at stateOf
  split at stateOf
  · split at stateOf
    · cases stateOf
    · exact ForkedBeaconState.izarStateAt_crosses stateOf
  · cases stateOf

/-- **PSL: when a proposer slashing is accepted, with a head of either fork.**

The proposer, its key and the epoch are those of the head state.

So a Heze head is no reason to reject. -/
theorem proposerSlashing_accept_iff {slashing : ProposerSlashing .pq}
    {state : BeaconState preset .pq} {proposer : Validator} {valid1 valid2 : Bool}
    -- The head state of the view is `state`.
    (stateOf : view.headState config = .ok state)
    -- In `state`, the proposer of the first header is the validator `proposer`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the signature of the first header, under its key, gives `valid1`.
    (first : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader1 = .ok valid1)
    -- The check of the signature of the second header, under the same key, gives `valid2`.
    (second : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader2 = .ok valid2) :
    -- The view accepts the slashing exactly when the following hold.
    view.validateProposerSlashing config checks seen slashing = .ok accept ↔
      -- No proposer slashing of that proposer was seen.
      slashing.signedHeader1.message.proposerIndex ∉ seen.proposerSlashingIndices ∧
        -- The two headers have the same slot.
        slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot ∧
        -- They have the same proposer.
        slashing.signedHeader1.message.proposerIndex =
          slashing.signedHeader2.message.proposerIndex ∧
        -- They differ.
        slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
        -- The proposer is slashable at the epoch of `state`.
        isSlashableValidator proposer (getCurrentEpoch state) = true ∧
        -- Both signatures are valid.
        valid1 = true ∧ valid2 = true := by
  unfold validateProposerSlashing
  simp only [stateOf, found, first, second, bind, Except.bind, andThenM_eq_ok_accept,
    ignoreUnless_eq_accept, rejectUnless_eq_accept, pure, Except.pure, Except.ok.injEq]
  simp [seenKeys_contains_eq_false]

/-- **ASL: when an attester slashing is accepted, with a head of either fork.**

The registry, the keys and the epoch are those of the head state. -/
theorem attesterSlashing_accept_iff {slashing : AttesterSlashing preset .pq}
    {state : BeaconState preset .pq} {valid1 valid2 opened : Bool}
    -- The Izar part computes whether the topic is open at that time, as `opened`.
    (clock : attesterSlashingsOpen config view.izar currentTimeMs = .ok opened)
    -- The head state of the view is `state`.
    (stateOf : view.headState config = .ok state)
    -- The check of the first attestation in `state` gives `valid1`.
    (first : isValidIndexedAttestation config checks state slashing.attestation1 = .ok valid1)
    -- The check of the second attestation in `state` gives `valid2`.
    (second : isValidIndexedAttestation config checks state slashing.attestation2 = .ok valid2) :
    -- The view accepts the slashing exactly when the following hold.
    view.validateAttesterSlashing config checks seen slashing currentTimeMs = .ok accept ↔
      -- The topic is open, and the slashing carries at most the signatures a block carries.
      opened = true ∧ attesterSlashingSignaturesFit slashing = true ∧
        -- Some validator named by both attestations has no attester slashing seen.
        (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) = true ∧
        -- The data of the two attestations is slashable.
        isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
        -- Every index of the first attestation names a validator of `state`.
        indicesInRange state slashing.attestation1 = true ∧
        -- Every index of the second attestation names a validator of `state`.
        indicesInRange state slashing.attestation2 = true ∧
        -- The first attestation passes the checks of its structure.
        indexedAttestationStructure (by decide) 1 slashing.attestation1 = accept ∧
        -- The second attestation passes the checks of its structure.
        indexedAttestationStructure (by decide) 2 slashing.attestation2 = accept ∧
        -- Some validator named by both is slashable in `state`.
        (slashableIndices slashing).any (isSlashableIndex state) = true ∧
        -- Both attestations are valid.
        valid1 = true ∧ valid2 = true := by
  unfold validateAttesterSlashing
  simp only [clock, stateOf, first, second, bind, Except.bind, Except.mapError,
    andThenM_eq_ok_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept, pure, Except.pure,
    Except.ok.injEq]

end Reads

end CrossingView

end EthLib.Consensus
