module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainRoom
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomRun
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private count of the blocks of a chain.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainBlock

/-!
# Proofs: a valid block from Gloas extends a chain of accepted blocks

A chain of accepted blocks keeps the facts of `ChainHolds`.

With the facts on the payments and the queues, they give a valid block the room that it needs.

So the block is accepted, and the chain with the block is again a chain of accepted blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {start : RunStart} {step : BlockStep}
  {limits : BlockLimits} {spent : ChainSpend}
  {budget epochs startEpoch blocks count least scale builders index : Nat}

/-- What a chain gives a block beyond `ChainHolds`, on the state at the slot of the block. -/
structure ChainRoom (builders index budget : Nat) (state : BeaconState Preset.mainnet fork) :
    Prop where
  /-- The payments, the queues and the committees have room. -/
  pending : PendingRoom builders index budget ⟨fork, state⟩
  /-- From Izar each effective balance is at most the maximum that its validator stores. -/
  stored : .izar ≤ fork → ∀ v ∈ state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance

/-- **The facts of a chain give a block within the limits all its room**, on a mainnet schedule. -/
theorem ChainHolds.blockRoom {engine : ExecutionEngine Preset.mainnet fork}
    {state : BeaconState Preset.mainnet fork} {block : BeaconBlock Preset.mainnet fork}
    -- The block is from Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale fork)
    -- The chain spent no more than its allowance.
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
      state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ Preset.mainnet.chainBlocks epochs)
    -- The epoch of the state is at most the last epoch of the chain.
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (bounded : BlockBounded limits block.body)
    -- The rewards of one block fit on top of the balances.
    (rewards : BlockRewardsFit config start step limits budget epochs scale fork)
    (room : ChainRoom builders index budget state)
    -- The builders have room for the builder deposit requests of one payload, up to 2^40.
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    -- The withdrawal index has room for the withdrawals of one payload, below 2^64.
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The builder deposits of the block overflow no balance.
    (deposits : BuilderDepositsFit state gloas block.body)
    -- The state holds no block at its slot yet, and the slot has a proposer in the registry.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The proposer index of the slot is computed, and it is in the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    -- The block has the room that its checked arithmetic needs on the state.
    BlockRoom config checks engine state gloas block
      (attestationBudget config start step limits budget epochs)
      (start.scores + config.INACTIVITY_SCORE_BIAS.toNat * epochs) (blockScale fork scale) := by
  have member : MainnetMember config := scheduled
  have conditions := (numbers.conditionsAt member).spend spentLe
  have covers := (numbers.covers fork (Nat.le_refl _)).spend spentLe
  have roomy := numbers.room
  have size := holds.bounded.size_le
  change state.validators.data.size ≤ start.load + 2 * spent.load at size
  have loadLe := spentLe.2
  have few := numbers.load
  have seats := numbers.seats
  have epochRoom := conditions.run.epochRoom
  have delay : config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ≤
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
    have mainnet : Config.mainnet.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ≤
        Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by decide
    exact mainnet
  have period : config.SHARD_COMMITTEE_PERIOD.toNat ≤
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
    have mainnet : Config.mainnet.SHARD_COMMITTEE_PERIOD.toNat ≤
        Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by decide
    exact mainnet
  have late : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have funded := holds.supply_le_budget conditions raised within
  -- The balances fit with one churn, and the balances of two validators fit.
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have effectiveLe := holds.bounded.effective_le baseRun (by omega)
  have churnRoom := baseRun.churnRoom
  have tripled := baseRun.tripled
  have churn : exitChurnCeiling config state ≤
      exitChurnBound Preset.mainnet config budget := by
    unfold exitChurnCeiling exitChurnBound
    omega
  have least : budget ≤ exitChurnBound Preset.mainnet config budget := by
    unfold exitChurnBound
    omega
  exact
    { start :=
        { invariant := holds.invariant
          validators := by omega
          builders :=
            { payments := room.pending.payments.facts
              builders := (Nat.add_le_add_right room.pending.payments.builders _).trans buildersFit
              balances := deposits
              delay := by omega }
          withdrawalIndex := Nat.lt_of_le_of_lt
            (Nat.add_le_add_right room.pending.queues.index _) indexFits
          partials := holds.bounded.partialWithdrawals (Nat.le_trans (by decide) gloas)
          early := fun same => by
            have := congrArg UInt64.toNat same
            omega
          votes := fun before => room.pending.votes.room (by decide) fresh before
          period := fun _ => by decide
          threshold := fun _ => by decide }
      requests :=
        { exits := holds.exitRoom gloas conditions (Nat.le_refl _) covers (by decide)
            raised within (partialExitCost_le_limits bounded ((Nat.le_add_right _ _).trans funded))
          matched := holds.invariant.balancesMatch
          served := by omega
          partials := room.pending.queues.sums
          balances := by omega
          doubled := by omega
          storedBound := holds.shaped.storedBound
          capRoom := by decide }
      nodup := holds.sets.nodup
      slashings := holds.slashingRoom gloas conditions (Nat.le_refl _) covers (by decide)
        (by decide) (by cases fork <;> decide) (by cases fork <;> decide) raised within proposer
      attesting := fun _ turned => ChainHolds.attestationRoom gloas (start := start.spend spent)
        (step := step.spend spent) conditions (Nat.le_refl _) holds raised within
        bounded (by omega)
        (fun pq => by rw [member.orbitSize, blockScale, ite_eq_left pq]; omega) rewards.votes
        room.stored (room.pending.weights.paymentRoom (by omega)) turned
      committees := room.pending.committees
      sync := fun during =>
        { holds := ChainHolds.withinBudget (start := start.spend spent) (step := step.spend spent)
            during.2 conditions holds raised within
          increment := by decide
          scaled := by decide
          incrementLe := by cases fork <;> decide
          slots := by decide
          members := by decide
          fits := by
            have share := Nat.mul_le_mul_right
              (64 * Preset.mainnet.baseRewardCeilingAt fork)
              (show state.validators.data.size ≤ start.load + 2 * step.allowance.load by omega)
            have := rewards.registry during.2
            change attestationBudget config start step limits budget epochs + _ < _
            omega
          keys := (room.pending.keys during).1
          proposer := proposer }
      rewards := rewards.aggregate }

/-- From Gloas each fork but the tag of Izar is a consensus fork. -/
private theorem consensus_eq_of_gloas (gloas : .glamsterdam ≤ fork) (named : fork ≠ .izar) :
    fork.consensus = fork := by
  revert gloas named
  cases fork <;> decide

/-- The conditions on the envelope of a block: its signature and its state root.

They apply when the transition validates its result. -/
structure ValidEnvelope (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine Preset.mainnet fork) (state : BeaconState Preset.mainnet fork)
    (signed : SignedBeaconBlock Preset.mainnet fork) : Prop where
  /-- The proposer signed the block. -/
  signature : ValidBlockSignature config checks state signed
  /-- The block names the root of the state that its steps give. -/
  rooted : ∀ after, processBlock config checks engine state signed.message = .ok after →
    hashTreeRoot after = .ok signed.message.stateRoot

/-- **A valid block extends a chain of accepted blocks**, on a mainnet schedule.

`ScenarioChainAboveFloor` asks for the success of each block, which the conditions here replace.

The slots before the block are assumed to pass (`advancedOk`).

`ScenarioChainAboveFloor.exists_next_of_valid` proves that too, with this theorem as its step. -/
theorem ScenarioChainAboveFloor.exists_block_of_valid {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine Preset.mainnet fork}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult : Bool}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale fork)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The block is within the limits, and what it spends is within the allowance.
    (bounded : BlockBounded limits signed.message.body)
    -- The spend of the chain with the block is within the allowance.
    (spentLe : spent + blockSpend signed.message.body ≤ step.allowance)
    -- The slot of the block is later than the last one, within the epochs of the chain.
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    {advanced : BeaconState Preset.mainnet fork}
    -- The slots before the block pass, and reach a state at the fork of the block.
    (advancedOk : processSlotsAcross config checks reached signed.message.slot =
      .ok ⟨fork, advanced⟩)
    (ends : ScenarioEndsAboveFloor config least checks reached
      (signed.message.slot.toNat - reached.state.slot.toNat))
    -- From PQ the orbit candidates, times the ejection balance, are within the base-reward total.
    (floor : .pq ≤ fork → TotalActiveFloor config advanced)
    -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
    (underived : SlashesUnderived advanced signed.message.body)
    -- The rewards of one block fit on top of the balances.
    (rewards : BlockRewardsFit config start step limits budget epochs scale fork)
    -- The builders and the withdrawal index have room for one more payload.
    (room : ChainRoom builders index budget advanced)
    -- The builders have room for the builder deposit requests of one payload, up to 2^40.
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    -- The withdrawal index has room for the withdrawals of one payload, below 2^64.
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The builder deposits of the block overflow no balance.
    (deposits : BuilderDepositsFit advanced gloas signed.message.body)
    -- The block is valid on the state at its slot.
    (valid : ValidBlock config checks advanced gloas signed.message)
    -- When the transition validates its result, the signature and the state root are valid too.
    (envelope : validateResult = true →
      ValidEnvelope config checks engine advanced signed) :
    -- The transition accepts the block.
    ∃ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after ∧
      -- The chain with the block is again a chain of accepted blocks.
      ScenarioChainAboveFloor config limits least checks forked (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, after⟩ := by
  have member : MainnetMember config := scheduled
  obtain ⟨later, slotsOk⟩ : reached.state.slot.toNat < signed.message.slot.toNat ∧
      advanceSlotsAcross config checks (signed.message.slot.toNat - reached.state.slot.toNat)
        reached = .ok ⟨fork, advanced⟩ := by
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at advancedOk
    obtain ⟨_, later, slotsOk⟩ := advancedOk
    exact ⟨UInt64.lt_iff_toNat_lt.mp later, slotsOk⟩
  obtain ⟨dep, load⟩ := spentLe
  simp only [ChainSpend.add_deposits, ChainSpend.add_load] at dep load
  have priorLe : spent ≤ step.allowance := ⟨by omega, by omega⟩
  -- The slots before the block keep the facts of the chain.
  have before := chain.holds member numbers
    (fork_le_of_chainSteps (advanceSlotsAcross_chainSteps slotsOk)) holds priorLe
    ((Nat.div_le_div_right later.le).trans within)
  have time : (reached.state.slot.toNat +
      (signed.message.slot.toNat - reached.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
    rwa [Nat.add_sub_cancel' later.le]
  have epochEnds := ends.epochsOpen member numbers priorLe before time
  have signers : SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) reached
      (signed.message.slot.toNat - reached.state.slot.toNat) := by
    have raised := ends.signers numbers
    exact raised
  have advancedHolds := ChainHolds.of_advanceSlotsAcross_stake
    ((numbers.conditionsAt member).spend priorLe) (Nat.le_refl _) _ before time signers
    (fun i lt s so b c rd pq => (epochEnds i lt s so b c rd pq).supplyOpen)
    (fun _ => member.delays) (by intro _; decide) (fun _ _ => by decide) slotsOk
  have advancedSlot : advanced.slot.toNat = signed.message.slot.toNat := by
    have := advanceSlotsAcross_slot _ slotsOk
    dsimp only at this
    omega
  have raised := le_chainBlocks_of_counted (by decide)
    (counted_of_slots (by decide) before.counted advancedHolds.started
      (by rw [advancedSlot]; exact later))
    (by rw [advancedSlot]; exact within)
  obtain ⟨_, found, -⟩ := valid.header.unslashed
  have blockRoom := advancedHolds.blockRoom gloas (checks := checks) (engine := engine)
    scheduled numbers priorLe raised (by rwa [getCurrentEpoch_toNat, advancedSlot]) bounded rewards
    room
    buildersFit indexFits deposits valid.header.fresh ⟨_, valid.header.proposer,
      (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1⟩
  have : NeZero Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat := ⟨by decide⟩
  have : NeZero Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := ⟨by decide⟩
  obtain ⟨after, applied⟩ := applySignedBlock_exists_ok_of_valid (validateResult := validateResult)
    (by decide) Preset.mainnet_withdrawalsFit (by decide) valid blockRoom
    (fun validate => (envelope validate).signature) (fun validate => (envelope validate).rooted)
  have ok : stateTransitionAcross config checks engine reached signed validateResult =
      .ok after := by
    -- Only the tag of Izar itself is not a consensus fork from Gloas on.
    have consensus := consensus_eq_of_gloas gloas advancedHolds.scheduled
    simp only [stateTransitionAcross, advancedOk, consensus, and_self, ↓reduceDIte, bind,
      Except.bind]
    exact applied
  exact ⟨after, ok, .block chain bounded ends (fun pq _ read => by
    cases Except.ok.inj (slotsOk.symm.trans read)
    exact floor pq) (fun _ _ read => by
    cases Except.ok.inj (slotsOk.symm.trans read)
    exact underived) ok⟩

end EthLib.Consensus
