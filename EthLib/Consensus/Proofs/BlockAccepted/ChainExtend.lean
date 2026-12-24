module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainRoom
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomPayments
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomQueues
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private count of the blocks of a chain.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainBlock

/-!
# Proofs: a valid Izar block extends a chain of accepted blocks

A chain of accepted blocks keeps the facts of `ChainHolds`.

With the facts on the payments and the queues, they give a valid block the room that it needs.

So the block is accepted, and the chain with the block is again a chain of accepted blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {config : Config} {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
  {limits : BlockLimits} {spent : ChainSpend}
  {budget epochs startEpoch blocks count least scale builders index : Nat}

/-- What a chain gives a block beyond `ChainHolds`: facts on payments, queues and stored maxima. -/
structure ChainRoom (builders index : Nat) (state : BeaconState Preset.mainnet .pq) : Prop where
  /-- Each builder covers what it owes, and the builders are at most `builders`. -/
  payments : PaymentsWithin builders ⟨.pq, state⟩
  /-- The queued partial withdrawals fit, and the next withdrawal index is at most `index`. -/
  queues : QueuesWithin index ⟨.pq, state⟩
  /-- Each effective balance is at most the maximum that its validator stores. -/
  stored : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance
  /-- Each pending payment has room for the validators that may still weigh it. -/
  paid : PaymentRoom state

/-- **The facts of a chain give a block within the limits all its room**, on a mainnet schedule. -/
theorem ChainHolds.izarBlockRoom {engine : ExecutionEngine Preset.mainnet .pq}
    {state : BeaconState Preset.mainnet .pq} {block : BeaconBlock Preset.mainnet .pq}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
      state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ Preset.mainnet.chainBlocks epochs)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (bounded : BlockBounded limits block.body)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    (room : ChainRoom builders index state)
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The builder deposits of the block overflow no balance.
    (deposits : BuilderDepositsFit state (by decide) block.body)
    -- The slot has a proposer in the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    BlockRoom config checks engine state (by decide) block
      (attestationBudget config start step limits budget epochs)
      (start.scores + config.INACTIVITY_SCORE_BIAS.toNat * epochs) scale := by
  have member : MainnetMember config := scheduled.eq
  have conditions := (numbers.conditionsAt member).spend spentLe
  have covers := (numbers.covers .pq (Nat.le_refl _)).spend spentLe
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
            { payments := room.payments.facts
              builders := (Nat.add_le_add_right room.payments.builders _).trans buildersFit
              balances := deposits
              delay := by omega }
          withdrawalIndex := Nat.lt_of_le_of_lt (Nat.add_le_add_right room.queues.index _) indexFits
          partials := holds.bounded.partialWithdrawals (by decide)
          early := fun same => by
            have := congrArg UInt64.toNat same
            omega
          votes := fun before => absurd before (by decide)
          period := fun before => absurd before (by decide) }
      requests :=
        { exits := holds.exitRoom (by decide) conditions (Nat.le_refl _) covers (by decide)
            raised within (partialExitCost_le_limits bounded ((Nat.le_add_right _ _).trans funded))
          matched := holds.invariant.balancesMatch
          served := by omega
          partials := room.queues.sums
          balances := by omega
          doubled := by omega
          storedBound := holds.shaped.storedBound
          capRoom := by decide }
      nodup := holds.sets.nodup
      slashings := holds.slashingRoom (by decide) conditions (Nat.le_refl _) covers (by decide)
        (by decide) (by decide) raised within proposer
      attesting := fun _ turned => ChainHolds.attestationRoom (start := start.spend spent)
        (step := step.spend spent) conditions (Nat.le_refl _) holds raised within
        bounded (by omega) (by rw [member.orbitSize]; omega) rewards room.stored room.paid turned
      -- The operations and the aggregate of earlier forks are not in an Izar block.
      committees := fun before => absurd before (by decide)
      sync := fun during => absurd during.2 (by decide)
      rewards := fun before => absurd before (by decide) }

/-- The conditions on the envelope of an Izar block: its signature and its state root.

They apply when the transition validates its result. -/
structure ValidIzarEnvelope (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine Preset.mainnet .pq) (state : BeaconState Preset.mainnet .pq)
    (signed : SignedBeaconBlock Preset.mainnet .pq) : Prop where
  /-- The proposer signed the block. -/
  signature : ValidBlockSignature config checks state signed
  /-- The block names the root of the state that its steps give. -/
  rooted : ∀ after, processBlock config checks engine state signed.message = .ok after →
    hashTreeRoot after = .ok signed.message.stateRoot

/-- **A valid Izar block extends a chain of accepted blocks**, on a mainnet schedule.

`ScenarioChainAboveFloor` asks for the success of each block, which the conditions here replace.

The slots before the block are assumed to pass (`advancedOk`).

`ScenarioChainAboveFloor.exists_next_of_valid` proves that too, with this theorem as its step. -/
theorem ScenarioChainAboveFloor.exists_block_of_valid
    {engine : ExecutionEngine Preset.mainnet .pq}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet .pq} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The block is within the limits, and what it spends is within the allowance.
    (bounded : BlockBounded limits signed.message.body)
    (spentLe : spent + blockSpend signed.message.body ≤ step.allowance)
    -- The slot of the block is later than the last one, within the epochs of the chain.
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    {advanced : BeaconState Preset.mainnet .pq}
    (advancedOk : processSlotsAcross config checks reached signed.message.slot =
      .ok ⟨.pq, advanced⟩)
    (ends : ScenarioEndsAboveFloor config least checks reached
      (signed.message.slot.toNat - reached.state.slot.toNat))
    (floor : TotalActiveFloor config advanced)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    -- The builders and the withdrawal index have room for one more payload.
    (room : ChainRoom builders index advanced)
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The builder deposits of the block overflow no balance.
    (deposits : BuilderDepositsFit advanced (by decide) signed.message.body)
    -- The block is valid on the state at its slot.
    (valid : ValidBlock config checks advanced (by decide) signed.message)
    (envelope : validateResult = true →
      ValidIzarEnvelope config checks engine advanced signed) :
    ∃ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after ∧
      ScenarioChainAboveFloor config limits least checks forked (count + 1)
        (spent + blockSpend signed.message.body) ⟨.pq, after⟩ := by
  have member : MainnetMember config := scheduled.eq
  obtain ⟨later, slotsOk⟩ : reached.state.slot.toNat < signed.message.slot.toNat ∧
      advanceSlotsAcross config checks (signed.message.slot.toNat - reached.state.slot.toNat)
        reached = .ok ⟨.pq, advanced⟩ := by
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
  obtain ⟨-, raised⟩ := raised_of_slots (by decide) before.counted advancedHolds.started
    advancedSlot later within
  obtain ⟨_, found, -⟩ := valid.header.unslashed
  have blockRoom := advancedHolds.izarBlockRoom (checks := checks) (engine := engine) scheduled
    numbers priorLe raised (by rwa [getCurrentEpoch_toNat, advancedSlot]) bounded rewards room
    buildersFit indexFits deposits ⟨_, valid.header.proposer,
      (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1⟩
  have : NeZero Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat := ⟨by decide⟩
  have : NeZero Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := ⟨by decide⟩
  obtain ⟨after, applied⟩ := applySignedBlock_exists_ok_of_valid (validateResult := validateResult)
    (by decide) Preset.mainnet_withdrawalsFit (by decide) valid blockRoom
    (fun validate => (envelope validate).signature) (fun validate => (envelope validate).rooted)
  have ok : stateTransitionAcross config checks engine reached signed validateResult =
      .ok after := by
    have consensus : Fork.pq.consensus = Fork.pq := by decide
    simp only [stateTransitionAcross, advancedOk, consensus, and_self, ↓reduceDIte, bind,
      Except.bind]
    exact applied
  exact ⟨after, ok, .block chain bounded ends (fun _ _ read => by
    cases Except.ok.inj (slotsOk.symm.trans read)
    exact floor) ok⟩

end EthLib.Consensus
