module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainExtend
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.BuilderEther
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomRun
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private shape of a state after a run of slots.
import all EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: a list of valid Izar blocks is accepted

Each block is valid on the state at its slot, after the blocks before it.

So the slots before each block pass, and the transition accepts the block.

The conditions never assume that the slots or a block succeed.

They hold for each state that the slots reach, or that the blocks before reach.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {config : Config} {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
  {limits : BlockLimits} {spent : ChainSpend}
  {budget epochs startEpoch blocks count least scale builders index : Nat}

/-! ## The room at the start of a chain -/

/-- What the first state of a chain needs beyond `ChainHolds`.

The state is at Gloas or later, where the builders and their payments exist. -/
structure AnchorRoom (builders index budget : Nat) (forked : ForkedBeaconState Preset.mainnet) :
    Prop where
  /-- The payments and the queues are within their bounds. -/
  pending : PendingRoom builders index budget forked
  /-- From Izar each effective balance is at most the maximum that its validator stores. -/
  stored : .izar ≤ forked.fork → ∀ v ∈ forked.state.validators.data,
    v.effectiveBalance ≤ v.maxEffectiveBalance

/-- A run of slots keeps the effective balances within the stored maxima. -/
private theorem stored_advanceSlotsAcross :
    ∀ (count : Nat) {forked next : ForkedBeaconState Preset.mainnet}, Shaped forked.state →
      (.izar ≤ forked.fork → ∀ v ∈ forked.state.validators.data,
        v.effectiveBalance ≤ v.maxEffectiveBalance) →
      advanceSlotsAcross config checks count forked = .ok next →
      .izar ≤ next.fork → ∀ v ∈ next.state.validators.data,
        v.effectiveBalance ≤ v.maxEffectiveBalance
  | 0, forked, next, _, stored, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ stored
  | count + 1, forked, next, shaped, stored, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    have one : advanceSlotsAcross config checks 1 forked = .ok reached := by
      simp only [advanceSlotsAcross, reachedOk, bind, Except.bind, pure, Except.pure]
    exact stored_advanceSlotsAcross count
      (advanceSlotsAcross_shaped .mainnet (fun _ _ => by decide) one shaped)
      (effectiveBalance_le_maxEffectiveBalance_advanceSlotAcross .mainnet reachedOk
        (fun _ => shaped.capped) stored) rest

/-- A chain of accepted blocks keeps the effective balances within the stored maxima. -/
private theorem ScenarioChainAboveFloor.stored {forked reached : ForkedBeaconState Preset.mainnet}
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    (shaped : Shaped forked.state)
    (stored : .izar ≤ forked.fork → ∀ v ∈ forked.state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance) :
    Shaped reached.state ∧ (.izar ≤ reached.fork → ∀ v ∈ reached.state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance) := by
  induction chain with
  | start => exact ⟨shaped, stored⟩
  | block _ _ _ _ ok ih =>
    obtain ⟨_, -, advancedOk, -, blockOk⟩ := stateTransitionAcross_advanced ok
    exact ⟨stateTransitionAcross_shaped .mainnet (fun _ _ => by decide) ok ih.1, fun izar =>
      effectiveBalance_le_maxEffectiveBalance_processBlock izar blockOk
        (stored_advanceSlotsAcross _ ih.1 ih.2 advancedOk izar)⟩

/-- A chain of accepted blocks never moves the fork back. -/
private theorem ScenarioChainAboveFloor.fork_le {forked reached : ForkedBeaconState Preset.mainnet}
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached) :
    forked.fork ≤ reached.fork := by
  induction chain with
  | start => exact Nat.le_refl _
  | block _ _ _ _ ok earlier =>
    exact Nat.le_trans earlier (fork_le_of_chainSteps (stateTransitionAcross_chainSteps ok))

/-- The numbers of a scenario serve every fork up to the last one. -/
private theorem ScenarioNumbers.mono {last earlier : Fork} (le : earlier ≤ last)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    ScenarioNumbers start step limits budget epochs startEpoch least scale earlier :=
  { numbers with
    covers := fun fork before => numbers.covers fork (Nat.le_trans before le)
    orbit := fun pq => numbers.orbit (Nat.le_trans pq le) }

/-! ## One block after a chain -/

/-- The conditions on the next block of a chain, on the state before its slots.

None of them assumes that the slots or the block succeed. -/
structure ValidNextBlock (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks) (engine : ExecutionEngine Preset.mainnet .pq)
    (validateResult : Bool) (reached : ForkedBeaconState Preset.mainnet)
    (signed : SignedBeaconBlock Preset.mainnet .pq) : Prop where
  /-- The block is at a later slot. -/
  later : reached.state.slot < signed.message.slot
  /-- Its body is within the limits. -/
  bounded : BlockBounded limits signed.message.body
  -- The next five are those of `processSlotsAcross_exists_ok_of_scenarioAboveFloor`.
  /-- Each epoch end on the way meets the floors and the limits of the chain.

  Before Izar it asks for the signers only below `signerStakeFloor`. -/
  ends : ScenarioEndsAboveFloor config least checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The draws of proposers and committees on the way end. -/
  draws : DrawsEnd config checks reached (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The states on the way have lists within their limits. -/
  sized : StatesSized config checks reached (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- An upgrade to Izar on the way has its indices. -/
  indices : IzarUpgradeIndices config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- It also has enough registered validators. -/
  izarInputs : IzarUpgradeInputs config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The block is valid on the Izar state that the slots reach. -/
  valid : ∀ advanced, processSlotsAcross config checks reached signed.message.slot =
    .ok advanced → ∃ state, advanced = ⟨.pq, state⟩ ∧
      ValidBlock config checks state (by decide) signed.message ∧
      -- When the transition validates its result, the signature and the state root count too.
      (validateResult = true → ValidIzarEnvelope config checks engine state signed) ∧
      -- The candidates of the orbit are within the active stake.
      TotalActiveFloor config state

/-- **A valid block after a chain of accepted blocks is accepted**, slots included.

The chain with the block is then again a chain of accepted blocks.

The chain starts at Gloas or later, as `AnchorRoom` asks. -/
theorem ScenarioChainAboveFloor.exists_next_of_valid
    {engine : ExecutionEngine Preset.mainnet .pq}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet .pq} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    -- The first state of the chain has the facts and the room.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (anchor : AnchorRoom builders index budget forked)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The builders and the withdrawal index have room for the payload of each block.
    (buildersFit : builders +
      (count + 1) * Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    (indexFits : index + (count + 1) * Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and the builder deposits of the block fit 64 bits together.
    (etherFits : ∀ gloas : .glamsterdam ≤ reached.fork, builderBalanceSum reached.state gloas +
      blockBuilderDeposits signed.message.body < 2 ^ 64)
    -- The block is within the allowance and the epochs of the chain, and it is valid.
    (spentLe : spent + blockSpend signed.message.body ≤ step.allowance)
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    (next : ValidNextBlock config limits least checks engine validateResult reached signed) :
    ∃ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after ∧
      ScenarioChainAboveFloor config limits least checks forked (count + 1)
        (spent + blockSpend signed.message.body) ⟨.pq, after⟩ := by
  have member : MainnetMember config := scheduled.eq
  have later := UInt64.lt_iff_toNat_lt.mp next.later
  have priorLe : spent ≤ step.allowance := by
    obtain ⟨dep, load⟩ := spentLe
    simp only [ChainSpend.add_deposits, ChainSpend.add_load] at dep load
    exact ⟨by omega, by omega⟩
  have reachedWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    later.le).trans within
  have reachedFork : reached.fork ≤ .pq := by
    generalize reached.fork = fork
    cases fork <;> decide
  have reachedNumbers := numbers.mono reachedFork
  have room := chain.pendingRoom scheduled reachedNumbers holds priorLe reachedWithin
    (by rw [Nat.succ_mul] at buildersFit; omega) anchor.pending
  -- The slots before the block pass, from Gloas on.
  have altair : ¬reached.fork < .altair :=
    Nat.not_lt_of_le (Nat.le_trans (by decide) room.payments.gloas)
  obtain ⟨advanced, advancedOk, -⟩ := processSlotsAcross_exists_ok_of_scenarioAboveFloor scheduled
    reachedNumbers holds chain priorLe next.later within next.ends next.draws next.sized
    (fun early => absurd early altair) next.indices next.izarInputs
  obtain ⟨state, rfl, valid, envelope, floor⟩ := next.valid advanced advancedOk
  -- They keep the room of the payments, the queues and the stored maxima.
  have slotsOk : advanceSlotsAcross config checks
      (signed.message.slot.toNat - reached.state.slot.toNat) reached = .ok ⟨.pq, state⟩ := by
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at advancedOk
    obtain ⟨_, -, ran⟩ := advancedOk
    exact ran
  -- They also keep the balances of the builders, so the deposits of the block overflow none.
  have deposits : BuilderDepositsFit state (by decide) signed.message.body := .of_sum (by
    have same := builderBalanceSum_advanceSlotsAcross _ room.payments.gloas
      (show Fork.glamsterdam ≤ Fork.pq by decide) slotsOk
    have fits := etherFits room.payments.gloas
    rw [← same] at fits
    exact fits)
  have before := chain.holds member numbers reachedFork holds priorLe reachedWithin
  have stateRoom := before.pendingRoom_advanceSlotsAcross scheduled numbers priorLe
    (by rwa [Nat.add_sub_cancel' later.le]) next.ends room slotsOk
  obtain ⟨shaped, stored⟩ := chain.stored holds.shaped anchor.stored
  have fits := numbers.room
  exact chain.exists_block_of_valid scheduled numbers holds next.bounded spentLe within advancedOk
    next.ends floor rewards
    ⟨stateRoom.payments, stateRoom.queues, stored_advanceSlotsAcross _ shaped stored slotsOk
      (show Fork.izar ≤ Fork.pq by decide), stateRoom.weights.paymentRoom (by omega)⟩
    (by rw [Nat.succ_mul] at buildersFit; omega) (by rw [Nat.succ_mul] at indexFits; omega)
    deposits valid envelope

/-! ## A list of blocks -/

/-- Each block of a list is valid after the ones before it.

The states after a block are those that the transition returns, if it accepts the block. -/
def ValidIzarBlocks (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks) (engine : ExecutionEngine Preset.mainnet .pq)
    (validateResult : Bool) :
    List (SignedBeaconBlock Preset.mainnet .pq) → ForkedBeaconState Preset.mainnet → Prop
  | [], _ => True
  | signed :: rest, reached =>
    ValidNextBlock config limits least checks engine validateResult reached signed ∧
      ∀ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after → ValidIzarBlocks config limits least checks engine validateResult rest
          ⟨.pq, after⟩

/-- **A list of valid Izar blocks is accepted**, and gives a chain of accepted blocks.

`ScenarioChainAboveFloor` takes the success of each block as a premise, which this proves.

The chain starts at Gloas or later, as `AnchorRoom` asks. -/
theorem exists_scenarioChain_of_valid {engine : ExecutionEngine Preset.mainnet .pq}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {items : List (SignedBeaconBlock Preset.mainnet .pq)} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    -- The first state of the chain has the facts and the room.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (anchor : AnchorRoom builders index budget forked)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The builders and the withdrawal index have room for the payload of each block.
    (buildersFit : builders + (count + items.length) *
      Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    (indexFits : index + (count + items.length) *
      Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and all builder deposits fit 64 bits together.
    --
    -- `anchor` puts the first state at Gloas or later, so this always applies.
    (etherFits : ∀ gloas : .glamsterdam ≤ reached.fork, builderBalanceSum reached.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.message.body).sum < 2 ^ 64)
    -- The blocks are within the allowance and the epochs of the chain, and each is valid.
    (spentLe : (items.map fun signed => blockSpend signed.message.body).foldl (· + ·) spent ≤
      step.allowance)
    (within : ∀ signed ∈ items, signed.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (valid : ValidIzarBlocks config limits least checks engine validateResult items reached) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks engine state signed validateResult
        return ⟨.pq, after⟩) reached = .ok last ∧
      ScenarioChainAboveFloor config limits least checks forked (count + items.length)
        ((items.map fun signed => blockSpend signed.message.body).foldl (· + ·) spent) last := by
  induction items generalizing count spent reached with
  | nil => exact ⟨reached, rfl, chain⟩
  | cons signed rest ih =>
    obtain ⟨next, later⟩ := valid
    simp only [List.length_cons] at buildersFit indexFits
    simp only [List.map_cons, List.sum_cons] at etherFits
    -- The rest of the list only adds to what the blocks spend.
    have grows : ∀ (items : List ChainSpend) (first : ChainSpend),
        first ≤ items.foldl (· + ·) first := by
      intro items
      induction items with
      | nil => exact fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons one others grown =>
        intro first
        have := grown (first + one)
        exact ⟨(Nat.le_add_right _ _).trans this.1, (Nat.le_add_right _ _).trans this.2⟩
    have firstLe : spent + blockSpend signed.message.body ≤ step.allowance :=
      ⟨(grows _ _).1.trans spentLe.1, (grows _ _).2.trans spentLe.2⟩
    have countLe := Nat.mul_le_mul_right
      Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
      (show count + 1 ≤ count + (rest.length + 1) by omega)
    have indexLe := Nat.mul_le_mul_right Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat
      (show count + 1 ≤ count + (rest.length + 1) by omega)
    obtain ⟨after, ok, extended⟩ := chain.exists_next_of_valid scheduled numbers rewards holds
      anchor (by omega) (by omega) (fun gloas => by have := etherFits gloas; omega) firstLe
      (within signed List.mem_cons_self) next
    -- The block raises the balances of the builders by at most its own builder deposits.
    have ether : ∀ gloas : .glamsterdam ≤ Fork.pq, builderBalanceSum after gloas +
        (rest.map fun signed => blockBuilderDeposits signed.message.body).sum < 2 ^ 64 :=
      fun gloas => by
        have since := Nat.le_trans anchor.pending.payments.gloas chain.fork_le
        have grown := builderBalanceSum_stateTransitionAcross_le since ok
        have := etherFits since
        omega
    have shift : count + (rest.length + 1) = count + 1 + rest.length := by omega
    obtain ⟨last, restOk, whole⟩ := ih extended (by rwa [← shift]) (by rwa [← shift]) ether spentLe
      (fun other member => within other (List.mem_cons_of_mem _ member)) (later after ok)
    refine ⟨last, ?_, by rw [List.length_cons, shift]; exact whole⟩
    simp only [List.foldlM_cons, ok, bind, Except.bind, pure, Except.pure]
    exact restOk

/-- **After a list of valid Izar blocks, the slots before the next block pass.**

It is `processSlotsAcross_exists_ok_of_scenarioAboveFloor` with no accepted block as a premise.

The conditions on the last slots read the state that the blocks reach. -/
theorem processSlotsAcross_exists_ok_of_validBlocks {engine : ExecutionEngine Preset.mainnet .pq}
    {forked : ForkedBeaconState Preset.mainnet}
    {items : List (SignedBeaconBlock Preset.mainnet .pq)} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    -- The first state has the facts and the room, also for the payload of each block.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (anchor : AnchorRoom builders index budget forked)
    (buildersFit : builders + items.length *
      Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    (indexFits : index + items.length *
      Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and all builder deposits fit 64 bits together.
    --
    -- `anchor` puts the first state at Gloas or later, so this always applies.
    (etherFits : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.message.body).sum < 2 ^ 64)
    -- The blocks are within the allowance and the epochs of the chain, and each is valid.
    (spentLe : (items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0 ≤
      step.allowance)
    (within : ∀ signed ∈ items, signed.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (valid : ValidIzarBlocks config limits least checks engine validateResult items forked) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks engine state signed validateResult
        return ⟨.pq, after⟩) forked = .ok last ∧
      ∀ slot : Slot, last.state.slot < slot →
        slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
        ScenarioEndsAboveFloor config least checks last (slot.toNat - last.state.slot.toNat) →
        DrawsEnd config checks last (slot.toNat - last.state.slot.toNat) →
        StatesSized config checks last (slot.toNat - last.state.slot.toNat) →
        EpochLimitBeforeAltair last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeIndices config checks last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeInputs config checks last (slot.toNat - last.state.slot.toNat) →
        ∃ after, processSlotsAcross config checks last slot = .ok after := by
  obtain ⟨last, ran, chain⟩ := exists_scenarioChain_of_valid scheduled numbers rewards holds
    anchor (count := 0) .start (by simpa using buildersFit) (by simpa using indexFits)
    etherFits spentLe within valid
  refine ⟨last, ran, fun slot later slotWithin ends draws sized limit indices izarInputs => ?_⟩
  have reachedFork : last.fork ≤ .pq := by
    generalize last.fork = fork
    cases fork <;> decide
  obtain ⟨after, ok, -⟩ := processSlotsAcross_exists_ok_of_scenarioAboveFloor scheduled
    (numbers.mono reachedFork) holds chain spentLe later slotWithin ends draws sized limit indices
    izarInputs
  exact ⟨after, ok⟩

end EthLib.Consensus
