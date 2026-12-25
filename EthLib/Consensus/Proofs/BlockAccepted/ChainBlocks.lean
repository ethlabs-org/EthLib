module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainExtend
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.BuilderEther
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomFulu
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private theorem that joins the parts of the draws on mainnet.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunEmpty
-- The proofs use the private shape of a state after a run of slots.
import all EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: a list of valid blocks from Gloas on is accepted

Each block is valid on the state at its slot, after the blocks before it.

So the slots before each block pass, and the state transition accepts the block.

No condition assumes that a block, or a whole slot, succeeds.

They do assume four things about the slots on the way:

- from Izar, 32 unslashed validators are active two epochs after each epoch end;
- each random search that has a validator to pick ends;
- the lists of each state stay within the sizes that give it a root;
- the epoch ends meet the floors of active stake.

The conditions hold for each state that the slots reach, or that the blocks before reach.

The fork choice has rules of its own, and a block that the transition accepts may fail them.

The start state is at Fulu or later, and each block is from Gloas on.

So a list can start with the first block of Gloas, at the slot of the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {config : Config} {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
  {limits : BlockLimits} {spent : ChainSpend}
  {budget epochs startEpoch blocks count least scale builders index : Nat}

/-! ## The room at the start of a chain -/

/-- What the state before a block needs beyond `ChainHolds`.

From Gloas the builders and their payments exist, and are within their bounds.

At Fulu they do not exist yet, and the upgrade to Gloas makes builders from the pending deposits. -/
structure AnchorRoom (builders index ether budget : Nat)
    (forked : ForkedBeaconState Preset.mainnet) : Prop where
  /-- The queues, and from Gloas the payments, are within their bounds. -/
  pending : FuluRoom index forked ∨ PendingRoom builders index budget forked
  /-- From Gloas the builders hold at most `ether` Gwei. -/
  ether : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas ≤ ether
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

/-- The numbers of a scenario serve every fork up to the last one. -/
private theorem ScenarioNumbers.mono {last earlier : Fork} (le : earlier ≤ last)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    ScenarioNumbers start step limits budget epochs startEpoch least scale earlier :=
  { numbers with
    covers := fun fork before => numbers.covers fork (Nat.le_trans before le)
    orbit := fun pq => numbers.orbit (Nat.le_trans pq le) }

/-! ## One block after a chain -/

/-- The conditions on the next block of a chain, on the state before its slots.

None of them assumes that the block, or a whole slot, succeeds.

`enough`, `draws` and `izarInputs` do assume what each random draw on the way needs.

`sized` assumes that each state on the way has a root, and `ends` that the stake floors hold.

Some conditions are stricter than the protocol:

- `bounded` caps the deposits and the requests of the block, where the protocol has no such cap;
- `ends` and a part of `valid` ask for floors of active stake;
- the last part of `valid` forbids slashings of keys that nobody holds;
- `ValidBid.outside` is stricter for a builder that asks to exit. -/
structure ValidNextBlock {fork : Base.Fork} (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks) (engine : ExecutionEngine Preset.mainnet fork)
    (validateResult : Bool) (reached : ForkedBeaconState Preset.mainnet)
    (signed : SignedBeaconBlock Preset.mainnet fork) : Prop where
  /-- The block is at a later slot. -/
  later : reached.state.slot < signed.message.slot
  /-- Its body is within the limits. -/
  bounded : BlockBounded limits signed.message.body
  -- The next six are those of `processSlotsAcross_exists_ok_of_scenarioAboveFloor`.
  /-- Each epoch end on the way meets the floors and the limits of the chain.

  Before Izar it asks for the signers only below `signerStakeFloor`. -/
  ends : ScenarioEndsAboveFloor config least checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- From Izar, 32 unslashed validators are active two epochs after each epoch end on the way. -/
  enough : EnoughActiveAtEnds config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- Each search on the way that has a validator to pick ends, which depends on hashes.

  Before Izar it also says that the keys are valid, and holds the need for active validators.

  A proposer or sync committee draw needs one.

  From Gloas each slot's payload committee needs a member, so an epoch needs `SLOTS_PER_EPOCH`. -/
  draws : DrawsEndOfCandidates config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The states on the way have lists within their limits, so each of them has a root. -/
  sized : StatesSized config checks reached (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- An upgrade to Izar on the way has its indices. -/
  indices : IzarUpgradeIndices config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- It also has enough registered validators, and its draws return a result. -/
  izarInputs : IzarUpgradeInputs config checks reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The block is from Gloas, and valid on the state of its fork that the slots reach. -/
  valid : ∀ advanced, processSlotsAcross config checks reached signed.message.slot =
    .ok advanced → ∃ (gloas : .glamsterdam ≤ fork) (state : BeaconState Preset.mainnet fork),
      advanced = ⟨fork, state⟩ ∧ ValidBlock config checks state gloas signed.message ∧
      -- When the transition validates its result, the signature and the state root count too.
      (validateResult = true → ValidEnvelope config checks engine state signed) ∧
      -- From PQ the count of orbit candidates, times 16 ETH, is within the active stake.
      --
      -- It holds for the previous and the current epoch.
      (.pq ≤ fork → TotalActiveFloor config state) ∧
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      SlashesUnderived state signed.message.body

/-- **A valid block after a chain of accepted blocks is accepted**, slots included.

The chain with the block is then again a chain of accepted blocks, with room for the next one.

The state before the block is at Fulu or later, as `AnchorRoom` asks. -/
theorem ScenarioChainAboveFloor.exists_next_of_valid {fork : Base.Fork} {ether : Nat}
    {engine : ExecutionEngine Preset.mainnet fork}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult : Bool}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of one block fit on top of the balances, at each fork of the blocks.
    (rewards : ∀ fork, .glamsterdam ≤ fork →
      BlockRewardsFit config start step limits budget epochs scale fork)
    -- The first state of the chain has the facts, and the state before the block has the room.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    (anchor : AnchorRoom builders index ether budget reached)
    -- Before Gloas, the pending deposits can become builders at the upgrade.
    (waiting : reached.fork < .glamsterdam →
      start.load + 2 * step.allowance.load ≤ builders ∧ budget ≤ ether)
    -- The builders and the withdrawal index have room for the payload of the block.
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    -- The withdrawal index has room for the withdrawals of one payload, below 2^64.
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and the builder deposits of the block fit 64 bits together.
    (etherFits : ether + blockBuilderDeposits signed.message.body < 2 ^ 64)
    -- The block is within the allowance and the epochs of the chain, and it is valid.
    (spentLe : spent + blockSpend signed.message.body ≤ step.allowance)
    -- The epoch of the block is at most the last epoch of the chain.
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    (next : ValidNextBlock config limits least checks engine validateResult reached signed) :
    -- The transition accepts the block.
    ∃ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after ∧
      -- The chain with the block is again a chain of accepted blocks.
      ScenarioChainAboveFloor config limits least checks forked (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, after⟩ ∧
      -- The block is from Gloas or later.
      .glamsterdam ≤ fork ∧
      -- The state after the block has the room, with the payload of the block added.
      AnchorRoom (builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)
        (index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
        (ether + blockBuilderDeposits signed.message.body) budget ⟨fork, after⟩ := by
  have member : MainnetMember config := scheduled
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
  -- The slots before the block pass, from Fulu on.
  have altair : ¬reached.fork < .altair := by
    rcases anchor.pending with fulu | room
    · rw [fulu.fulu]
      decide
    · exact Nat.not_lt_of_le (Nat.le_trans (by decide) room.payments.gloas)
  obtain ⟨advanced, advancedOk, advancedHolds⟩ :=
    processSlotsAcross_exists_ok_of_scenarioAboveFloor scheduled
      reachedNumbers holds chain priorLe next.later within next.ends
      (member.drawsEnd next.enough next.draws) next.sized
      (fun early => absurd early altair) next.indices next.izarInputs
  obtain ⟨gloas, state, rfl, valid, envelope, floor, underived⟩ := next.valid advanced advancedOk
  have slotsOk : advanceSlotsAcross config checks
      (signed.message.slot.toNat - reached.state.slot.toNat) reached = .ok ⟨fork, state⟩ := by
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at advancedOk
    obtain ⟨_, -, ran⟩ := advancedOk
    exact ran
  have before := chain.holds member numbers reachedFork holds priorLe reachedWithin
  have time : (reached.state.slot.toNat +
      (signed.message.slot.toNat - reached.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
    rwa [Nat.add_sub_cancel' later.le]
  -- The slots give the state of the block its room, also across the upgrade to Gloas.
  obtain ⟨stateRoom, held⟩ : PendingRoom builders index budget ⟨fork, state⟩ ∧
      builderBalanceSum state gloas ≤ ether := by
    rcases anchor.pending with fulu | room
    · obtain ⟨load, more⟩ := waiting (by rw [fulu.fulu]; decide)
      rcases before.fuluRoom_advanceSlotsAcross scheduled numbers priorLe load time next.ends fulu
        slotsOk with still | ⟨room, holding⟩
      · exact absurd gloas (by rw [show fork = .fusaka from still.fulu]; decide)
      · exact ⟨room, (holding gloas).trans more⟩
    · refine ⟨before.pendingRoom_advanceSlotsAcross scheduled numbers priorLe time next.ends room
        slotsOk, ?_⟩
      have same := builderBalanceSum_advanceSlotsAcross _ room.payments.gloas gloas slotsOk
      exact (Nat.le_of_eq same).trans (anchor.ether _)
  have stored := stored_advanceSlotsAcross _ before.shaped anchor.stored slotsOk
  have named : fork ≤ .pq := by cases fork <;> decide
  obtain ⟨after, ok, extended⟩ := chain.exists_block_of_valid scheduled (numbers.mono named) holds
    next.bounded spentLe within advancedOk next.ends floor underived (rewards fork gloas)
    ⟨stateRoom, stored⟩ buildersFit indexFits
    (.of_sum (Nat.lt_of_le_of_lt (Nat.add_le_add_right held _) etherFits)) valid envelope
  -- The block keeps the room, with its own payload added.
  obtain ⟨applied, -, appliedOk, -, blockOk⟩ := stateTransitionAcross_advanced ok
  cases Except.ok.inj (slotsOk.symm.trans appliedOk)
  have few : after.validators.data.size ≤ 2 ^ 40 := by
    have whole := extended.holds member numbers named holds spentLe
      (by rwa [(stateTransitionAcross_slot ok).2])
    have size := whole.bounded.size_le
    change after.validators.data.size ≤ start.load + 2 * _ at size
    have := numbers.load
    have := spentLe.2
    omega
  exact ⟨after, ok, extended, gloas,
    .inr (stateRoom.processBlock advancedHolds.sets.inRange few buildersFit blockOk),
    fun late => (builderBalanceSum_processBlock_le blockOk).trans (Nat.add_le_add_right held _),
    fun izar => effectiveBalance_le_maxEffectiveBalance_processBlock izar blockOk (stored izar)⟩

/-! ## A list of blocks -/

/-- Each block of a list is valid after the ones before it.

The states after a block are those that the transition returns, if it accepts the block. -/
def ValidBlocks (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks) (engine : ∀ fork, ExecutionEngine Preset.mainnet fork)
    (validateResult : Bool) :
    List ((fork : Base.Fork) × SignedBeaconBlock Preset.mainnet fork) →
      ForkedBeaconState Preset.mainnet → Prop
  | [], _ => True
  | ⟨fork, signed⟩ :: rest, reached =>
    ValidNextBlock config limits least checks (engine fork) validateResult reached signed ∧
      ∀ after, stateTransitionAcross config checks (engine fork) reached signed validateResult =
        .ok after → ValidBlocks config limits least checks engine validateResult rest
          ⟨fork, after⟩

/-- **A list of valid blocks is accepted**, and gives a chain of accepted blocks.

`ScenarioChainAboveFloor` takes the success of each block as a premise, which this proves.

The state before the first block is at Fulu or later, as `AnchorRoom` asks.

So the first block can be the first one of Gloas, at the slot of the upgrade. -/
theorem exists_scenarioChain_of_valid {ether : Nat}
    {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {forked reached : ForkedBeaconState Preset.mainnet}
    {items : List ((fork : Base.Fork) × SignedBeaconBlock Preset.mainnet fork)}
    {validateResult : Bool}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of one block fit on top of the balances, at each fork of the blocks.
    (rewards : ∀ fork, .glamsterdam ≤ fork →
      BlockRewardsFit config start step limits budget epochs scale fork)
    -- The first state of the chain has the facts, and the state before the blocks has the room.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    (anchor : AnchorRoom builders index ether budget reached)
    -- Before Gloas, the pending deposits can become builders at the upgrade.
    (waiting : reached.fork < .glamsterdam →
      start.load + 2 * step.allowance.load ≤ builders ∧ budget ≤ ether)
    -- The builders and the withdrawal index have room for the payload of each block.
    (buildersFit : builders + items.length *
      Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The withdrawal index has room for the withdrawals of each payload, below 2^64.
    (indexFits : index + items.length *
      Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and all builder deposits fit 64 bits together.
    (etherFits : ether +
      (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum < 2 ^ 64)
    -- The blocks are within the allowance and the epochs of the chain, and each is valid.
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) spent ≤
      step.allowance)
    -- The epoch of each block is at most the last epoch of the chain.
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (valid : ValidBlocks config limits least checks engine validateResult items reached) :
    -- The transition accepts each block in turn, and reaches a last state.
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks (engine signed.1) state signed.2
          validateResult
        return ⟨signed.1, after⟩) reached = .ok last ∧
      -- The chain with the blocks is again a chain of accepted blocks.
      ScenarioChainAboveFloor config limits least checks forked (count + items.length)
        ((items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) spent) last := by
  induction items generalizing count spent reached builders index ether with
  | nil => exact ⟨reached, rfl, chain⟩
  | cons item rest ih =>
    obtain ⟨fork, signed⟩ := item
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
    rw [Nat.succ_mul] at buildersFit indexFits
    obtain ⟨after, ok, extended, gloas, room⟩ := chain.exists_next_of_valid scheduled numbers
      rewards holds anchor waiting (by omega) (by omega) (by omega) firstLe
      (within ⟨fork, signed⟩ List.mem_cons_self) next
    have shift : count + (rest.length + 1) = count + 1 + rest.length := by omega
    obtain ⟨last, restOk, whole⟩ := ih extended room
      (fun early => absurd gloas (Nat.not_le_of_lt early)) (by omega) (by omega) (by omega) spentLe
      (fun other member => within other (List.mem_cons_of_mem _ member)) (later after ok)
    refine ⟨last, ?_, by rw [List.length_cons, shift]; exact whole⟩
    simp only [List.foldlM_cons, ok, bind, Except.bind, pure, Except.pure]
    exact restOk

/-- **After a list of valid blocks, the slots before the next block pass.**

It is `processSlotsAcross_exists_ok_of_scenarioAboveFloor` with no accepted block as a premise.

The conditions on the last slots read the state that the blocks reach. -/
theorem processSlotsAcross_exists_ok_of_validBlocks {ether : Nat}
    {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {forked : ForkedBeaconState Preset.mainnet}
    {items : List ((fork : Base.Fork) × SignedBeaconBlock Preset.mainnet fork)}
    {validateResult : Bool}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- The rewards of one block fit on top of the balances, at each fork of the blocks.
    (rewards : ∀ fork, .glamsterdam ≤ fork →
      BlockRewardsFit config start step limits budget epochs scale fork)
    -- The first state has the facts and the room, also for the payload of each block.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (anchor : AnchorRoom builders index ether budget forked)
    -- Before Gloas, the pending deposits can become builders at the upgrade.
    (waiting : forked.fork < .glamsterdam →
      start.load + 2 * step.allowance.load ≤ builders ∧ budget ≤ ether)
    -- The builders have room for the builder deposit requests of each payload, up to 2^40.
    (buildersFit : builders + items.length *
      Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The withdrawal index has room for the withdrawals of each payload, below 2^64.
    (indexFits : index + items.length *
      Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and all builder deposits fit 64 bits together.
    (etherFits : ether +
      (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum < 2 ^ 64)
    -- The blocks are within the allowance and the epochs of the chain, and each is valid.
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) 0 ≤
      step.allowance)
    -- The epoch of each block is at most the last epoch of the chain.
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (valid : ValidBlocks config limits least checks engine validateResult items forked) :
    -- The transition accepts each block in turn, and reaches a last state.
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks (engine signed.1) state signed.2
          validateResult
        return ⟨signed.1, after⟩) forked = .ok last ∧
      -- The slots to a later slot within the epochs pass, when the conditions on the way hold.
      ∀ slot : Slot, last.state.slot < slot →
        slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
        ScenarioEndsAboveFloor config least checks last (slot.toNat - last.state.slot.toNat) →
        EnoughActiveAtEnds config checks last (slot.toNat - last.state.slot.toNat) →
        DrawsEndOfCandidates config checks last (slot.toNat - last.state.slot.toNat) →
        StatesSized config checks last (slot.toNat - last.state.slot.toNat) →
        EpochLimitBeforeAltair last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeIndices config checks last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeInputs config checks last (slot.toNat - last.state.slot.toNat) →
        ∃ after, processSlotsAcross config checks last slot = .ok after := by
  obtain ⟨last, ran, chain⟩ := exists_scenarioChain_of_valid scheduled numbers rewards holds
    (count := 0) .start anchor waiting buildersFit indexFits etherFits spentLe within valid
  refine ⟨last, ran, fun slot later slotWithin ends enough draws sized limit indices
    izarInputs => ?_⟩
  have member : MainnetMember config := scheduled
  have reachedFork : last.fork ≤ .pq := by
    generalize last.fork = fork
    cases fork <;> decide
  obtain ⟨after, ok, -⟩ := processSlotsAcross_exists_ok_of_scenarioAboveFloor scheduled
    (numbers.mono reachedFork) holds chain spentLe later slotWithin ends
    (member.drawsEnd enough draws) sized limit indices izarInputs
  exact ⟨after, ok⟩

end EthLib.Consensus
