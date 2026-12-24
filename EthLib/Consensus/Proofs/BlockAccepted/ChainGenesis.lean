module

public import EthLib.Consensus.Proofs.BlockAccepted.AnchorGenesis
public import EthLib.Consensus.Proofs.BlockAccepted.ChainWide
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunGenesis
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private bounds of the Izar upgrade on mainnet.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunEmpty

/-!
# Proofs: from genesis, a list of valid blocks and its slots process

The history from genesis proves every structural fact of the state where the list starts.

So that state needs only bounds on its numbers.

The history also gives the sizes of the states, the indices of the upgrade and the keys of draws.

So each block needs fewer conditions on the slots before it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {start : RunStart} {step : BlockStep} {limits : BlockLimits}
  {spent : ChainSpend} {budget epochs startEpoch blocks count least scale : Nat}

/-- The conditions on the next block of a chain with a history from genesis.

They are those of `ValidNextBlock` that the history does not prove. -/
structure ValidNextBlockOfHistory {fork : Fork} (config : Config) (limits : BlockLimits) (least : Nat)
    (engine : ExecutionEngine Preset.mainnet fork) (validateResult : Bool)
    (reached : ForkedBeaconState Preset.mainnet)
    (signed : SignedBeaconBlock Preset.mainnet fork) : Prop where
  /-- The block is at a later slot. -/
  later : reached.state.slot < signed.message.slot
  /-- Its body is within the limits. -/
  bounded : BlockBounded limits signed.message.body
  /-- Each epoch end on the way meets the floors and the limits of the chain. -/
  ends : ScenarioEndsAboveFloor config least .bls reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The random searches of the draws on the way end. -/
  draws : DrawsEndOfKeys config .bls reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- An upgrade to Izar on the way has enough registered validators. -/
  izarInputs : IzarUpgradeInputs config .bls reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- The block is from Gloas, and valid on the state of its fork that the slots reach. -/
  valid : ∀ advanced, processSlotsAcross config .bls reached signed.message.slot =
    .ok advanced → ∃ (gloas : .glamsterdam ≤ fork) (state : BeaconState Preset.mainnet fork),
      advanced = ⟨fork, state⟩ ∧ ValidBlock config .bls state gloas signed.message ∧
      -- When the transition validates its result, the signature and the state root count too.
      (validateResult = true → ValidEnvelope config .bls engine state signed) ∧
      -- From PQ the candidates of the orbit are within the active stake.
      (.pq ≤ fork → TotalActiveFloor config state)

/-- Each block of a list is valid after the ones before it, on a history from genesis. -/
def ValidBlocksOfHistory (config : Config) (limits : BlockLimits) (least : Nat)
    (engine : ∀ fork, ExecutionEngine Preset.mainnet fork) (validateResult : Bool) :
    List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork) →
      ForkedBeaconState Preset.mainnet → Prop
  | [], _ => True
  | ⟨fork, signed⟩ :: rest, reached =>
    ValidNextBlockOfHistory config limits least (engine fork) validateResult reached signed ∧
      ∀ after, stateTransitionAcross config .bls (engine fork) reached signed validateResult =
        .ok after → ValidBlocksOfHistory config limits least engine validateResult rest
          ⟨fork, after⟩

/-- A history from genesis proves the conditions that `ValidNextBlockOfHistory` leaves out. -/
private theorem ValidNextBlockOfHistory.validNextBlock {fork : Fork}
    {engine : ExecutionEngine Preset.mainnet fork} {validateResult : Bool}
    {g forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet fork} (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least .bls forked count spent reached)
    (spentLe : spent ≤ step.allowance)
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    (next : ValidNextBlockOfHistory config limits least engine validateResult reached signed) :
    ValidNextBlock config limits least .bls engine validateResult reached signed := by
  have later := UInt64.lt_iff_toNat_lt.mp next.later
  have reachedFork : reached.fork ≤ .pq := by
    generalize reached.fork = fork
    cases fork <;> decide
  have history := run.chainSteps.trans chain.chainSteps
  -- Phase 0 has no queue, no payment and no registration.
  have none : ∀ {later : Fork}, .altair ≤ later → ¬ later ≤ g.fork := fun altair le =>
    absurd (Nat.le_trans altair le) (by rw [genesis.phase0]; decide)
  have inside : UpgradeIndicesInside g.state :=
    ⟨fun late => absurd late (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late.1 (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late (none (by decide))⟩
  have registered : BuilderRegistrationsBounded 0 reached :=
    builderRegistrationsBounded_of_chainSteps history
      fun heze => absurd heze.1 (none (by decide))
  have conditions := (numbers.conditionsAt member).spend spentLe
  have before := chain.holds member numbers reachedFork holds spentLe
    ((Nat.div_le_div_right later.le).trans within)
  have time : (reached.state.slot.toNat +
      (signed.message.slot.toNat - reached.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
    rwa [Nat.add_sub_cancel' later.le]
  have signers : SignersOrStakeAtEnds config .bls budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) reached
      (signed.message.slot.toNat - reached.state.slot.toNat) := by
    have raised := next.ends.signers numbers
    exact raised
  have opened := next.ends.epochsOpen member numbers spentLe before time
  exact
    { later := next.later
      bounded := next.bounded
      ends := next.ends
      draws := next.draws.drawsEnd genesis history
      sized := fun steps below state stateOk gloas => by
        have stepsWithin : (reached.state.slot.toNat + steps) /
            Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs :=
          (Nat.div_le_div_right (by omega)).trans time
        have stateHolds := ChainHolds.of_advanceSlotsAcross_stake conditions (Nat.le_refl _) steps
          before stepsWithin (fun i lt => signers i (by omega))
          (fun i lt s so b c rd pq => (opened i (by omega) s so b c rd pq).supplyOpen)
          (fun _ => member.delays) (by intro _; decide) (fun _ _ => by decide) stateOk
        exact stateHolds.sized_of_gloas conditions
          (by rwa [getCurrentEpoch_toNat, advanceSlotsAcross_slot steps stateOk]) gloas
          ((builderRegistrationsBounded_of_chainSteps (advanceSlotsAcross_chainSteps stateOk)
            registered).lt (Nat.zero_le _))
      indices := .of_start (UpgradeIndicesInside.of_chainSteps history fun _ => inside)
        member.izarBounds
      izarInputs := next.izarInputs
      valid := next.valid }

/-- On a history from genesis, valid blocks meet the conditions with no history. -/
private theorem validBlocks_of_history {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {validateResult : Bool} {g forked reached : ForkedBeaconState Preset.mainnet}
    {items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)} (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least .bls forked count spent reached)
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) spent ≤
      step.allowance)
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (valid : ValidBlocksOfHistory config limits least engine validateResult items reached) :
    ValidBlocks config limits least .bls engine validateResult items reached := by
  induction items generalizing count spent reached with
  | nil => trivial
  | cons item rest ih =>
    obtain ⟨fork, signed⟩ := item
    obtain ⟨next, later⟩ := valid
    -- What the blocks so far spend is at most what the whole list spends.
    have grows : ∀ (items : List ChainSpend) (first : ChainSpend),
        first ≤ items.foldl (· + ·) first := by
      intro items
      induction items with
      | nil => exact fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons one others grown =>
        intro first
        have := grown (first + one)
        exact ⟨(Nat.le_add_right _ _).trans this.1, (Nat.le_add_right _ _).trans this.2⟩
    have priorLe : spent ≤ step.allowance :=
      ⟨(grows _ _).1.trans spentLe.1, (grows _ _).2.trans spentLe.2⟩
    refine ⟨next.validNextBlock member numbers genesis run holds chain priorLe
      (within ⟨fork, signed⟩ List.mem_cons_self), fun after ok => ?_⟩
    refine ih (.block chain next.bounded next.ends (fun pq advanced advancedOk => ?_) ok) spentLe
      (fun other member => within other (List.mem_cons_of_mem _ member)) (later after ok)
    -- The slots before the block reach the state on which the block is valid.
    have slotsOk : processSlotsAcross config .bls reached signed.message.slot =
        .ok ⟨fork, advanced⟩ := by
      have ensured : ensure (reached.state.slot < signed.message.slot)
          (TransitionError.slotNotAfter signed.message.slot reached.state.slot) = .ok () :=
        ensure_ok_iff.mpr next.later
      simp only [processSlotsAcross, ensured, bind, Except.bind]
      exact advancedOk
    obtain ⟨-, state, same, -, -, floor⟩ := next.valid _ slotsOk
    cases same
    exact floor pq

/-- **From genesis, every slot and block of a list of valid blocks processes.**

A run from genesis with BLS checks reaches the start state, at Gloas or later.

The history proves the structure of that state, so its conditions are only numbers:

- `bounded`: at most 48 million ETH and 2.7 million validators, both with the pending deposits;
- `counted`, `indexed`: at most `2^39` builders, and a withdrawal index of at most `2^63`;
- `weights`: no pending payment can reach more weight than the budget allows;
- `ether`: the builders hold and receive at most 12.8 billion ETH in the window.

The list lasts at most 4441 epochs, and spends at most the allowance of the scenario.

After its last block, the slots of the same window process too, under conditions on them only. -/
theorem exists_ok_of_validBlocks_of_genesis {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {validateResult : Bool} {g forked : ForkedBeaconState Preset.mainnet}
    {items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    (gloas : .glamsterdam ≤ forked.fork)
    (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The numbers of the start state are within their bounds.
    (bounded : RunBounded config (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat)
      (171 * 10 ^ 15) 0 forked.state)
    (counted : (forked.state.builders gloas).data.size ≤ 2 ^ 39)
    (indexed : (forked.state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat ≤ 2 ^ 63)
    (weights : WeightsWithin (171 * 10 ^ 15) forked)
    -- The builders hold and receive at most 100 times 128 million ETH.
    (ether : builderBalanceSum forked.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum ≤
        builderEtherMainnetWide)
    -- The blocks are within the allowance and the window, and each is valid.
    (few : items.length ≤ 2 ^ 32)
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) 0 ≤
      BlockStep.pqMainnetWide.allowance)
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ (getCurrentEpoch forked.state).toNat + 4441)
    (valid : ValidBlocksOfHistory config BlockLimits.mainnetWide (16 * 10 ^ 9) engine
      validateResult items forked) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls (engine signed.1) state signed.2
          validateResult
        return ⟨signed.1, after⟩) forked = .ok last ∧
      ∀ slot : Slot, last.state.slot < slot →
        slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
          (getCurrentEpoch forked.state).toNat + 4441 →
        -- Only the first two epoch ends after the last block read a signer.
        --
        -- With at least 3 million ETH active, they ask nothing.
        SignersEarlyBelowFloor config .bls last (slot.toNat - last.state.slot.toNat) →
        (.pq ≤ last.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) .bls last
          (min (slot.toNat - last.state.slot.toNat) (64 - last.state.slot.toNat % 32))) →
        DrawsEndOfKeys config .bls last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeInputs config .bls last (slot.toNat - last.state.slot.toNat) →
        ∃ after, processSlotsAcross config .bls last slot = .ok after := by
  have member : MainnetMember config := scheduled.eq
  have altair : .altair ≤ forked.fork := Nat.le_trans (by decide) gloas
  -- The effective balances are at most 4/3 of 48 million ETH.
  have budgeted : effectiveBalanceSum forked.state ≤ 171 * 10 ^ 15 := by
    rcases bounded.effective with le | le
    · have effective : (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat).effective =
        48 * 10 ^ 15 := rfl
      omega
    · have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
      have down : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
      have supply : (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat).supply =
        48 * 10 ^ 15 := rfl
      rw [quotient, down, supply] at le
      omega
  have holds := ChainHolds.of_genesis (step := BlockStep.pqMainnetWide) genesis run altair
    .mainnet .mainnet (by decide) (by decide) member.withdrawable bounded budgeted
  have size := bounded.size_le
  change forked.state.validators.data.size ≤ 2700000 at size
  have anchor := AnchorRoom.of_genesis genesis run gloas (by omega) (by decide) counted indexed
    weights
  obtain ⟨last, ran, chain⟩ := exists_scenarioChain_of_valid_pqMainnetWide scheduled early holds
    anchor few (fun _ => ether) spentLe within (validBlocks_of_history member
      (scenarioNumbers_pqMainnetWide early .pq) genesis run holds .start spentLe within valid)
  refine ⟨last, ran, fun slot later slotWithin signers floors draws izarInputs => ?_⟩
  obtain ⟨after, ok, -⟩ :=
    processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_genesis scheduled genesis run
      altair early bounded chain spentLe later slotWithin signers floors draws izarInputs
  exact ⟨after, ok⟩

end EthLib.Consensus
