module

public import EthLib.Consensus.Proofs.BlockAccepted.AnchorGenesis
public import EthLib.Consensus.Proofs.BlockAccepted.ChainObserved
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

The end of a window is again a state from genesis, so the next window can start there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {start : RunStart} {step : BlockStep} {limits : BlockLimits}
  {spent : ChainSpend} {budget epochs startEpoch blocks count least scale : Nat}

/-- The conditions on the next block of a chain with a history from genesis.

They are those of `ValidNextBlock` that the history does not prove. -/
structure ValidNextBlockOfHistory {fork : Fork} (config : Config) (limits : BlockLimits)
    (least : Nat) (engine : ExecutionEngine Preset.mainnet fork) (validateResult : Bool)
    (reached : ForkedBeaconState Preset.mainnet)
    (signed : SignedBeaconBlock Preset.mainnet fork) : Prop where
  /-- The block is at a later slot. -/
  later : reached.state.slot < signed.message.slot
  /-- Its body is within the limits. -/
  bounded : BlockBounded limits signed.message.body
  /-- Each epoch end on the way meets the floors and the limits of the chain. -/
  ends : ScenarioEndsAboveFloor config least .bls reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- From Izar, 32 unslashed validators are active two epochs after each epoch end on the way. -/
  enough : EnoughActiveAtEnds config .bls reached
    (signed.message.slot.toNat - reached.state.slot.toNat)
  /-- Each search on the way that has a validator to pick ends. -/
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
      (.pq ≤ fork → TotalActiveFloor config state) ∧
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      SlashesUnderived state signed.message.body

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
    {signed : SignedBeaconBlock Preset.mainnet fork}
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold, with PQ as the fork of the last block.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- A run from genesis reaches the state where the chain starts.
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    -- The bounds of the chain hold at that state.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A chain of blocks above the floor goes from that state to the reached state.
    (chain : ScenarioChainAboveFloor config limits least .bls forked count spent reached)
    -- The chain so far spends at most the allowance of a step.
    (spentLe : spent ≤ step.allowance)
    -- The epoch of the block is at most `epochs` past the start epoch.
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    -- The block meets the conditions that the history does not prove.
    (next : ValidNextBlockOfHistory config limits least engine validateResult reached signed) :
    -- The block then meets all the conditions of a next block.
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
      enough := next.enough
      draws := next.draws.drawsEndOfCandidates genesis history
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
    {items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)}
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold, with PQ as the fork of the last block.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    -- A run from genesis reaches the state where the chain starts.
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    -- The bounds of the chain hold at that state.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A chain of blocks above the floor goes from that state to the reached state.
    (chain : ScenarioChainAboveFloor config limits least .bls forked count spent reached)
    -- The chain so far and the blocks of the list spend at most the allowance of a step.
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) spent ≤
      step.allowance)
    -- The epoch of each block is at most `epochs` past the start epoch.
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Each block meets the conditions that the history does not prove.
    (valid : ValidBlocksOfHistory config limits least engine validateResult items reached) :
    -- The blocks then meet all the conditions of valid blocks.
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
    -- The slots before the block reach the state on which the block is valid.
    have slotsOk {advanced : BeaconState Preset.mainnet fork}
        (advancedOk : advanceSlotsAcross config .bls
          (signed.message.slot.toNat - reached.state.slot.toNat) reached = .ok ⟨fork, advanced⟩) :
        processSlotsAcross config .bls reached signed.message.slot = .ok ⟨fork, advanced⟩ := by
      have ensured : ensure (reached.state.slot < signed.message.slot)
          (TransitionError.slotNotAfter signed.message.slot reached.state.slot) = .ok () :=
        ensure_ok_iff.mpr next.later
      simp only [processSlotsAcross, ensured, bind, Except.bind]
      exact advancedOk
    refine ih (.block chain next.bounded next.ends (fun pq advanced advancedOk => ?_)
      (fun _ advanced advancedOk => ?_) ok) spentLe
      (fun other member => within other (List.mem_cons_of_mem _ member)) (later after ok)
    · obtain ⟨-, state, same, -, -, floor, -⟩ := next.valid _ (slotsOk advancedOk)
      cases same
      exact floor pq
    · obtain ⟨-, state, same, -, -, -, underived⟩ := next.valid _ (slotsOk advancedOk)
      cases same
      exact underived

/-- The bounds on the numbers of a state where a window of 4015 epochs starts, and of its blocks.

`RunBounded` holds the bounds on ETH, validators, inactivity scores, exits, churns and slashings.

The 2.7 million validators count every entry of the registry, also the exited ones. -/
structure WindowBounded (config : Config) (forked : ForkedBeaconState Preset.mainnet)
    (items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)) : Prop where
  /-- The window starts at an epoch of at most `2^40`. -/
  early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40
  /-- The supply is at most 53 million ETH, and the validators are at most 2.7 million.

  Both count the pending deposits, and the effective balances sum to at most 70.7 million ETH. -/
  bounded : RunBounded config (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat)
    (171 * 10 ^ 15) 0 forked.state
  /-- From Gloas there are at most `2^39` builders. -/
  counted : ∀ gloas : .glamsterdam ≤ forked.fork, (forked.state.builders gloas).data.size ≤ 2 ^ 39
  /-- The index of the next withdrawal is at most `2^63`. -/
  indexed : ∀ capella : .shapella ≤ forked.fork,
    (forked.state.nextWithdrawalIndex capella).toNat ≤ 2 ^ 63
  /-- From Gloas no pending payment can reach more weight than the budget. -/
  weights : .glamsterdam ≤ forked.fork → WeightsWithin (171 * 10 ^ 15) forked
  /-- From Gloas the builders hold and receive at most 100 times 128 million ETH. -/
  ether : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas +
    (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum ≤
      builderEtherMainnetObserved
  /-- At Fulu, 171 million ETH stand for the builders that the upgrade to Gloas makes. -/
  waiting : forked.fork < .glamsterdam → 171 * 10 ^ 15 +
    (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum ≤
      builderEtherMainnetObserved
  /-- The bound on the blocks is far above the 128,512 slots of 4016 epochs. -/
  few : items.length ≤ 2 ^ 32
  /-- All blocks together deposit at most 5 million ETH and carry at most 350,000 requests. -/
  spent : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) 0 ≤
    BlockStep.pqMainnetObserved.allowance
  /-- Each block is within the window. -/
  within : ∀ signed ∈ items, signed.2.message.slot.toNat /
    Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ (getCurrentEpoch forked.state).toNat + 4015

/-- **From genesis, every slot and block of a list of valid blocks processes.**

A run from genesis with BLS checks reaches the start state, at Fulu or later.

Each block is from Gloas on, so a list from Fulu can start with the first block of Gloas.

The run takes every block up to that state as accepted, and proves the structure of the state.

After the last block, the slots of the same window process too, under conditions on them only. -/
theorem exists_ok_of_validBlocks_of_genesis {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {validateResult : Bool} {g forked : ForkedBeaconState Preset.mainnet}
    {items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    -- The start state is at Fulu or later.
    (fulu : .fusaka ≤ forked.fork)
    -- The start state and the blocks are within the bounds of one window.
    (window : WindowBounded config forked items)
    -- Before Izar an epoch end asks for the signers only below 3 million ETH of active stake.
    --
    -- From Izar it asks for 16 ETH of active stake for each orbit candidate, and 16 ETH in total.
    --
    -- The signers of the previous epoch may have at most 19,456 ETH above the active stake.
    (valid : ValidBlocksOfHistory config BlockLimits.mainnetObserved (16 * 10 ^ 9) engine
      validateResult items forked) :
    -- The blocks process one after another and reach a last state.
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls (engine signed.1) state signed.2
          validateResult
        return ⟨signed.1, after⟩) forked = .ok last ∧
      -- Each later slot of the window processes from it, under the conditions on its slots.
      ∀ slot : Slot, last.state.slot < slot →
        slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
          (getCurrentEpoch forked.state).toNat + 4015 →
        -- Only the first two epoch ends after the last block read a signer.
        --
        -- With at least 3 million ETH active, they ask nothing.
        SignersEarlyBelowFloor config .bls last (slot.toNat - last.state.slot.toNat) →
        (.pq ≤ last.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) .bls last
          (min (slot.toNat - last.state.slot.toNat) (64 - last.state.slot.toNat % 32))) →
        EnoughActiveAtEnds config .bls last (slot.toNat - last.state.slot.toNat) →
        DrawsEndOfKeys config .bls last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeInputs config .bls last (slot.toNat - last.state.slot.toNat) →
        ∃ after, processSlotsAcross config .bls last slot = .ok after := by
  obtain ⟨early, bounded, counted, indexed, weights, etherLe, waiting, few, spentLe, within⟩ :=
    window
  have member : MainnetMember config := scheduled
  have altair : .altair ≤ forked.fork := Nat.le_trans (by decide) fulu
  -- The effective balances are at most 4/3 of 53 million ETH.
  have budgeted : effectiveBalanceSum forked.state ≤ 171 * 10 ^ 15 := by
    rcases bounded.effective with le | le
    · have effective : (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat).effective =
        53 * 10 ^ 15 := rfl
      omega
    · have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
      have down : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
      have supply : (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat).supply =
        53 * 10 ^ 15 := rfl
      rw [quotient, down, supply] at le
      omega
  have holds := ChainHolds.of_genesis (step := BlockStep.pqMainnetObserved) genesis run altair
    .mainnet .mainnet (by decide) (by decide) member.withdrawable bounded budgeted
  have size := bounded.size_le
  change forked.state.validators.data.size ≤ 2700000 at size
  -- The builders hold at most `ether` Gwei, where the pending deposits stand for them at Fulu.
  obtain ⟨ether, held, more, etherLe⟩ : ∃ ether,
      (∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas ≤ ether) ∧
      (forked.fork < .glamsterdam → 171 * 10 ^ 15 ≤ ether) ∧
      ether + (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum ≤
        builderEtherMainnetObserved := by
    by_cases gloas : .glamsterdam ≤ forked.fork
    · exact ⟨_, fun _ => Nat.le_refl _, fun before => absurd gloas (Nat.not_le_of_lt before),
        etherLe gloas⟩
    · exact ⟨_, fun after => absurd after gloas, fun _ => Nat.le_refl _,
        waiting (Nat.lt_of_not_le gloas)⟩
  have anchor := AnchorRoom.of_genesis genesis run fulu (by omega) (by decide) counted held
    indexed weights
  obtain ⟨last, ran, chain⟩ := exists_scenarioChain_of_valid_pqMainnetObserved scheduled early holds
    anchor more few etherLe spentLe within (validBlocks_of_history member
      (scenarioNumbers_pqMainnetObserved early .pq) genesis run holds .start spentLe within valid)
  refine ⟨last, ran, fun slot later slotWithin signers floors enough draws izarInputs => ?_⟩
  obtain ⟨after, ok, -⟩ :=
    processSlotsAcross_exists_ok_of_chain_pqMainnetObservedScheduled_of_genesis scheduled genesis
      run altair early bounded chain spentLe later slotWithin signers floors enough draws
      izarInputs
  exact ⟨after, ok⟩

/-! ## One window after another -/

/-- After the upgrades of a slot, none is due. -/
private theorem upgradeDue_processUpgrades {before after : ForkedBeaconState Preset.mainnet}
    (ok : processUpgrades config .bls before = .ok after) : upgradeDue config after = false := by
  fun_induction processUpgrades config .bls before with
  | case1 _ _ more =>
    obtain ⟨next, -, rest⟩ := bind_ok_iff.mp ok
    exact more next rest
  | case2 _ settled =>
    cases ok
    exact Bool.eq_false_iff.mpr settled

/-- Slots extend a run, and no upgrade is due after them. -/
private theorem exists_run_advanceSlotsAcross {g : ForkedBeaconState Preset.mainnet} :
    ∀ (count : Nat) {before after : ForkedBeaconState Preset.mainnet},
      Run config .bls g before → advanceSlotsAcross config .bls count before = .ok after →
      Nonempty (Run config .bls g after) ∧ (0 < count → upgradeDue config after = false)
  | 0, _, _, run, ok => by
    cases ok
    exact ⟨⟨run⟩, fun positive => absurd positive (Nat.lt_irrefl 0)⟩
  | count + 1, _, _, run, ok => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨whole, settled⟩ := exists_run_advanceSlotsAcross count (.snoc run (.slot nextOk)) rest
    refine ⟨whole, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos count with rfl | positive
    · cases rest
      obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp nextOk
      exact upgradeDue_processUpgrades upgraded
    · exact settled positive

/-- Accepted blocks whose results are checked extend a run from genesis. -/
private theorem exists_run_of_blocks {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet} :
    ∀ {items : List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)}
      {before last : ForkedBeaconState Preset.mainnet}, Run config .bls g before →
      items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls (engine signed.1) state signed.2 true
        return ⟨signed.1, after⟩) before = .ok last → Nonempty (Run config .bls g last)
  | [], _, _, run, ok => by
    cases ok
    exact ⟨run⟩
  | ⟨fork, signed⟩ :: rest, before, last, run, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    obtain ⟨after, blockOk, same⟩ := bind_ok_iff.mp nextOk
    cases same
    obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok blockOk
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at slotsOk
    obtain ⟨_, later, slotsOk⟩ := slotsOk
    have positive := Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp later)
    obtain ⟨⟨reached⟩, settled⟩ := exists_run_advanceSlotsAcross _ run slotsOk
    exact exists_run_of_blocks (.snoc reached (.block _ signed (settled positive) applied)) restOk

/-- Each list of blocks is valid in a window that starts where the lists before it end. -/
def ValidWindows (config : Config) (engine : ∀ fork, ExecutionEngine Preset.mainnet fork) :
    List (List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork)) →
      ForkedBeaconState Preset.mainnet → Prop
  | [], _ => True
  | items :: rest, forked =>
    WindowBounded config forked items ∧
      ValidBlocksOfHistory config BlockLimits.mainnetObserved (16 * 10 ^ 9) engine true items
        forked ∧
      ∀ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls (engine signed.1) state signed.2 true
        return ⟨signed.1, after⟩) forked = .ok last → ValidWindows config engine rest last

/-- **From genesis, valid blocks are accepted in one window after another.**

So the 4015 epochs limit one window, and not the chain.

Each window must start within the bounds of `WindowBounded`, which no earlier window gives.

The registry never shrinks, so no window starts once it has more than 2.7 million entries. -/
theorem exists_ok_of_validWindows_of_genesis
    {engine : ∀ fork, ExecutionEngine Preset.mainnet fork}
    {g forked : ForkedBeaconState Preset.mainnet}
    {windows : List (List ((fork : Fork) × SignedBeaconBlock Preset.mainnet fork))}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    -- The start state is at Fulu or later.
    (fulu : .fusaka ≤ forked.fork)
    -- Each list of blocks is valid in its window.
    (valid : ValidWindows config engine windows forked) :
    -- All the blocks process one after another and reach a last state.
    ∃ last, windows.flatten.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls (engine signed.1) state signed.2 true
        return ⟨signed.1, after⟩) forked = .ok last ∧
      -- A run from genesis reaches the last state.
      Nonempty (Run config .bls g last) := by
  induction windows generalizing forked with
  | nil => exact ⟨forked, rfl, ⟨run⟩⟩
  | cons items rest ih =>
    obtain ⟨window, blocks, later⟩ := valid
    obtain ⟨middle, middleOk, -⟩ :=
      exists_ok_of_validBlocks_of_genesis scheduled genesis run fulu window blocks
    obtain ⟨reached⟩ := exists_run_of_blocks run middleOk
    have since : .fusaka ≤ middle.fork := by
      refine Nat.le_trans fulu ?_
      exact foldlM_ok_rel (fun a b : ForkedBeaconState Preset.mainnet => a.fork ≤ b.fork)
        (fun _ => Nat.le_refl _) Nat.le_trans (fun _ _ _ ok => by
          obtain ⟨_, blockOk, same⟩ := bind_ok_iff.mp ok
          cases same
          exact fork_le_of_chainSteps (stateTransitionAcross_chainSteps blockOk)) middleOk
    obtain ⟨last, lastOk, whole⟩ := ih reached since (later middle middleOk)
    refine ⟨last, ?_, whole⟩
    rw [List.flatten_cons, List.foldlM_append, middleOk]
    exact lastOk

end EthLib.Consensus
