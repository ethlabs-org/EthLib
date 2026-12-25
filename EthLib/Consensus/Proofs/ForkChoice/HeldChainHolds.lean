module

public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
public import EthLib.Consensus.Proofs.Transition.Totality.DepositBudget
import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# Proofs: the states that a store holds keep the facts of a chain, from PQ too

A run is a chain of blocks, then a run of slots, at every fork.

`Run.chainReaches` reads it so before PQ only.

From PQ each block and each epoch end needs two more inputs.

They are the open inputs of the PQ supply bound, and the orbit's charge of each block.

With them, a run from a state that keeps the facts of a chain ends in a state that keeps them.

Each state that a reachable store holds is the end of a run from the anchor state.

So it keeps the facts of a chain when the anchor state does and its runs meet the inputs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The inputs of a run from PQ -/

/-- At the end of an epoch from PQ, the open inputs of the PQ supply bound hold. -/
def PqSupplyOpenAtEnd (config : Config) (checks : SignatureChecks) (budget extra : Nat)
    (forked : ForkedBeaconState preset) : Prop :=
  (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot forked.state = .ok cached → .pq ≤ forked.fork →
      PqEpochSupplyOpenAt config checks budget extra cached

/-- Each slot of the run that ends an epoch from PQ meets the open inputs of the PQ supply bound.
-/
def Run.PqSupplyOpenAtEnds (budget extra : Nat) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, @Run.snoc _ _ _ _ m _ run (.slot _) =>
    run.PqSupplyOpenAtEnds budget extra ∧ PqSupplyOpenAtEnd config checks budget extra m
  | _, .snoc run (.block ..) => run.PqSupplyOpenAtEnds budget extra

/-- Appending two runs whose epoch ends meet the open inputs gives such a run. -/
theorem Run.pqSupplyOpenAtEnds_append {budget extra : Nat} {x m : ForkedBeaconState preset}
    (pre : Run config checks x m) (opened : pre.PqSupplyOpenAtEnds budget extra) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks m y),
      tail.PqSupplyOpenAtEnds budget extra → (pre.append tail).PqSupplyOpenAtEnds budget extra
  | _, .nil, _ => opened
  | _, .snoc tail (.slot _), tailOpened =>
    ⟨Run.pqSupplyOpenAtEnds_append pre opened tail tailOpened.1, tailOpened.2⟩
  | _, .snoc tail (.block ..), tailOpened =>
    Run.pqSupplyOpenAtEnds_append pre opened tail tailOpened

/-- A run of slots is a run whose epoch ends meet the open inputs that the slots meet. -/
theorem exists_run_of_advanceSlotsAcross_open {budget extra : Nat} :
    ∀ (count : Nat) {x y : ForkedBeaconState preset},
      advanceSlotsAcross config checks count x = .ok y →
      PqEpochSupplyOpen config checks budget extra x count →
      ∃ run : Run config checks x y, run.PqSupplyOpenAtEnds budget extra
  | 0, x, y, computed, _ => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨.nil, trivial⟩
  | count + 1, x, y, computed, opened => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨middle, middleOk, rest⟩ := computed
    -- The first slot reads the open inputs at the state it starts from.
    have first : PqSupplyOpenAtEnd config checks budget extra x :=
      fun boundary cached cachedOk pq => opened 0 (Nat.succ_pos _) x rfl boundary cached cachedOk pq
    -- The other slots read them one step later.
    have later : PqEpochSupplyOpen config checks budget extra middle count :=
      fun steps below reached reachedOk => opened (steps + 1) (by omega) reached (by
        simp only [advanceSlotsAcross, bind_ok_iff]
        exact ⟨middle, middleOk, reachedOk⟩)
    obtain ⟨tail, tailOpened⟩ := exists_run_of_advanceSlotsAcross_open count rest later
    have head : (Run.nil.snoc (.slot middleOk) :
        Run config checks x middle).PqSupplyOpenAtEnds budget extra := ⟨trivial, first⟩
    exact ⟨_, Run.pqSupplyOpenAtEnds_append _ head tail tailOpened⟩

/-- From PQ, the orbit's charge before and after a block step is within `orbit`.

A slot step asks nothing. -/
def Step.PqCharged (orbit : Nat) {m l : ForkedBeaconState preset} (step : Step config checks m l) :
    Prop :=
  match step with
  | .slot _ => True
  | .block .. => .pq ≤ l.fork →
    orbitFlagBound preset config m.state ≤ orbit ∧ orbitFlagBound preset config l.state ≤ orbit

/-- From PQ, the orbit's charge before and after each block of the run is within `orbit`. -/
def Run.PqBlocksCharged (orbit : Nat) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc run step => run.PqBlocksCharged orbit ∧ step.PqCharged orbit

/-- From Izar, the slashings of a block step name no validator with a key derived from a BLS key.

Nobody can sign for a derived key.

The condition reads the state before the block, and a slot step asks nothing. -/
def Step.SlashesUnderived {m l : ForkedBeaconState preset} (step : Step config checks m l) :
    Prop :=
  match step with
  | .slot _ => True
  | .block (before := before) _ signed _ _ =>
    EthLib.Consensus.SlashesUnderived before signed.message.body

/-- From Izar, the slashings of each block of the run name no validator with a derived key. -/
def Run.SlashesUnderived {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc run step => run.SlashesUnderived ∧ step.SlashesUnderived

/-- A run from a state at PQ or later asks nothing of the signers: each of its states is from PQ.
-/
theorem Run.signersAtEnds_of_pq {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    {y : ForkedBeaconState preset} (run : Run config checks x y) : run.SignersAtEnds := by
  intro _ _ step member
  cases step with
  | slot _ =>
    intro _ _ _ early
    obtain ⟨pre, -, -⟩ := run.contains_split _ member
    exact absurd (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (Nat.not_le_of_lt early)
  | block => trivial

/-! ## A run as a chain of blocks, at every fork -/

/-- A run is a chain of blocks, then a run of slots, at every fork.

The run starts at a consensus fork, at the slot of its latest block header.

Each block body is within the limits.

Before PQ, the signers hold at most the active balance at epoch ends.

From PQ, each epoch end meets the open inputs of the supply bound.

From PQ, each block's orbit charge is within `orbit`.

From Izar, no slashing names a validator with a derived key. -/
theorem Run.chainReaches_of_inputs {limits : BlockLimits} {budget orbit epochOrbit : Nat}
    {x : ForkedBeaconState preset}
    -- The fork of `x` is a consensus fork.
    (consensus : x.fork.consensus = x.fork)
    -- The state `x` is at the slot of its latest block header.
    (fresh : x.state.latestBlockHeader.slot = x.state.slot) :
    -- Take a run from `x` to any state `y`.
    ∀ {y : ForkedBeaconState preset} (run : Run config checks x y),
      -- Its blocks are within the limits, and its epoch ends meet the conditions of their fork.
      run.BlocksBounded limits → run.SignersAtEnds → run.PqSupplyOpenAtEnds budget epochOrbit →
      -- From PQ, the orbit's charge before and after each block is within `orbit`.
      run.PqBlocksCharged orbit →
      -- From Izar, no slashing names a validator with a derived key.
      run.SlashesUnderived →
      -- Then `x` reaches a state `u` by `count` blocks, which spend what the run spends.
      ∃ count u k, ChainReaches config checks limits budget orbit epochOrbit x count
          run.spent u ∧
        -- The state `u` is at the slot of its latest block header.
        u.state.latestBlockHeader.slot = u.state.slot ∧
        -- The state `y` is `k` slots after `u`.
        advanceSlotsAcross config checks k u = .ok y ∧
        -- At the epoch ends of those slots before PQ, the signers hold at most the active balance.
        EthLib.Consensus.SignersAtEnds config checks u k ∧
        -- At the epoch ends of those slots from PQ, the inputs of the supply bound hold.
        PqEpochSupplyOpen config checks budget epochOrbit u k := by
  intro y run
  induction run with
  | nil =>
    intro _ _ _ _ _
    exact ⟨0, x, 0, .start, fresh, rfl, fun _ below => absurd below (Nat.not_lt_zero _),
      fun _ below => absurd below (Nat.not_lt_zero _)⟩
  | @snoc m _ run step ih =>
    intro bounded signers opened charged underived
    have ⟨boundedBefore, blockBounded⟩ := Run.blocksBounded_snoc.mp bounded
    have ⟨signersBefore, signersHere⟩ := Run.signersAtEnds_snoc.mp signers
    cases step with
    | slot ok =>
      obtain ⟨count, u, k, reach, header, adv, sig, sup⟩ :=
        ih boundedBefore signersBefore opened.1 charged.1 underived.1
      refine ⟨count, u, k + 1, reach, header, advanceSlotsAcross_succ_of_ok k adv ok, ?_, ?_⟩
      · intro steps below r rOk
        rcases Nat.lt_succ_iff_lt_or_eq.mp below with lt | rfl
        · exact sig steps lt r rOk
        · obtain rfl := Except.ok.inj (adv.symm.trans rOk)
          exact signersHere
      · intro steps below r rOk
        rcases Nat.lt_succ_iff_lt_or_eq.mp below with lt | rfl
        · exact sup steps lt r rOk
        · obtain rfl := Except.ok.inj (adv.symm.trans rOk)
          exact opened.2
    | @block fork before after engine signed due okBlock =>
      obtain ⟨count, u, k, reach, header, adv, sig, sup⟩ :=
        ih boundedBefore signersBefore opened charged.1 underived.1
      obtain ⟨blockRun, afterEq⟩ := applySignedBlock_steps okBlock
      obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot blockRun.processedOk
      cases k with
      | zero =>
        -- A block right after the last block, with no slot between them, is not newer.
        simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at adv
        subst adv
        rw [header, ← atSlot] at newer
        exact absurd newer (UInt64.lt_irrefl _)
      | succ k =>
        have slotEq := advanceSlotsAcross_slot (k + 1) adv
        have consensusBefore := run.consensus consensus
        have diff : signed.message.slot.toNat - u.state.slot.toNat = k + 1 := by
          rw [atSlot]
          simp only at slotEq
          omega
        have lt : u.state.slot < signed.message.slot := by
          rw [UInt64.lt_iff_toNat_lt]
          omega
        -- The slots before the block and the block are one transition from the chain state.
        have computed :
            stateTransitionAcross config checks engine u signed true = .ok after := by
          simp only [stateTransitionAcross, processSlotsAcross, ensure, lt, diff, adv,
            bind, Except.bind, ↓reduceIte]
          simp only at consensusBefore
          simp only [consensusBefore, and_self, ↓reduceDIte]
          exact okBlock
        -- The slots before the block reach the state that the block step starts from.
        have charge : PqBlockCharge config checks orbit u signed after := fun pq =>
          ⟨fun advanced advancedOk => by
            rw [diff, adv, Except.ok.injEq, ForkedBeaconState.mk.injEq] at advancedOk
            obtain rfl := eq_of_heq advancedOk.2
            exact (charged.2 pq).1, (charged.2 pq).2⟩
        have clean : BlockSlashesUnderived config checks u signed := fun _ advanced advancedOk => by
          rw [diff, adv, Except.ok.injEq, ForkedBeaconState.mk.injEq] at advancedOk
          obtain rfl := eq_of_heq advancedOk.2
          exact underived.2
        refine ⟨count + 1, ⟨_, after⟩, 0, ?_, headerSlot_of_applySignedBlock okBlock, rfl,
          fun _ below => absurd below (Nat.not_lt_zero _),
          fun _ below => absurd below (Nat.not_lt_zero _)⟩
        exact ChainReaches.block reach blockBounded (by rw [diff]; exact sig)
          (by rw [diff]; exact sup) charge clean computed

/-! ## The facts of a chain along a run -/

/-- A run from a state that keeps the facts of a chain ends in a state that keeps them.

This holds at every fork.

Its blocks are within the deposit budget, and it ends within the epochs of the chain.

Before PQ the signers hold at most the active balance at epoch ends.

From PQ each epoch end meets the open inputs of the supply bound at the step's epoch orbit term.

From PQ each block's orbit charge is within the step's orbit bound.

From Izar no slashing names a validator with a derived key. -/
theorem Run.chainHolds_of_inputs {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat} {x y : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : ∀ fork, fork ≤ y.fork → step.Covers preset limits start budget epochs fork)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- Only a run that reaches Izar needs the delays of the upgrade to fit.
    (delays : .izar ≤ y.fork → config.UpgradeDelayFits)
    -- From Izar the stored maximum is a whole number of increments, and the increment is small.
    (izarAligned : IzarAlignment preset y.fork)
    -- A run that crosses Izar needs Electra's largest effective balance to be at most Izar's.
    (order : x.fork < .izar → .izar ≤ y.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (consensus : x.fork.consensus = x.fork)
    (fresh : x.state.latestBlockHeader.slot = x.state.slot)
    (holds : ChainHolds config start step budget startEpoch blocks x.state)
    (run : Run config checks x y)
    (within : y.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (budgeted : run.DepositBudget limits step.allowance) (signers : run.SignersAtEnds)
    (opened : run.PqSupplyOpenAtEnds budget step.epochOrbit)
    (charged : run.PqBlocksCharged step.orbit) (underived : run.SlashesUnderived) :
    -- The chain facts hold at `y` after some more blocks, with the spending of the run moved.
    ∃ count, ChainHolds config (start.spend run.spent) (step.spend run.spent) budget
      startEpoch (blocks + count) y.state := by
  obtain ⟨count, u, k, reach, -, adv, sig, sup⟩ :=
    run.chainReaches_of_inputs (budget := budget) consensus fresh budgeted.1 signers opened charged
      underived
  have uLe : u.fork ≤ y.fork := fork_le_of_chainSteps (advanceSlotsAcross_chainSteps adv)
  have slotY := advanceSlotsAcross_slot k adv
  have holdsU := ChainHolds.of_chainReaches conditions fits
    (fun f le => covers f (Nat.le_trans le uLe)) inclusion conditions.run.withdrawable
    activationIncrement (fun pq => delays (Nat.le_trans pq uLe))
    (fun izar => izarAligned (Nat.le_trans izar uLe))
    (fun early izar => order early (Nat.le_trans izar uLe)) holds reach budgeted.2
    ((Nat.div_le_div_right (by omega)).trans within) (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨count, ChainHolds.of_advanceSlotsAcross (conditions.spend budgeted.2) fits k holdsU
    (by rw [← slotY]; exact within) sig sup delays izarAligned
    (fun early => order (Nat.lt_of_le_of_lt (fork_le_of_chainReaches reach) early)) adv⟩

/-! ## The states that a store holds -/

/-- A state that a reachable store holds keeps the facts of a chain, at every fork.

The anchor state keeps them, is at a consensus fork, and is at the slot of its latest block header.

Every run from the anchor state to the held state meets the inputs of `Run.chainHolds_of_inputs`.

The held state is within the epochs of the chain.

The chain then spends at most the allowance, and its start and step are spent by that much. -/
theorem Store.Reachable.chainHolds_of_blockState {fork : Fork}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Every block of the store was imported with the signature checks of the runs.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- No upgrade is due at any held slot, so the in-fork transition of the store is a run of steps.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : ∀ f, f ≤ fork → step.Covers preset limits start budget epochs f)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (delays : .izar ≤ fork → config.UpgradeDelayFits)
    (params : IzarAlignment preset fork)
    (consensus : fork.consensus = fork)
    (fresh : anchorState.latestBlockHeader.slot = anchorState.slot)
    (holds : ChainHolds config start step budget startEpoch blocks anchorState)
    {root : Root} {state : BeaconState preset fork}
    (held : store.blockStates[root]? = some state)
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- An assumption on the store's chain: every run from the anchor state meets the inputs.
    (inputs : ∀ run : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      run.DepositBudget limits step.allowance ∧ run.SignersAtEnds ∧
        run.PqSupplyOpenAtEnds budget step.epochOrbit ∧ run.PqBlocksCharged step.orbit ∧
        run.SlashesUnderived) :
    ∃ spent count, spent ≤ step.allowance ∧
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch (blocks + count)
        state := by
  obtain ⟨run⟩ := reachable.nonempty_run_of_blockState imported early held
  obtain ⟨budgeted, signers, opened, charged, underived⟩ := inputs run
  obtain ⟨count, chain⟩ := run.chainHolds_of_inputs conditions fits covers inclusion
    activationIncrement delays params
    (fun early izar => by exact absurd izar (Nat.not_le_of_lt early))
    consensus fresh holds within budgeted signers opened charged
    underived
  exact ⟨run.spent, count, budgeted.2, chain⟩

/-- On mainnet, a state that a reachable PQ store holds keeps the facts of a PQ chain.

The chain starts at an epoch up to `2^40` and lasts 1894 epochs.

From PQ the runs ask nothing of the signers, so the inputs leave them out.

PQ is a consensus fork with no next fork, so no upgrade is due at any held slot.

The other premises are those of `Store.Reachable.chainHolds_of_blockState`. -/
theorem Store.Reachable.chainHolds_of_blockState_pqMainnet {fork : Fork} (pq : .pq ≤ fork)
    -- The anchor state, the anchor block and the store are on mainnet at a fork from Izar.
    {anchorState : BeaconState Preset.mainnet fork}
    {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable Config.mainnet anchorState anchorBlock store)
    -- Each known block of the store has its state, computed with the checks `checks`.
    (imported : store.BlockStatesFromParents Config.mainnet (· = checks) anchorState anchorBlock)
    -- The chain starts at an epoch up to `2^40`.
    {startEpoch blocks : Nat} (earlyEpoch : startEpoch ≤ 2 ^ 40)
    -- The anchor's latest block header is at its own slot.
    (fresh : anchorState.latestBlockHeader.slot = anchorState.slot)
    -- The anchor state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.pqMainnet (2 ^ 57)
      startEpoch blocks anchorState)
    {root : Root} {state : BeaconState Preset.mainnet fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state)
    -- The state is at most 1894 epochs past the start of the chain.
    (within : state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894)
    -- Each run from the anchor to `state` is within the deposit budget.
    (inputs : ∀ run : Run Config.mainnet checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      run.DepositBudget BlockLimits.mainnet BlockStep.pqMainnet.allowance ∧
        -- It meets the supply bound's open inputs, charges its blocks and slashes no derived key.
        run.PqSupplyOpenAtEnds (2 ^ 57) BlockStep.pqMainnet.epochOrbit ∧
        run.PqBlocksCharged BlockStep.pqMainnet.orbit ∧ run.SlashesUnderived) :
    -- Some `spent` is within the allowance of a block step.
    ∃ spent count, spent ≤ BlockStep.pqMainnet.allowance ∧
      -- The state keeps the facts of the chain, after `spent` is spent and `count` more blocks.
      ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
        (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch (blocks + count) state := by
  -- PQ is the last fork.
  obtain rfl : fork = .pq := by
    cases fork <;> first | rfl | exact absurd pq (by decide)
  exact reachable.chainHolds_of_blockState imported
    (fun next member => by simp [Config.nextConsensusFork] at member)
    (chainConditions_pqMainnet earlyEpoch) (Nat.le_refl _)
    (fun f _ => blockStep_covers_pqMainnet startEpoch f) (by decide) (by decide)
    (fun _ => Config.upgradeDelayFits_mainnet) (fun _ => ⟨by decide, by decide⟩) rfl fresh holds
    held within fun run =>
      ⟨(inputs run).1, Run.signersAtEnds_of_pq (Nat.le_refl _) run, (inputs run).2⟩

end EthLib.Consensus
