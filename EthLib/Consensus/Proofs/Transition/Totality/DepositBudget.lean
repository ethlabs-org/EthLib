module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: a run within a deposit budget keeps the effective balances within the budget

The specification does not cap the Gwei of the deposits that the blocks of a run bring in.

So the deposit budget of a run is an assumption on its blocks, not a protocol rule.

Each block body stays within limits, and the blocks together spend at most an allowance.

Before PQ, such a run from a state where the facts of a chain hold keeps them.

The sum of the effective balances then stays within the budget of the chain.

The run is read as a chain of blocks, each with the slots before it, then the last slots.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The deposit budget of a run -/

/-- What the blocks of a run spend: their deposits in Gwei and their load. -/
def Run.blockSpent {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ChainSpend
  | _, .nil => 0
  | _, .snoc run (.slot _) => run.blockSpent
  | _, .snoc run (.block _ signed _ _) => run.blockSpent + blockSpend signed.message.body

/-- Each block body of a run is within the limits. -/
def Run.BlocksBounded (limits : BlockLimits) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc run (.slot _) => run.BlocksBounded limits
  | _, .snoc run (.block _ signed _ _) =>
    run.BlocksBounded limits ∧ BlockBounded limits signed.message.body

/-- The deposit budget of a run: each block body is within the limits.

What the blocks spend together is within the allowance. -/
def Run.DepositBudget {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (limits : BlockLimits) (allowance : ChainSpend) : Prop :=
  run.BlocksBounded limits ∧ run.blockSpent ≤ allowance

/-! ## The signers at the end of each epoch -/

/-- At the end of an epoch before PQ, the signers hold at most the active balance. -/
def SignersAtEnd (forked : ForkedBeaconState preset) : Prop :=
  (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
      SignersWithinActive cached

/-- Each slot of the run that ends an epoch before PQ has its signers within the active balance. -/
def Run.SignersAtEnds {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, @Run.snoc _ _ _ _ m _ run (.slot _) => run.SignersAtEnds ∧ SignersAtEnd m
  | _, .snoc run (.block ..) => run.SignersAtEnds

/-! ## A run as a chain of blocks -/

/-- Each state that a prefix of a run of slots to a state before PQ reaches is before PQ. -/
private theorem fork_lt_pq_of_prefix {u r y : ForkedBeaconState preset} {steps count : Nat}
    (below : steps ≤ count) (reached : advanceSlotsAcross config checks steps u = .ok r)
    (whole : advanceSlotsAcross config checks count u = .ok y) (early : y.fork < .pq) :
    r.fork < .pq :=
  Nat.lt_of_le_of_lt (fork_le_of_chainSteps (advanceSlotsAcross_prefix below reached whole)) early

/-- Before PQ, a run is a chain of blocks, then a run of slots.

The run starts at a consensus fork, at the slot of its latest block header.

Each block body is within the limits; the signers hold at most the active balance at epoch ends. -/
theorem Run.chainReaches {limits : BlockLimits} {budget : Nat} {x : ForkedBeaconState preset}
    (consensus : x.fork.consensus = x.fork)
    (fresh : x.state.latestBlockHeader.slot = x.state.slot) :
    ∀ {y : ForkedBeaconState preset} (run : Run config checks x y), y.fork < .pq →
      run.BlocksBounded limits → run.SignersAtEnds →
      ∃ count u k, ChainReaches config checks limits budget 0 0 x count run.blockSpent u ∧
        u.state.latestBlockHeader.slot = u.state.slot ∧
        advanceSlotsAcross config checks k u = .ok y ∧
        EthLib.Consensus.SignersAtEnds config checks u k := by
  intro y run
  induction run with
  | nil =>
    intro _ _ _
    exact ⟨0, x, 0, .start, fresh, rfl, fun _ below => absurd below (Nat.not_lt_zero _)⟩
  | @snoc m _ run step ih =>
    intro early bounded signers
    cases step with
    | slot ok =>
      have mEarly : m.fork < .pq :=
        Nat.lt_of_le_of_lt (fork_le_of_chainSteps (.single (ChainStep.slot ok))) early
      obtain ⟨count, u, k, reach, header, adv, sig⟩ := ih mEarly bounded signers.1
      refine ⟨count, u, k + 1, reach, header, advanceSlotsAcross_succ_of_ok k adv ok, ?_⟩
      intro steps below r rOk
      rcases Nat.lt_succ_iff_lt_or_eq.mp below with lt | rfl
      · exact sig steps lt r rOk
      · obtain rfl := Except.ok.inj (adv.symm.trans rOk)
        exact signers.2
    | @block fork before after engine signed due okBlock =>
      obtain ⟨count, u, k, reach, header, adv, sig⟩ := ih early bounded.1 signers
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
        refine ⟨count + 1, ⟨_, after⟩, 0, ?_, headerSlot_of_applySignedBlock okBlock, rfl,
          fun _ below => absurd below (Nat.not_lt_zero _)⟩
        exact ChainReaches.block reach bounded.2 (by rw [diff]; exact sig)
          (fun steps below r rOk _ _ _ pq => absurd pq (Nat.not_le_of_lt
            (fork_lt_pq_of_prefix (by omega) rOk adv early)))
          (fun pq => absurd pq (Nat.not_le_of_lt early)) computed

/-! ## The effective balances within the budget -/

/-- Before PQ, a run within its deposit budget keeps the effective balances within the budget.

A run that reaches Izar needs the delays of the upgrade to Izar to fit.

The run starts from a chain state at a consensus fork, at the slot of its latest block header.

It ends within the epochs of the chain. -/
theorem Run.effectiveBalanceSum_le_of_depositBudget {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch : Nat}
    {x y : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : ∀ fork, fork ≤ y.fork → step.Covers preset limits start budget epochs fork)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (consensus : x.fork.consensus = x.fork)
    (fresh : x.state.latestBlockHeader.slot = x.state.slot)
    (holds : ChainHolds config start step budget startEpoch 0 x.state)
    (run : Run config checks x y) (early : y.fork < .pq)
    -- A run that reaches Izar makes the upgrade to Izar, which needs the delays to fit.
    (delays : .izar ≤ y.fork → config.UpgradeDelayFits)
    (within : y.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (budgeted : run.DepositBudget limits step.allowance)
    (signers : run.SignersAtEnds) :
    effectiveBalanceSum y.state ≤ budget := by
  obtain ⟨count, u, k, reach, -, adv, sig⟩ :=
    run.chainReaches (budget := budget) consensus fresh early budgeted.1 signers
  have uLe : u.fork ≤ y.fork := fork_le_of_chainSteps (advanceSlotsAcross_chainSteps adv)
  -- The run ends at a consensus fork, and Izar is not one, so it ends before Izar.
  have beforeIzar : y.fork < .izar := by
    have atConsensus := run.consensus consensus
    have below : ∀ f : Fork, f.consensus = f → f < .pq → f < .izar := by
      intro f; cases f <;> decide
    exact below _ atConsensus early
  have uBefore : u.fork < .izar := Nat.lt_of_le_of_lt uLe beforeIzar
  have slotY := advanceSlotsAcross_slot k adv
  have holdsU := ChainHolds.of_chainReaches conditions fits
    (fun f le => covers f (Nat.le_trans le uLe)) inclusion conditions.run.withdrawable
    activationIncrement (fun izar => delays (Nat.le_trans izar uLe))
    (fun izar => absurd izar (Nat.not_le_of_lt uBefore))
    (fun _ izar => absurd izar (Nat.not_le_of_lt uBefore)) holds reach budgeted.2
    ((Nat.div_le_div_right (by omega)).trans within)
    (Nat.zero_le _) (Nat.zero_le _)
  have spent := conditions.spend budgeted.2
  have holdsY := ChainHolds.of_advanceSlotsAcross spent fits k holdsU
    (by rw [← slotY]; exact within) sig
    (fun steps below r rOk _ _ _ pq => absurd pq (Nat.not_le_of_lt
      (fork_lt_pq_of_prefix below.le rOk adv early)))
    delays (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
    (fun _ izar => absurd izar (Nat.not_le_of_lt beforeIzar)) adv
  have counted : (getCurrentEpoch y.state).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat]
    exact within
  exact holdsY.bounded.effective_le (holdsY.run spent counted) (by omega)

/-- A state before PQ that a run within its deposit budget reaches.

From Izar on, the delays of the upgrade to Izar fit.

The run starts from a chain state at a consensus fork, at the slot of its latest block header.

It ends within the epochs of the chain. -/
def ReachedWithinDepositBudget (config : Config) (budget : Nat) {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  ∃ (checks : SignatureChecks) (start : RunStart) (step : BlockStep) (limits : BlockLimits)
    (epochs lastEpoch startEpoch : Nat) (x : ForkedBeaconState preset)
    (run : Run config checks x ⟨fork, state⟩),
    ChainConditions preset config start step budget epochs lastEpoch ∧
    startEpoch + epochs ≤ lastEpoch ∧
    (∀ f, f ≤ fork → step.Covers preset limits start budget epochs f) ∧
    x.fork.consensus = x.fork ∧ x.state.latestBlockHeader.slot = x.state.slot ∧
    ChainHolds config start step budget startEpoch 0 x.state ∧
    fork < .pq ∧ (.izar ≤ fork → config.UpgradeDelayFits) ∧
    state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
    run.DepositBudget limits step.allowance ∧ run.SignersAtEnds

/-- A state reached within the deposit budget has its effective balances within the budget. -/
theorem ReachedWithinDepositBudget.effective_le {budget : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (reached : ReachedWithinDepositBudget config budget state) :
    effectiveBalanceSum state ≤ budget := by
  obtain ⟨checks, start, step, limits, epochs, lastEpoch, startEpoch, x, run, conditions, fits,
    covers, consensus, fresh, holds, early, delays, within, budgeted, signers⟩ := reached
  exact run.effectiveBalanceSum_le_of_depositBudget conditions fits covers inclusion
    activationIncrement consensus fresh holds early delays within budgeted signers

end EthLib.Consensus
