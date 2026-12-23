module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
public import EthLib.Consensus.Proofs.DirectSafety.KeySplit

/-!
# A lower bound on an accountable key's withdrawable epoch at PQ

A validator cannot withdraw for `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs after an active epoch.

So each accountable vote bounds its position's withdrawable epoch (pq-orbit-swarm task 481).

That is a bound on the withdrawable epoch, not a guarantee that a slashing is included.

A slashing also needs the validator unslashed, at an epoch strictly before its withdrawable epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A validator active in an epoch cannot withdraw until the delay after it.**

Take a run from genesis and a validator of its end that is active in epoch `e` there.

Its exit is after `e`, and its withdrawable epoch is the delay after its exit, or the far future.

From PQ, `fell` excludes an exit at the fork epoch, by its value alone. -/
theorem withdrawable_of_active {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (fits : config.UpgradeDelayFits)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : y.state.validators.data[i]? = some v) {e : Epoch}
    (active : isActiveValidator v e = true)
    (fell : .izar ≤ y.fork → v.exitEpoch ≠ config.IZAR_FORK_EPOCH) :
    e.toNat + 1 + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ v.withdrawableEpoch.toNat ∨
      v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  obtain ⟨activated, unexited⟩ := active
  have exitAfter := UInt64.lt_iff_toNat_lt.mp unexited
  -- An exit before an activation, or an activation at the far future, leaves no active epoch.
  have entered : ¬ v.exitEpoch < v.activationEpoch := fun before =>
    UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le before (UInt64.le_trans activated
      (UInt64.le_of_lt unexited)))
  have farTop := v.exitEpoch.toNat_lt
  have farVal : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · -- With no exit set, the validator is unslashed, and it has no withdrawable epoch either.
    cases flag : v.slashed
    · rcases run.withdrawable_eq_exit_delay genesis fits i v found flag with
        ⟨-, never⟩ | equal | ⟨pq, unqueued⟩
      · exact .inr never
      · have := v.withdrawableEpoch.toNat_lt
        rw [far, farVal] at equal
        omega
      · rcases unqueued with activationFar | atFork | before
        · exact absurd (activationFar ▸ far ▸ (UInt64.lt_of_le_of_lt activated unexited))
            (UInt64.lt_irrefl _)
        · exact absurd atFork (fell pq)
        · exact absurd before.1 entered
    · exact absurd far (run_slashed_exit_assigned run genesis caps delay i v found flag)
  · rcases run.exit_withdrawable_delay genesis fits i v found far with waits | ⟨pq, unqueued⟩
    · exact .inl (by omega)
    · rcases unqueued with activationFar | atFork | before
      · -- An activation at the far future is after every exit that is not the far future.
        have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans activated (UInt64.le_of_lt unexited))
        rw [activationFar, farVal] at this
        exact absurd (UInt64.toNat_inj.mp (by rw [farVal]; omega)) far
      · exact absurd atFork (fell pq)
      · exact absurd before.1 entered


/-- A vote's position cannot withdraw before the delay after its target, at a run's end.

The position cast the run's vote for `d` under `key`.

The exception is an exit at the Izar fork epoch, by its value, whatever set it. -/
def VoteHeldToDelay {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (key : BLSPubkey) (d : AttestationData) : Prop :=
  ∃ (i : Nat) (w : Validator), run.AcceptedAt i key d ∧ y.state.validators.data[i]? = some w ∧
    (w.exitEpoch = config.IZAR_FORK_EPOCH ∨
      d.target.epoch.toNat + 1 + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        w.withdrawableEpoch.toNat ∨ w.withdrawableEpoch = FAR_FUTURE_EPOCH)

/-- The position in `VoteHeldToDelay` cast the vote: without an accepted vote it fails. -/
example {g y : ForkedBeaconState preset} (run : Run config checks g y) {key : BLSPubkey}
    {d : AttestationData} (none : ¬ run.Accepted key d) : ¬ VoteHeldToDelay run key d :=
  fun ⟨_, _, cast, _⟩ => none (Run.accepted_of_acceptedAt cast)

/-- **A position that cast an accepted vote cannot withdraw until the delay after its target.**

Take a run from genesis and a vote for the data `d` under `key` that one of its blocks accepted.

The bound is `d.target.epoch + 1 + MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, or the far future.

It holds at the end of the run for the voting position, unless its exit is the Izar fork epoch. -/
theorem withdrawable_of_accepted (window : RingWindow preset) (caps : CapOrder preset)
    (fits : config.UpgradeDelayFits)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {g y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g y) {key : BLSPubkey} {d : AttestationData}
    (accepted : run.Accepted key d) : VoteHeldToDelay run key d := by
  obtain ⟨x0, y0, step, member, i, v, vote, found, keyEq⟩ := accepted
  have cast : run.AcceptedAt i.toNat key d := ⟨x0, y0, step, member, i, v, rfl, vote, found, keyEq⟩
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  cases step with
  | slot ok => simp [Step.votes] at vote
  | @block fork before after engine signed due applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    obtain ⟨attestation, included, dataEq, indices, indicesOk, iMem⟩ := vote
    obtain ⟨-, -, -, -, -, -, -, recent, slotEpoch, -⟩ :=
      processBlock_attestation_checked apart blockRun.processedOk included
    -- The attesting sets are well formed at the state before the block.
    have early : g.fork < .pq := by rw [genesis.phase0]; decide
    have sets := Run.attestingSetsWellFormed window.seedRoom pre (.of_lt early _)
    have activeBefore := isActiveAt_of_getAttestingIndices indicesOk iMem sets.inRange sets.active
    simp only at dataEq
    rw [← slotEpoch, ← dataEq] at activeBefore
    -- The target is at most the current epoch, so activity there is fixed by the state.
    have targetLe : d.target.epoch ≤ activityFixedEpoch before := by
      refine UInt64.le_trans ?_ (getCurrentEpoch_le_activityFixedEpoch before)
      rw [dataEq]
      rcases recent with previous | current
      · rw [previous]
        exact UInt64.le_iff_toNat_le.mpr (by rw [getPreviousEpoch_toNat]; omega)
      · exact UInt64.le_of_eq current
    -- The rest of the run keeps that activity, or lowers the exit to the Izar fork epoch.
    have kept := ((Run.nil.snoc (Step.block engine signed due applied)).append post).activeKeptTo
    rcases kept d.target.epoch targetLe i.toNat with same | ⟨-, -, later, laterFound, laterExit⟩
    · rw [← same] at activeBefore
      obtain ⟨w, foundY, activeW⟩ := isActiveAt_eq_true_iff.mp activeBefore
      refine ⟨i.toNat, w, cast, foundY, ?_⟩
      by_cases atFork : w.exitEpoch = config.IZAR_FORK_EPOCH
      · exact .inl atFork
      · exact .inr (withdrawable_of_active run genesis caps fits delay foundY activeW
          (fun _ => atFork))
    · exact ⟨i.toNat, later, cast, laterFound, .inl laterExit⟩

/-- **Each accountable key's votes bound their positions' withdrawable epochs.**

An accountable key has two accepted votes that a slashing punishes, or slashing evidence in a tail.

Each vote's position cannot withdraw before its target, one epoch and the withdrawal delay.

That holds at the end of the run that accepted the vote.

The exception is an exit at the Izar fork epoch, by its value: the upgrade's exit, or a queued one.
-/
theorem accountable_slashable_after_vote (window : RingWindow preset) (caps : CapOrder preset)
    (fits : config.UpgradeDelayFits)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {g x a b : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) :
    ∀ k ∈ accountableKeys shared left right,
      (∃ d₁ d₂, isSlashableAttestationData d₁ d₂ = true ∧
        (VoteHeldToDelay (shared.append left) k d₁ ∨
          VoteHeldToDelay (shared.append right) k d₁) ∧
        (VoteHeldToDelay (shared.append left) k d₂ ∨
          VoteHeldToDelay (shared.append right) k d₂)) ∨
      left.SlashingEvidence k ∨ right.SlashingEvidence k := by
  classical
  intro k member
  have held : ∀ {y : ForkedBeaconState preset} (run : Run config checks g y) {d : AttestationData},
      run.Accepted k d → VoteHeldToDelay run k d := fun run _ accepted =>
    withdrawable_of_accepted window caps fits delay apart genesis run accepted
  rcases (Finset.mem_filter.mp member).2 with ⟨d₁, d₂, one, two, slashable⟩ | evidence | evidence
  · refine .inl ⟨d₁, d₂, slashable, ?_, ?_⟩
    · rcases one with onLeft | onRight
      · exact .inl (held _ onLeft)
      · exact .inr (held _ onRight)
    · rcases two with onLeft | onRight
      · exact .inl (held _ onLeft)
      · exact .inr (held _ onRight)
  · exact .inr (.inl evidence)
  · exact .inr (.inr evidence)


/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The room for the tail balance charges over the churn epochs, at that ring.**

The direct reading keeps 23.33% accountable while its weighted observed terms fit a room.

The room is `3 · C / 10` less the fixed charges, which `2 · maxTailBalanceCharges` must fit.

It is about 3,368,139 ETH at W = 860 and 1,615,051 ETH at W = 967.

The last two facts are the ones on that core, with the churns of the full ring. -/
theorem fullPeriodRoom_mainnet :
    10 * (3368139 * 10 ^ 9) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1 < 10 * (3368140 * 10 ^ 9) ∧
      10 * (1615051 * 10 ^ 9) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2 < 10 * (1615052 * 10 ^ 9) ∧
      3 * capCoreMainnet ≤ 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1 ∧
      3 * capCoreMainnet ≤ 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2 := by
  decide

end EthLib.Consensus.DirectSafety
