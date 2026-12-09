module

public import EthLib.Consensus.Proofs.Transition.Totality.PendingDepositsPq
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations

/-!
# Proofs: the pending balances of an epoch succeed at every fork

From Electra the step runs the pending deposits, then the pending consolidations.

Before PQ the bounds of `processPendingBalances_total_of_beforePq` suffice.

From PQ a deposit can exit a new validator at once and book a refill.

A consolidation can raise a frozen effective balance.

So from PQ the step needs the bounds of `PendingBalancesPqInputs` as well.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- From Electra, the frozen raise keeps each effective balance within its largest one.

It writes the least of the raised balance and the largest one of the same credentials. -/
theorem capped_increaseFrozenEffectiveBalance (electra : .pectra ≤ fork)
    {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei} {s t : BeaconState preset fork}
    (computed : increaseFrozenEffectiveBalance s pq index amount = .ok t)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
    exact capped
  split at computed
  · cases computed
    exact capped
  split at computed
  · cases computed
  obtain ⟨_, rfl⟩ := setValidator_ok computed
  intro validator member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact capped validator old
  · refine UInt64.le_trans ?_ (withdrawalMaxEffectiveBalance_le_capBoundAt _)
    simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte]
    exact Std.min_le_right

/-- From Electra, the pending consolidations keep each effective balance within its largest one.

The transfers write only balances, and each frozen raise stays within the cap. -/
theorem capped_processPendingConsolidations (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    (computed : processPendingConsolidations s electra = .ok t)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i passed
  cases computed
  have kept := (passPendingConsolidations_of
    (fun a b : BeaconState preset fork => EffectiveBalancesCapped a → EffectiveBalancesCapped b)
    (fun _ holds => holds) (fun one two holds => two (one holds)) (fun _ => True)
    (fun _ _ _ lowered raised holds validator member => by
      rw [increaseBalance_validators raised, decreaseBalance_validators lowered] at member
      exact holds validator member)
    (fun _ _ raised holds => capped_increaseFrozenEffectiveBalance electra raised holds)
    (fun _ _ => trivial) passed).2 capped
  exact kept

/-- From Electra, the pending deposits with any applicator bound the churn they carry.

It is at most the churn carried before plus the cap of the churn of deposits. -/
theorem processPendingDeposits_depositBalanceToConsume_le_of {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    (after.depositBalanceToConsume electra).toNat ≤
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork := by
  obtain ⟨_, _, _, _, _, _, _, _, churnOk, availableOk, _, _, rfl, _, carriedEq⟩ :=
    processPendingDeposits_pass_writes computed
  have capped := depositChurnLimit_le_cap churnOk
  have value := (addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  simp only at carriedEq ⊢
  rw [carriedEq]
  split <;> omega

/-- The constants that the pending balances need from PQ.

Each compares preset and configuration values.

So `decide` proves it for a concrete preset and configuration, such as mainnet and minimal. -/
structure PendingBalancesPqConstants (preset : Preset) (config : Config) : Prop where
  /-- The churn quotient of consolidations is at least 2.

  So the churn of a 64-bit stake is below `2^63`. -/
  consolidation : 2 ≤ config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat
  /-- The first epoch an activation can take comes no later than the withdrawability delay. -/
  lookahead : preset.MAX_SEED_LOOKAHEAD.toNat + 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  /-- The largest PQ cap is below `2^63`, so a frozen raise fits beside the balances. -/
  raiseRoom : (capMaxAt preset .pq).toNat < 2 ^ 63
  /-- The caps are ordered, so from PQ every cap is at most the PQ one. -/
  order : CapOrder preset

/-- The mainnet preset and configuration have the PQ constants of the pending balances. -/
theorem PendingBalancesPqConstants.mainnet :
    PendingBalancesPqConstants Preset.mainnet Config.mainnet where
  consolidation := by decide
  lookahead := by decide
  raiseRoom := by decide
  order := CapOrder.mainnet

/-- The minimal preset and configuration have the PQ constants of the pending balances. -/
theorem PendingBalancesPqConstants.minimal :
    PendingBalancesPqConstants Preset.minimal Config.minimal where
  consolidation := by decide
  lookahead := by decide
  raiseRoom := by decide
  order := CapOrder.minimal

/-- The bounds that the pending balances need from PQ, beside those they need before PQ.

They are the bounds of `processPendingDepositsPq_total` that the old premises do not give.

They also hold the constants of the frozen raise. -/
structure PendingBalancesPqInputs (config : Config) (state : BeaconState preset fork) : Prop where
  /-- The constants of the preset and the configuration. -/
  constants : PendingBalancesPqConstants preset config
  /-- The balances plus the amounts in the queue are below `2^63`.

  That bounds each bid of the PQ deposits below `2^63` (#2/7508714652). -/
  funded : balanceSum state + pendingDepositSum state < 2 ^ 63
  /-- The effective balances plus the amounts in the queue fit in 64 bits. -/
  summed : effectiveBalanceSum state + pendingDepositSum state < 2 ^ 64

/-- The PQ inputs from the state fields alone.

For a concrete preset and configuration, `decide` proves the constants. -/
theorem PendingBalancesPqInputs.ofState {config : Config} {state : BeaconState preset fork}
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 63)
    (summed : effectiveBalanceSum state + pendingDepositSum state < 2 ^ 64)
    (constants : PendingBalancesPqConstants preset config :=
      -- `constructor` reads the fields of `CapOrder`, so new fields need no change here.
      by exact ⟨by decide, by decide, by decide, by constructor <;> decide⟩) :
    PendingBalancesPqInputs config state :=
  ⟨constants, funded, summed⟩

/-- At every fork, the pending deposits and then the pending consolidations succeed under bounds.

The bounds are those of `processPendingBalances_total_of_beforePq`.

From PQ they also include `PendingBalancesPqInputs`.

The state after it keeps the bounds that the pending deposits keep. -/
theorem processPendingBalances_total (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- From Electra, the churn quotient of deposits must not be 0.
    (quotient : .pectra ≤ fork → (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within the cap law of its validator.
    (capped : EffectiveBalancesCapped state)
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (churned : ∀ electra : .pectra ≤ fork,
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    (inside : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From PQ, the bounds of the PQ deposits and of the frozen raise.
    (pqInputs : .pq ≤ fork → PendingBalancesPqInputs config state) :
    ∃ after, processPendingBalances config checks state = .ok after ∧
      -- The state after it keeps the registry within its limit and one balance for each validator.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧ BalancesMatch after ∧
      -- From Altair each list of scores and of flags keeps one entry for each validator.
      ParticipationMatches after ∧ InactivityScoresMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (∀ electra : .pectra ≤ fork, (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork) ∧
      -- Each effective balance stays within the cap law of its validator.
      EffectiveBalancesCapped after := by
  by_cases pq : .pq ≤ fork
  · have inputs := pqInputs pq
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    obtain ⟨deposited, depositedOk, loaded', matched', sized', scored', capped', frame,
      consolidations⟩ :=
      processPendingDepositsPq_total config checks state pq
        (by simpa only [gloas, ↓reduceIte] using quotient electra) loaded matched sized scored
        capped inputs.funded inputs.summed (churned electra) fits finalized
    -- The deposits raise the balances by at most the amounts they take from the queue.
    have sums : balanceSum deposited + pendingDepositSum deposited ≤
        balanceSum state + pendingDepositSum state := by
      have pqOk := depositedOk
      unfold processPendingDepositsAtFork at pqOk
      have total := processPendingDeposits_total_le_of balanceSum_applyPendingDeposit_le pqOk
      unfold pendingDepositSum
      simpa only [electra, ↓reduceDIte] using total
    have carried : (deposited.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork := by
      have pqOk := depositedOk
      unfold processPendingDepositsAtFork at pqOk
      exact processPendingDeposits_depositBalanceToConsume_le_of pqOk
    have epoch : getCurrentEpoch deposited = getCurrentEpoch state := by
      simp only [getCurrentEpoch, frame.toFrame.slot]
    -- The consolidations move balance inside the registry, and each frozen raise fits.
    obtain ⟨after, afterOk⟩ := processPendingConsolidations_total deposited electra matched'
      (by have := inputs.funded; omega)
      (by
        rw [consolidations]
        intro consolidation member
        have := inside electra consolidation member
        have := frame.toFrame.registryGrows
        omega)
      (by rw [epoch]; exact fits)
      (fun _ validator member => by
        refine ⟨capped' validator member, ?_⟩
        -- From PQ each bound is at most the PQ cap, below `2^63`.
        have maxLe : (capBoundAt preset fork validator).toNat ≤
            (capMaxAt preset .pq).toNat := by
          have := UInt64.le_iff_toNat_le.mp
            (capBoundAt_le_capMaxAt inputs.constants.order fork validator)
          have self : Fork.pq ≤ Fork.pq := by decide
          simpa only [capMaxAt, pq, self, ↓reduceIte] using this
        have := inputs.constants.raiseRoom
        have := inputs.funded
        omega)
    obtain ⟨registry, previous, current, scores, pending, churn, -⟩ :=
      processPendingConsolidations_fields afterOk
    have size := registry.size_eq
    have summedAfter := (processPendingConsolidations_kept afterOk).2
    refine ⟨after, by simp only [processPendingBalances, electra, ↓reduceDIte, depositedOk,
      afterOk, bind, Except.bind], ?_,
      (frame_processPendingConsolidations afterOk).balancesMatch matched', ?_, ?_, ?_, ?_,
      capped_processPendingConsolidations electra afterOk capped'⟩
    · unfold registryLoad at loaded' ⊢
      rw [size, pending]
      exact loaded'
    · intro altair
      rw [previous, current, size]
      exact sized' altair
    · intro altair
      rw [scores, size]
      exact scored' altair
    · unfold pendingDepositSum at sums ⊢
      rw [summedAfter, pending]
      exact sums
    · intro _
      rw [churn]
      exact carried
  · -- Before PQ the cap law is the cap, by `capBoundAt_of_lt_pq`.
    have before := Nat.lt_of_not_le pq
    obtain ⟨after, ok, loaded', matched', sized', scored', sums, carried, bounded⟩ :=
      processPendingBalances_total_of_beforePq config checks state before quotient loaded
        matched sized scored (fun validator member => by
          rw [← capBoundAt_of_lt_pq before]
          exact capped validator member) funded summed churned inside fits finalized
    refine ⟨after, ok, loaded', matched', sized', scored', sums, carried,
      fun validator member => ?_⟩
    rw [capBoundAt_of_lt_pq before]
    exact bounded validator member

end EthLib.Consensus
