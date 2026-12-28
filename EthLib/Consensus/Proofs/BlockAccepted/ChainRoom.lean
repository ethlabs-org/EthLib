module

public import EthLib.Consensus.Proofs.BlockAccepted.Operations
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomExits
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitScaleRun
import EthLib.Consensus.Proofs.Transition.BlockAccepted.SlashedKept
-- The proofs use the private reads of the committees after the slashings.
import all EthLib.Consensus.Proofs.BlockAccepted.Operations
-- The proofs use the private proposer read of a turn of a block.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
-- The proofs use the private frame of the steps before the attestations.
import all EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the facts of a chain give a block from Gloas room for its attestations

The conditions of a chain bound the balances of each state, with one more block.

The slashings of a block keep those bounds, up to the balances that they pay.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {fork : Base.Fork} {config : Config} {checks : SignatureChecks} {start : RunStart}
  {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
  {state : BeaconState Preset.mainnet fork}

/-- A bound, in Gwei, on the effective balances that the slashings of one block name.

Before Izar a block can name more validators, and from Izar the largest cap is higher. -/
def BlockLimits.slashingTop (limits : BlockLimits) : Nat :=
  max (limits.slashings * Preset.mainnet.largestCapAt .hegota)
    (limits.slashingsIzar * Preset.mainnet.largestCapAt .pq)

/-- At each fork the slashings of one block stay within that bound. -/
private theorem BlockLimits.slashingsAt_le_slashingTop (limits : BlockLimits) (fork : Base.Fork) :
    limits.slashingsAt fork * Preset.mainnet.largestCapAt fork ≤ limits.slashingTop := by
  by_cases izar : .izar ≤ fork
  · rw [BlockLimits.slashingsAt, ite_eq_left izar, Preset.mainnet.largestCapAt_of_izar izar,
      ← Preset.mainnet.largestCapAt_of_izar (show Fork.izar ≤ Fork.pq by decide)]
    exact Nat.le_max_right _ _
  · rw [BlockLimits.slashingsAt, ite_eq_right izar]
    refine (Nat.mul_le_mul_left _ ?_).trans (Nat.le_max_left _ _)
    revert izar
    cases fork <;> decide

/-- A bound on the balances, the slashed balances and the carried churns after some slashings. -/
def attestationBudget (config : Config) (start : RunStart) (step : BlockStep)
    (limits : BlockLimits) (budget epochs : Nat) : Nat :=
  2 * budget + limits.deposits +
    2 * (start.slashed + step.slashed +
      limits.slashingTop) +
    (start.depositChurn + epochs * depositChurnBound config) +
    max start.exitChurn (exitChurnBound Preset.mainnet config budget)

/-- The larger of each balance and its effective balance sum to at most both sums together. -/
private theorem stakeSum_le_add (state : BeaconState Preset.mainnet fork) :
    stakeSum state ≤ effectiveBalanceSum state + balanceSum state := by
  unfold stakeSum effectiveBalanceSum balanceSum
  generalize state.validators.data.toList = validators
  generalize state.balances.data.toList = balances
  induction validators generalizing balances with
  | nil => simp
  | cons one rest ih =>
    cases balances with
    | nil => simp
    | cons balance others =>
      have := ih others
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      omega

/-- On mainnet the bound on a base reward at the largest cap of Izar is 16 579 846 144 Gwei. -/
theorem baseRewardCeilingAt_pq_mainnet :
    Preset.mainnet.baseRewardCeilingAt .pq = 16579846144 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.baseRewardCeilingAt, Preset.baseRewardCeiling, root]
  decide

/-- **A state of a chain has room for the attestations of one more block**, after its slashings. -/
theorem ChainHolds.attestationRoom (gloas : .glamsterdam ≤ fork) {scale : Nat}
    {engine : ExecutionEngine Preset.mainnet fork} {block : BeaconBlock Preset.mainnet fork}
    {first : BeaconState Preset.mainnet fork}
    (conditions : ChainConditions Preset.mainnet config start step budget epochs lastEpoch)
    -- The epochs of the chain end no later than the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ Preset.mainnet.chainBlocks epochs)
    -- The epoch of the state is at most the last epoch of the chain.
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (bounded : BlockBounded limits block.body)
    -- From PQ the registry bounds the scaling of the rewards of the orbit.
    (few : state.validators.data.size < 2 ^ 26)
    -- From PQ the registry holds at most scale times the orbit size.
    (seats : .pq ≤ fork → state.validators.data.size ≤ scale * config.ORBIT_SIZE.toNat)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config start step limits budget epochs +
      attesterCap Preset.mainnet fork *
        (64 * (Preset.mainnet.baseRewardCeilingAt fork * max 1 scale)) / 448 +
      attesterCap Preset.mainnet fork *
        (64 * (Preset.mainnet.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64)
    -- From Izar each effective balance is at most the maximum that its validator stores.
    (stored : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance)
    (paid : PaymentRoom state)
    (turned : SlashingTurn config checks engine state block
      block.body.attesterSlashings.data.size first) :
    -- The state after the slashings has room for the attestations of the block.
    AttestationRoom (attestationBudget config start step limits budget epochs)
      (start.scores + config.INACTIVITY_SCORE_BIAS.toNat * epochs) scale
      (attesterCap Preset.mainnet fork) first := by
  have le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have runBounded := holds.bounded
  have effectiveLe := runBounded.effective_le baseRun le
  have funded := holds.supply_le_budget conditions raised within
  have pectra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- The slashings change the supply and the slashed balances within the limits of the block.
  obtain ⟨size, effective, slashedLe⟩ := slashingTurn_slashed_le holds.shaped.capped turned
  have supplied := slashingTurn_supply_le turned
  have names := (Nat.mul_le_mul_right (Preset.mainnet.largestCapAt fork) bounded.slashings).trans
    (limits.slashingsAt_le_slashingTop fork)
  rw [List.take_of_length_le (by simp)] at slashedLe
  unfold blockSlashingCount at names
  have deposits := bounded.deposits
  have sum := effectiveBalanceSum_eq_of_effectiveKept size effective
  have share := Nat.div_le_self (slashedBalanceSum first - slashedBalanceSum state)
    (parameters Preset.mainnet fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  have slashedBase : slashedBalanceSum state ≤ start.slashed + step.slashed := runBounded.slashed
  -- The churn carried for exits stays below its bound.
  obtain ⟨_, -, -, -, queues⟩ := slashingTurn_exits turned
    (UInt64.pos_iff_ne_zero.mpr baseRun.positive.increment) baseRun.minimum baseRun.maximum
    (by decide) baseRun.withdrawable
    (ceiling := (start.afterChain step blocks
      ((getCurrentEpoch state).toNat - startEpoch)).ceilingAt Preset.mainnet budget
      ((getCurrentEpoch state).toNat - startEpoch) + 1)
    (by have := baseRun.first_le_ceilingAt fits holds.started; omega)
    (fun validator member set => (runBounded.exits validator member set).trans (Nat.le_succ _))
    (fun electra => ⟨runBounded.queue electra,
      (runBounded.consolidations electra).trans (Nat.le_succ _)⟩)
    (Nat.le_refl (balanceSum state))
  have exitCarry := (queues pectra).2
  have exitBefore : (state.exitBalanceToConsume pectra).toNat ≤
      max start.exitChurn (exitChurnBound Preset.mainnet config budget) :=
    runBounded.exitChurn pectra
  have exitCeiling : exitChurnCeiling config first ≤
      exitChurnBound Preset.mainnet config budget := by
    unfold exitChurnCeiling exitChurnBound
    omega
  have exitLe := exitCarry.trans (max_le exitBefore (exitCeiling.trans (le_max_right _ _)))
  have depositBefore : (state.depositBalanceToConsume pectra).toNat ≤ start.depositChurn +
      ((getCurrentEpoch state).toNat - startEpoch) * depositChurnBound config :=
    runBounded.depositChurn pectra
  have depositSteps := Nat.mul_le_mul_right (depositChurnBound config) le
  -- The proposer of the slot is that of the block.
  have turnedCopy := turned
  obtain ⟨input, proposed, started, proposedOk, slashedOk⟩ := turned
  rw [← Array.foldlM_toList] at proposedOk
  rw [List.take_of_length_le (by simp)] at slashedOk
  have votes := beforeVotes_attestationsStart started proposedOk slashedOk
  obtain ⟨frame, sets, -, -⟩ := committeeReads_slashed conditions.run.apart started proposedOk
    slashedOk (epoch := getCurrentEpoch state) (.inr rfl)
  have kept := blockKept_slashed started proposedOk slashedOk
  have matched := frame.balancesMatch holds.invariant.balancesMatch
  obtain ⟨proposer, proposerInside⟩ :=
    slashingTurn_proposer conditions.run.apart turnedCopy matched
  have maxima := (storedMaxima_slashed started proposedOk slashedOk holds.shaped.storedBound
    stored).1
  have capped := effectiveBalance_capped_slashed .mainnet started proposedOk slashedOk
    holds.shaped.capped holds.shaped.storedBound stored
  have current : getCurrentEpoch first = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have previous : getPreviousEpoch first = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have wellFormed := holds.sets.of_kept conditions.run.ring.seedRoom sets frame.registryGrows
    (UInt64.le_of_eq current.symm) (votes.step.2.2)
  have sizes := holds.orbitSizes.kept sets frame.registryGrows
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have tripled := baseRun.tripled
  have stake := stakeSum_le_add first
  have attesters := stakeEffectiveSum_le (state := first) (getCurrentEpoch first)
  have slotRoom := baseRun.slotRoom
  have slotLt : state.slot.toNat < ((getCurrentEpoch state).toNat + 1) *
      Preset.mainnet.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  have slotLe := Nat.mul_le_mul_right Preset.mainnet.SLOTS_PER_EPOCH.toNat
    (show (getCurrentEpoch state).toNat + 1 ≤
      lastEpoch + Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 2 by omega)
  have registry : first.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [size]
    exact (RunBounded.size_le runBounded).trans baseRun.load.1
  refine ⟨baseRun.roots, by decide, by rw [frame.slot]; omega, by decide, by decide, by decide,
    fun pq => by
      have cap := Preset.mainnet.largestCapAt_of_izar (Nat.le_trans (by decide) pq)
      rw [Preset.baseRewardCeilingAt, cap,
        ← Preset.mainnet.largestCapAt_of_izar (show Fork.izar ≤ Fork.pq by decide)]
      change Preset.mainnet.baseRewardCeilingAt .pq * _ < _
      rw [baseRewardCeilingAt_pq_mainnet]
      decide,
    ⟨registry, matched, capped, ?_, ?_, fun altair score member => ?_, fun electra => ⟨?_, ?_⟩⟩,
    maxima, wellFormed.inRange, wellFormed.active, fun pq => ?_, fun pq => ?_,
    fun pq => sizes.orbitScaleFitAt _ _ (by rw [size]; exact few) (by rw [size]; exact seats pq),
    fun pq => sizes.orbitScaleFitAt _ _ (by rw [size]; exact few) (by rw [size]; exact seats pq),
    participationMatches_slashed holds.shaped started proposedOk slashedOk, fun _ => ?_,
    paymentRoom_slashed paid started proposedOk slashedOk,
    ⟨_, proposer, by rw [← matched]; exact proposerInside⟩, rewards⟩
  · unfold attestationBudget
    omega
  · unfold attestationBudget
    omega
  · -- Each score is the one at its position before the block, or zero.
    obtain ⟨position, found⟩ := Array.mem_iff_getElem?.mp member
    have grows := Nat.mul_le_mul_left config.INACTIVITY_SCORE_BIAS.toNat le
    rcases kept.scores altair position with same | zero
    · rw [same] at found
      have before : score.toNat ≤ start.scores + config.INACTIVITY_SCORE_BIAS.toNat *
          ((getCurrentEpoch state).toNat - startEpoch) :=
        runBounded.scores altair score (Array.mem_of_getElem? found)
      omega
    · cases found.symm.trans zero
      exact Nat.zero_le _
  · rw [kept.depositCarry]
    unfold attestationBudget
    omega
  · unfold attestationBudget
    omega
  · rw [current, sets.getAttestingSet_eq]
    exact holds.ring.held_current pq
  · rw [previous, sets.getAttestingSet_eq]
    exact holds.ring.held_previous pq
  · unfold BaseRewardRoom
    omega

/-- **Before Izar a state of a chain is within the budget of the attestations of a block.** -/
theorem ChainHolds.withinBudget (early : fork < .izar)
    (conditions : ChainConditions Preset.mainnet config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (raised : blocks + 1 ≤ Preset.mainnet.chainBlocks epochs)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) :
    WithinBudget (attestationBudget config start step limits budget epochs)
      (start.scores + config.INACTIVITY_SCORE_BIAS.toNat * epochs) state := by
  have le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have bounded := holds.bounded
  have effectiveLe := bounded.effective_le baseRun le
  have funded := holds.supply_le_budget conditions raised within
  have stake := stakeSum_le_add state
  have slashed : slashedBalanceSum state ≤ start.slashed + step.slashed := bounded.slashed
  refine ⟨(RunBounded.size_le bounded).trans baseRun.load.1, holds.invariant.balancesMatch,
    fun v member => capBoundAt_of_lt_izar early v ▸ holds.shaped.capped v member, ?_, ?_,
    fun altair score member => ?_, fun electra => ⟨?_, ?_⟩⟩
  · unfold attestationBudget
    omega
  · unfold attestationBudget
    omega
  · have grows := Nat.mul_le_mul_left config.INACTIVITY_SCORE_BIAS.toNat le
    have before : score.toNat ≤ start.scores + config.INACTIVITY_SCORE_BIAS.toNat *
        ((getCurrentEpoch state).toNat - startEpoch) := bounded.scores altair score member
    omega
  · have before : (state.depositBalanceToConsume electra).toNat ≤ start.depositChurn +
        ((getCurrentEpoch state).toNat - startEpoch) * depositChurnBound config :=
      bounded.depositChurn electra
    have steps := Nat.mul_le_mul_right (depositChurnBound config) le
    unfold attestationBudget
    omega
  · have before : (state.exitBalanceToConsume electra).toNat ≤
        max start.exitChurn (exitChurnBound Preset.mainnet config budget) :=
      bounded.exitChurn electra
    unfold attestationBudget
    omega

/-- The scale of the rewards of the orbit in a block of a fork, which only PQ reads. -/
def blockScale (fork : Base.Fork) (scale : Nat) : Nat := if .pq ≤ fork then scale else 1

/-- The rewards of one block of a fork fit 64 bits, on top of the balances of a chain. -/
structure BlockRewardsFit (config : Config) (start : RunStart) (step : BlockStep)
    (limits : BlockLimits) (budget epochs scale : Nat) (fork : Base.Fork) : Prop where
  /-- The rewards of the attestations fit. -/
  votes : attestationBudget config start step limits budget epochs +
    attesterCap Preset.mainnet fork *
      (64 * (Preset.mainnet.baseRewardCeilingAt fork * max 1 (blockScale fork scale))) / 448 +
    attesterCap Preset.mainnet fork *
      (64 * (Preset.mainnet.baseRewardCeilingAt fork * max 1 (blockScale fork scale))) < 2 ^ 64
  /-- Before Izar the base rewards of the whole registry fit. -/
  registry : fork < .izar → attestationBudget config start step limits budget epochs +
    (start.load + 2 * step.allowance.load) *
      (64 * Preset.mainnet.baseRewardCeilingAt fork) < 2 ^ 64
  /-- Before Izar the rewards of the sync aggregate fit above those of the attestations. -/
  aggregate : fork < .izar → attestationBudget config start step limits budget epochs +
    attesterCap Preset.mainnet fork *
      (64 * (Preset.mainnet.baseRewardCeilingAt fork * max 1 (blockScale fork scale))) / 448 +
    2 ^ 59 ≤ 2 ^ 64

end EthLib.Consensus
