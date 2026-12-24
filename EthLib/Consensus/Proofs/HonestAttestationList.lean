module

public import EthLib.Consensus.Proofs.HonestAttestations
public import EthLib.Consensus.Proofs.HonestSlotAggregate
public import EthLib.Consensus.Proofs.HonestBlockAttestationStep
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept

/-!
# Proofs: the attestation steps accept a list of honest attestations, and flag honest members

From Altair, the attestation steps of a block accept a list of honest attestations.

From Electra the same holds for a list of honest aggregates, each covering one slot.

From PQ it holds for the groups that the honest collector emits, each read on the same state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {state : BeaconState preset fork}

/-- Writing one entry of a list raises a sum read in step with it by at most a bound.

The new term at that entry must be at most the old term plus that bound. -/
private theorem sum_zipWith_set_le {α β : Type} (f : α → β → Nat) (value : β) (raise : Nat) :
    ∀ (first : List α) (second : List β) (index : Nat),
      (∀ a (inside : index < second.length), f a value ≤ f a second[index] + raise) →
      (first.zipWith f (second.set index value)).sum ≤ (first.zipWith f second).sum + raise
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: _, _ :: _, 0, bounded => by
    have := bounded a (by simp)
    simp only [List.set_cons_zero, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_zero] at this ⊢
    omega
  | _ :: first, _ :: second, index + 1, bounded => by
    have := sum_zipWith_set_le f value raise first second index fun a inside =>
      bounded a (by simpa using inside)
    simp only [List.set_cons_succ, List.zipWith_cons_cons, List.sum_cons]
    omega

/-- Raising one balance raises the stake sum by at most the raise. -/
private theorem stakeSum_increaseBalance_le {after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    stakeSum after ≤ stakeSum state + delta.toNat := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  unfold stakeSum
  simp only [BeaconState.putBalance, Array.toList_set]
  refine sum_zipWith_set_le _ _ _ _ _ _ fun validator _ => ?_
  rw [Uint64.toNat_add_of_lt fits]
  simp only [Array.getElem_toList]
  omega

/-- Writing flags and then raising one balance keeps the bounds, with the raise added. -/
private theorem withinBudget_raise {budget scoreBound raised : Nat}
    {after : BeaconState preset fork} {current : Bool} {updated : EpochParticipation preset fork}
    {proposer : ValidatorIndex} {reward : Gwei} (holds : WithinBudget budget scoreBound state)
    (computed : increaseBalance (setEpochParticipation state current updated) proposer reward =
      .ok after)
    (enough : budget + reward.toNat ≤ raised) :
    WithinBudget raised scoreBound after := by
  obtain ⟨inside, -, written⟩ := increaseBalance_eq_ok_iff.mp computed
  have summed := stakeSum_increaseBalance_le computed
  have sameStake : stakeSum (setEpochParticipation state current updated) = stakeSum state := by
    cases current <;> rfl
  have samePending : pendingDepositSum after = pendingDepositSum state := by
    subst written
    cases current <;> rfl
  have sameSlashed : slashedBalanceSum after = slashedBalanceSum state := by
    subst written
    cases current <;> rfl
  have funded := holds.funded
  have slashed := holds.slashed
  have matched : BalancesMatch state := holds.matched
  subst written
  cases current <;>
  · refine ⟨holds.within, ?_, holds.capped, by omega, by omega, holds.scored, fun electra =>
      ⟨Nat.le_trans (holds.carried electra).1 (by omega),
        Nat.le_trans (holds.carried electra).2 (by omega)⟩⟩
    simpa [BalancesMatch, BeaconState.putBalance, setEpochParticipation] using matched

/-- A state that differs from another only in balances, flags and pending payments. -/
private def Shaped (state other : BeaconState preset fork) : Prop :=
  ∃ balances previous current payments, other = { state with
    balances := balances, previousEpochParticipation := previous,
    currentEpochParticipation := current, builderPendingPayments := payments }

/-- A state differs from itself in nothing. -/
private theorem Shaped.refl (state : BeaconState preset fork) : Shaped state state :=
  ⟨state.balances, state.previousEpochParticipation, state.currentEpochParticipation,
    state.builderPendingPayments, rfl⟩

/-- A shaped state has the registry of the first. -/
private theorem Shaped.validators {other : BeaconState preset fork} (shaped : Shaped state other) :
    other.validators = state.validators := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  rfl

/-- Writing flags, raising one balance, then writing payments changes only those fields. -/
private theorem shaped_raise {other raised after : BeaconState preset fork} {current : Bool}
    {updated : EpochParticipation preset fork} {proposer : ValidatorIndex} {reward : Gwei}
    (shaped : Shaped state other)
    (computed : increaseBalance (setEpochParticipation other current updated) proposer reward =
      .ok raised)
    (written : after = { raised with builderPendingPayments := after.builderPendingPayments }) :
    Shaped state after := by
  obtain ⟨balances, previous, current', payments, rfl⟩ := shaped
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  rw [written]
  cases current
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- A shaped state reads the attesting sets of the first, so their members stay in its registry. -/
private theorem Shaped.inRange {other : BeaconState preset fork} (shaped : Shaped state other)
    (inRange : AttestingSetsInRange state) : AttestingSetsInRange other := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact inRange

/-- A shaped state holds the attesting set of its current epoch when the first does. -/
private theorem Shaped.held {other : BeaconState preset fork} (shaped : Shaped state other)
    (held : AttestingSetHeld state (getCurrentEpoch state)) :
    AttestingSetHeld other (getCurrentEpoch other) := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact held

/-- A shaped state keeps the attesting sets of the first, so their members stay active. -/
private theorem Shaped.active {other : BeaconState preset fork} (shaped : Shaped state other)
    (activeSets : AttestingSetsActive state) : AttestingSetsActive other := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact activeSets

/-- Writing flags of the size of the registry and raising one balance keeps the sizes of flags. -/
private theorem participationMatches_raise {after : BeaconState preset fork} {current : Bool}
    {updated : EpochParticipation preset fork} {proposer : ValidatorIndex} {reward : Gwei}
    (participation : ParticipationMatches state)
    (sized : updated.data.size = state.validators.data.size)
    (computed : increaseBalance (setEpochParticipation state current updated) proposer reward =
      .ok after) :
    ParticipationMatches after := by
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  intro altair
  obtain ⟨previous, current'⟩ := participation altair
  cases current
  · exact ⟨sized, current'⟩
  · exact ⟨previous, sized⟩

/-- The bounds of a budget do not read the pending payments. -/
private theorem withinBudget_withPayments {budget scoreBound : Nat}
    (holds : WithinBudget budget scoreBound state)
    (payments : Since .glamsterdam fork (BuilderPendingPayments preset)) :
    WithinBudget budget scoreBound { state with builderPendingPayments := payments } :=
  ⟨holds.within, holds.matched, holds.capped, holds.funded, holds.slashed, holds.scored,
    holds.carried⟩

/-- A constant summed over a list is its length times the constant. -/
private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- A shaped state reads the orbit facts of the first: its attesting sets and slot are the same. -/
private theorem Shaped.orbit {other : BeaconState preset fork} (shaped : Shaped state other)
    {scale : Nat}
    (orbit : ∀ pq : .pq ≤ fork,
      (∃ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set) ∧
      OrbitScaleFitAt state pq (getPreviousEpoch state) scale ∧
      OrbitScaleFitAt state pq (getCurrentEpoch state) scale ∧
      preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64) :
    ∀ pq : .pq ≤ fork,
      (∃ set, getAttestingSet other pq (getPreviousEpoch other) = .ok set) ∧
      OrbitScaleFitAt other pq (getPreviousEpoch other) scale ∧
      OrbitScaleFitAt other pq (getCurrentEpoch other) scale ∧
      preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64 := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact orbit

/-- The attesters of an attestation are distinct validators of the registry, so at most its size.

Before PQ this needs nothing; from PQ the attesting sets must name registry positions. -/
private theorem length_attesters_le_size (inRange : AttestingSetsInRange state)
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (attestersOk : getAttestingIndices state attestation = .ok attesters) :
    attesters.length ≤ state.validators.data.size :=
  length_le_of_toNat_nodup (getAttestingIndices_nodup attestersOk) fun _ member =>
    lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)

/-- From Altair an attestation step writes flags and raises one balance.

The proposer reward divides by 448, that is `(64 - 8) * 64 / 8`, for the proposer weight 8 of 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights.

Each attester earns at most `B = baseRewardCeiling` before PQ.

From PQ it earns at most `max B (B * C / K) ≤ B * max 1 scale`.

There `OrbitScaleFitAt` bounds the orbit scaling of the target set. -/
private theorem processAttestation_raise {budget scoreBound weight scale : Nat}
    {checks : SignatureChecks}
    -- The state `after`, attestation `attestation` and parent slot `parentSlot`.
    {after : BeaconState preset fork} {attestation : Attestation preset fork} {parentSlot : Slot}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The attesting sets name validators, and the set of the current epoch is held.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state))
    -- The members of each attesting set are active.
    (activeSets : AttestingSetsActive state)
    -- The lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From PQ the previous set is held, and both recent sets meet the orbit scaling.
    --
    -- From PQ `B * 2^26` fits, so `get_attester_base_reward` multiplies `B * C` without overflow.
    (orbit : ∀ pq : .pq ≤ fork,
      (∃ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set) ∧
      OrbitScaleFitAt state pq (getPreviousEpoch state) scale ∧
      OrbitScaleFitAt state pq (getCurrentEpoch state) scale ∧
      preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64)
    -- The attestation has at most `weight` attesters.
    (counted : ∀ attesters, getAttestingIndices state attestation = .ok attesters →
      attesters.length ≤ weight)
    -- The budget plus 64 scaled reward bounds per attester fits in 64 bits.
    (room : budget + weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64)
    -- The attestation step takes the state to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- Writing the flags `updated` of one epoch, then raising one balance, gives `raised`.
    ∃ current updated proposer reward raised,
      increaseBalance (setEpochParticipation state current updated) proposer reward = .ok raised ∧
      -- The state after is `raised`, but for the pending payments it writes from Gloas.
      after = { raised with builderPendingPayments := after.builderPendingPayments } ∧
      -- The flags written have one entry for each validator.
      updated.data.size = state.validators.data.size ∧
      -- The raise is at most one reward share, 64 scaled reward bounds per attester over 448.
      reward.toNat ≤ weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448 := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  -- The attesters are validators of the registry.
  have inside : ∀ attester ∈ run.attesters, attester.toNat < state.validators.data.size :=
    fun _ member => lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices run.attestersOk member)
  have counts := counted run.attesters run.attestersOk
  -- The successful base total includes at least the floored active balance.
  obtain ⟨other, otherOk, low, -⟩ := getTotalActiveBalance_exists_ok holds.within
    (Nat.lt_of_le_of_lt holds.effectiveBalanceSum_le (by omega)) inRange held
  have baseLow := UInt64.le_iff_toNat_le.mpr
    ((UInt64.le_iff_toNat_le.mp low).trans (le_getBaseRewardTotal activeSets otherOk run.totalOk))
  -- Each attester earns at most `B * max 1 scale`.
  have rewards : ∀ attester ∈ run.attesters, ∃ base,
      attesterRewardAt state run.total attester attestation.data.target.epoch = .ok base ∧
        base.toNat ≤ preset.baseRewardCeilingAt fork * max 1 scale := by
    intro attester member
    -- An attester exists, so the weight is positive and the ceiling fits.
    have one : 0 < weight := Nat.lt_of_lt_of_le (List.length_pos_of_mem member) counts
    have widened :
        preset.baseRewardCeilingAt fork ≤ preset.baseRewardCeilingAt fork * max 1 scale :=
      Nat.le_mul_of_pos_right _ (by omega)
    have fits : preset.baseRewardCeilingAt fork < 2 ^ 64 := by
      have : preset.baseRewardCeilingAt fork * max 1 scale ≤
          weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) :=
        (Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_mul_of_pos_left _ one)
      omega
    obtain ⟨base, based, baseLe⟩ := getBaseReward_exists_le altair holds storedBound increment
      scaled fits
      baseLow attester (inside attester member)
    by_cases pq : .pq ≤ fork
    · -- From PQ the reward is at most `max B (B * C / K)` for the target set.
      obtain ⟨⟨previousSet, previousRead⟩, previousFit, currentFit, wide⟩ := orbit pq
      obtain ⟨set, read, fit⟩ : ∃ set,
          getAttestingSet state pq attestation.data.target.epoch = .ok set ∧
          OrbitScaleFitAt state pq attestation.data.target.epoch scale := by
        rcases run.recentOk with same | same <;> rw [same]
        · exact ⟨previousSet, previousRead, previousFit⟩
        · obtain ⟨set, read⟩ := held pq
          exact ⟨set, read, currentFit⟩
      obtain ⟨reward, rewardOk, rewardLe⟩ := attesterRewardAt_le pq read based baseLe
        (fun _ => fit.product_lt read wide)
      exact ⟨reward, rewardOk, rewardLe.trans (fit.ceiling_le read _)⟩
    · -- Before PQ the reward is the base reward.
      rw [attesterRewardAt_of_lt_pq (Nat.lt_of_not_le pq)]
      exact ⟨base, based, baseLe.trans widened⟩
  have grown := Nat.mul_le_mul_right (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) counts
  obtain ⟨previousSize, currentSize⟩ := participation altair
  have sized : (if (attestation.data.target.epoch == getCurrentEpoch state) = true then
      state.currentEpochParticipation altair
    else state.previousEpochParticipation altair).data.size = state.validators.data.size := by
    split <;> assumption
  obtain ⟨updated', numerator', folded', numeratorLe⟩ :=
    foldlM_addAttesterFlags_exists_ok (earned := run.earned) run.attesters _ 0 rewards sized
      inside
      (by simp only [UInt64.toNat_zero]; omega)
  rw [run.foldedOk, Except.ok.injEq, Prod.mk.injEq] at folded'
  obtain ⟨rfl, rfl⟩ := folded'
  refine ⟨_, run.updated, run.proposer, _, run.raised, run.raisedOk, run.result_writes, ?_, ?_⟩
  · exact (foldlM_addAttesterFlags_zero run.foldedOk).1.trans sized
  · -- The reward is the numerator over 448, and the numerator is at most the bound.
    have denominator : ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
        PROPOSER_WEIGHT).toNat = 448 := by decide
    rw [UInt64.toNat_div, denominator]
    exact Nat.div_le_div_right (by simp only [UInt64.toNat_zero] at numeratorLe; omega)

/-- One attestation step of a list, from Altair, spends one reward share of the budget.

The share is `weight * 64 * (B * max 1 scale) / 448`, for a bound `weight` on its attesters.

The proposer reward divides by 448, that is `(64 - 8) * 64 / 8`, for the proposer weight 8 of 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem processAttestation_budgetStep {budget scoreBound spent weight scale : Nat}
    -- The checks `checks`, parent slot `parentSlot` and attestation `attestation`.
    {checks : SignatureChecks} {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The states `first` and `middle`, and the fork is Altair or later.
    {first middle : BeaconState preset fork} (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state before the step has the registry of `state`.
    (validators : first.validators = state.validators)
    -- It is within the budget plus `spent`.
    (holds : WithinBudget (budget + spent) scoreBound first)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The attesting sets name validators, and the set of the current epoch is held.
    (inRange : AttestingSetsInRange first) (held : AttestingSetHeld first (getCurrentEpoch first))
    -- The members of each attesting set are active.
    (activeSets : AttestingSetsActive first)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches first)
    -- From PQ the previous set is held, and both recent sets meet the orbit scaling.
    --
    -- The product `B * 2^26` also fits.
    (orbit : ∀ pq : .pq ≤ fork,
      (∃ set, getAttestingSet first pq (getPreviousEpoch first) = .ok set) ∧
      OrbitScaleFitAt first pq (getPreviousEpoch first) scale ∧
      OrbitScaleFitAt first pq (getCurrentEpoch first) scale ∧
      preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64)
    -- The attestation has at most `weight` attesters.
    (counted : ∀ attesters, getAttestingIndices first attestation = .ok attesters →
      attesters.length ≤ weight)
    -- The budget, `spent` and the share before its division fit in 64 bits.
    (room : budget + spent +
      weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64)
    -- The attestation step takes the state before to `middle`.
    (processed : processAttestation config checks first parentSlot attestation = .ok middle) :
    -- The state after keeps the registry.
    middle.validators = state.validators ∧
      -- It is within the budget plus one more share.
      WithinBudget (budget + (spent +
        weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448)) scoreBound middle ∧
      -- Its lists of flags have one entry for each validator.
      ParticipationMatches middle ∧
      -- If `first` differs from `state` only in balances, flags and payments, so does `middle`.
      (Shaped state first → Shaped state middle) ∧
        -- The state after differs from `first` only in those fields.
        Shaped first middle := by
  -- The step writes flags and pays the proposer one share at most, then writes only payments.
  obtain ⟨written, updated, payee, reward, raised, raisedOk, final, sized, rewardLe⟩ :=
    processAttestation_raise altair increment scaled holds
      (fun izar v member => storedBound izar v (by rw [← validators]; exact member))
      inRange held activeSets participation
      orbit counted room processed
  have raisedValidators : raised.validators = state.validators := by
    obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
    cases written <;> exact validators
  have raisedHolds := withinBudget_raise holds raisedOk
    (raised := budget +
      (spent + weight * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448))
    (by omega)
  have raisedParticipation := participationMatches_raise participation sized raisedOk
  refine ⟨?_, ?_, ?_, fun shaped => shaped_raise shaped raisedOk final,
    shaped_raise (Shaped.refl first) raisedOk final⟩
  · rw [final]
    exact raisedValidators
  · rw [final]
    exact withinBudget_withPayments raisedHolds _
  · rw [final]
    exact raisedParticipation

/-- The attestation steps from a state that differs from the first in balances, flags, payments.

Each step spends its share `weight * 64 * (B * max 1 scale) / 448` of the budget. -/
private theorem foldlM_processAttestation_of_accepted_from {budget scoreBound scale : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The attesting sets name validators, and the set of the current epoch is held.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state))
    -- The members of each attesting set are active.
    (activeSets : AttestingSetsActive state)
    -- From PQ the previous set is held, and both recent sets meet the orbit scaling.
    --
    -- From PQ `B * 2^26` fits, so `get_attester_base_reward` multiplies `B * C` without overflow.
    (orbit : ∀ pq : .pq ≤ fork,
      (∃ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set) ∧
      OrbitScaleFitAt state pq (getPreviousEpoch state) scale ∧
      OrbitScaleFitAt state pq (getCurrentEpoch state) scale ∧
      preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64)
    -- An epoch has a slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Twice the number of slots of an epoch is at most `2 ^ 64`.
    (slotsFit : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The parent slot `parentSlot` and a type `ι` of items.
    {parentSlot : Slot} {ι : Type}
    -- Each item has a weight, marks some validators, and names the current or the previous epoch.
    (weight : ι → Nat) (marked : ι → ValidatorIndex → Prop) (isCurrent : ι → Bool)
    -- The items `items` and attestations `attestations`.
    {items : List ι} {attestations : List (Attestation preset fork)}
    -- Each attestation, in order with the items, passes on each state of this shape.
    (accepted : List.Forall₂ (fun item attestation =>
      -- For any `funds`, the state `first` differs from `state` only in balances, flags, payments.
      ∀ (funds : Nat) (first : BeaconState preset fork), Shaped state first →
        -- It is within `funds`, its flags match the registry, and from Gloas its payments fit.
        WithinBudget funds scoreBound first → ParticipationMatches first → PaymentRoom first →
        -- The funds leave room for the share of the item before its division.
        funds + weight item * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64 →
        -- The attestation step then succeeds.
        ∃ middle, processAttestation config .bls first parentSlot attestation = .ok middle ∧
          -- The attestation has at most the weight of its item in attesters.
          (∀ attesters, getAttestingIndices first attestation = .ok attesters →
            attesters.length ≤ weight item) ∧
          -- It flags each validator that the item marks, in the flags of its epoch.
          ∀ index, marked item index →
            TargetFlagAt (recentParticipation middle altair (isCurrent item)) index.toNat)
      items attestations)
    -- A reserve, a first state of that shape, and the part of the budget already spent.
    {reserve : Nat}
    (first : BeaconState preset fork) (spent : Nat) (shaped : Shaped state first)
    -- It is within the budget plus `spent`.
    (holds : WithinBudget (budget + spent) scoreBound first)
    -- From Altair, its two lists of flags have one entry for each validator.
    (participation : ParticipationMatches first)
    -- From Gloas, each of its payments has room.
    (paid : PaymentRoom first)
    -- The reserve is at least the share of each item before its division.
    (reserveLe : ∀ item ∈ items,
      weight item * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) ≤ reserve)
    -- The budget, `spent`, the share of each item and the reserve fit in 64 bits.
    (room : budget + spent + (items.map fun item =>
      weight item * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448).sum +
        reserve < 2 ^ 64) :
    -- The attestation steps of the list succeed from the first state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) first = .ok after ∧
      -- The state after is within the budget plus `spent` and the share of each item.
      WithinBudget (budget + spent + (items.map fun item =>
        weight item * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448).sum) scoreBound
          after ∧
      -- Its lists of flags have one entry for each validator.
      ParticipationMatches after ∧
      -- It flags each validator that an item marks, in the flags of its epoch.
      ∀ item ∈ items, ∀ index, marked item index →
        TargetFlagAt (recentParticipation after altair (isCurrent item)) index.toNat := by
  induction accepted generalizing first spent with
  | nil =>
    refine ⟨first, rfl, by simpa using holds, participation,
      fun item member => absurd member List.not_mem_nil⟩
  | @cons item attestation items attestations head tail ih =>
    simp only [List.map_cons, List.sum_cons] at room ⊢
    have headRoom : budget + spent +
        weight item * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64 := by
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (reserveLe item List.mem_cons_self) _)
        (Nat.lt_of_le_of_lt (by omega) room)
    -- The first attestation passes on the state the list starts from.
    obtain ⟨middle, processed, counted, flagged⟩ :=
      head _ first shaped holds participation paid headRoom
    -- The step spends its share of the budget, and the rest of the list runs on its state.
    obtain ⟨-, raisedHolds, raisedParticipation, raisedShape, -⟩ :=
      processAttestation_budgetStep altair increment scaled shaped.validators holds storedBound
        (shaped.inRange inRange) (shaped.held held) (shaped.active activeSets) participation
        (shaped.orbit orbit) counted headRoom processed
    obtain ⟨after, folded, kept, keptParticipation, rest⟩ := ih middle _ (raisedShape shaped)
      raisedHolds raisedParticipation
      (processAttestation_paymentRoom slots slotsFit processed paid (shaped.inRange inRange))
      (fun other member => reserveLe other (List.mem_cons_of_mem _ member)) (by omega)
    refine ⟨after, by rw [List.foldlM_cons, processed]; exact folded, ?_, keptParticipation, ?_⟩
    · simpa only [Nat.add_assoc] using kept
    intro other member index chosen
    rcases List.mem_cons.mp member with rfl | member
    · -- The first attestation flags what it marks, and the later steps keep the flags.
      exact foldlM_processAttestation_targetFlag altair _ _ folded (flagged index chosen)
    · exact rest other member index chosen

/-- From Altair, the attestation steps accept the honest attestations of committees. -/
theorem foldlM_processAttestation_honestAttestation {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The parent slot `parentSlot`, and the buffer of block roots reaches the previous epoch.
    (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas the weight of each pending payment plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- Each vote `votes` names its data and its committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The budget, a proposer reward share per vote and 64 reward bounds per validator fit 64 bits.
    (room : budget + votes.length * (state.validators.data.size *
      (64 * preset.baseRewardCeilingAt fork) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64)
    -- The target epoch of each vote is the previous or the current epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The target epoch of each vote is the epoch of the slot of its data.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- The slot of each vote is before the slot of the state.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each vote.
    (early : ∀ vote ∈ votes,
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of each vote.
    (deadline : ∀ vote ∈ votes, fork < .dencun →
      state.slot.toNat ≤ vote.1.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of the data of each vote follows the rule of its fork.
    (indexed : ∀ vote ∈ votes, if .glamsterdam ≤ fork then
        -- From Gloas the index is the payload vote, below 2.
        vote.1.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0)
        -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else vote.1.index = if .pectra ≤ fork then 0 else vote.2)
    -- The committee index of each vote is below the count of committees of a slot.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot state vote.1.target.epoch)
    -- The source of each vote is the justified checkpoint of the epoch of its target.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest validator, before Izar with the key of its secret key.
    (registered : ∀ index ∈ honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- Before Izar, the public key of `validator` is that of the secret key of that index.
        (fork < .izar → validator.pubkey = Signatures.skToPk (key index)))
    -- The secret keys of the honest members of the committee of each vote do not sum to zero.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)}
    -- In order, each attestation is the honest attestation of its vote, built from the state.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key vote.1 vote.2 = .ok attestation)
        votes attestations) :
    -- The attestation steps of the list succeed from the state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) state = .ok after ∧
      -- If the state holds the target root of a vote for its first slot, the flags below hold.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Take the committee `committee` of the vote.
        ∀ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
          -- Each honest member then holds the timely target flag of the target epoch.
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  -- From Izar no message is aggregated, so there is no vote and no attestation.
  by_cases pq : .izar ≤ fork
  · cases built with
    | nil => exact ⟨state, rfl, fun vote member => absurd member List.not_mem_nil⟩
    | cons head _ => simp [honestAttestation, pq, throw, throwThe, MonadExceptOf.throw] at head
  have before : fork < .izar := Nat.lt_of_not_le pq
  have beforePq : fork < .pq := Nat.lt_trans before (by decide)
  -- An epoch has two slots at least, and twice its slots fit in the buffer of roots.
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  -- A block runs its attestations one after the other, each on the state that the one before left.
  --
  -- Each attestation pays the proposer a reward.
  --
  -- The reward is at most one share for each validator of the registry.
  --
  -- The budget must leave room for it.
  --
  -- Each attestation passes on every state like the first, which has spent no budget.
  obtain ⟨after, folded, -, -, flagged⟩ := foldlM_processAttestation_of_accepted_from (scale := 1)
    altair increment scaled storedBound (AttestingSetsInRange.of_lt beforePq state)
    (AttestingSetHeld.of_lt beforePq state _) (AttestingSetsWellFormed.of_lt beforePq state).active
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq)) (by omega) (by omega)
    (fun _ => state.validators.data.size)
    (fun (vote : AttestationData × CommitteeIndex) index =>
      getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root ∧
      ∃ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee ∧
        index ∈ committee ∧ index ∈ honest)
    (fun vote => vote.1.target.epoch == getCurrentEpoch state)
    (((List.forall₂_and_left _ _).mpr
      ⟨fun vote member => And.intro (recent vote member) (And.intro (slotEpoch vote member)
        (And.intro (past vote member) (And.intro (early vote member)
          (And.intro (deadline vote member) (And.intro (indexed vote member) (And.intro
            (below vote member) (And.intro (source vote member) (sum vote member)))))))),
        built⟩).imp
      fun vote attestation ⟨⟨recent, slotEpoch, past, early, deadline, indexed, below, source,
        sum⟩, head⟩ funds first shaped holds participation paid room => by
      -- The committee of the vote has a value, since its honest attestation reads it.
      obtain ⟨committee, committeeOk⟩ :
          ∃ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee := by
        have read := head
        unfold honestAttestation at read
        split at read
        · -- From Izar no message is aggregated, so the vote has no honest attestation.
          cases read
        split at read
        · obtain ⟨committee, found, -⟩ := bind_ok_iff.mp read
          exact ⟨committee, mapError_ok_iff.mp found⟩
        · rename_i electra
          obtain ⟨committee, found, -⟩ := bind_ok_iff.mp read
          have notGloas : ¬.glamsterdam ≤ fork := fun gloas =>
            electra (Nat.le_trans (by decide) gloas)
          rw [ite_eq_right notGloas, ite_eq_right electra] at indexed
          rw [indexed] at found
          exact ⟨committee, mapError_ok_iff.mp found⟩
      -- An attestation changes only the flags of its attesters and the balance of the proposer.
      --
      -- So the next attestation reads the same committees, checkpoints, roots and keys.
      obtain ⟨balances, previous, current, payments, rfl⟩ := shaped
      -- Its honest attestation is the same on each such state, since it reads only those values.
      --
      -- The step reads only what the first state holds, so the honest attestation is accepted.
      obtain ⟨middle, processed, flagged⟩ := processAttestation_honestAttestation
        (state := { state with
          balances := balances, previousEpochParticipation := previous,
          currentEpochParticipation := current, builderPendingPayments := payments }) altair
        parentSlot roots gloasRoots slotRoom increment scaled holds participation paid
        (by simpa [preset.baseRewardCeilingAt_of_lt_izar before] using room) recent
        slotEpoch past early deadline
        indexed
        below committeeOk source
        (fun index signer => registered index (mem_honestSigners.mp signer).2)
        (sum committee committeeOk) proposer head
      refine ⟨middle, processed, fun _ attestersOk => by
          have le := length_attesters_le_size (AttestingSetsInRange.of_lt beforePq _) attestersOk
          exact le,
        fun index ⟨rooted, other, otherOk, inside, honestIndex⟩ => ?_⟩
      rw [committeeOk, Except.ok.injEq] at otherOk
      subst otherOk
      exact flagged rooted index inside honestIndex)
    state 0 (Shaped.refl state) (by simpa using holds) participation
    (paymentRoom_of_weight holds paymentRoom) (fun _ _ => Nat.le_refl _)
    (by simp only [sum_map_const, Nat.add_zero, max_self, Nat.mul_one]; exact room)
  -- A flag once set stays set, so each honest member of each committee ends with the target flag.
  exact ⟨after, folded, fun vote member rooted committee committeeOk index inside honestIndex =>
    flagged vote member index ⟨rooted, committee, committeeOk, inside, honestIndex⟩⟩

/-- From Electra, the attestation steps accept the honest aggregates of slots. -/
theorem foldlM_processAttestation_honestSlotAggregate {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The parent slot `parentSlot`, and the buffer of block roots reaches the previous epoch.
    (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas the weight of each pending payment plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The data `datas` of the aggregates.
    {datas : List AttestationData}
    -- The budget, a proposer reward share per data and 64 reward bounds per validator fit 64 bits.
    (room : budget + datas.length * (state.validators.data.size *
      (64 * preset.baseRewardCeilingAt fork) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The slot of each data is before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each data.
    (early : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- The index of each data follows the rule of its fork.
    (indexed : ∀ data ∈ datas, if .glamsterdam ≤ fork then
        -- From Gloas the index is the payload vote, below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0.
      else data.index = 0)
    -- The active validators times the committees of the target epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest validator, before Izar with the key of its secret key.
    (registered : ∀ index ∈ honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- Before Izar, the public key of `validator` is that of the secret key of that index.
        (fork < .izar → validator.pubkey = Signatures.skToPk (key index)))
    -- The secret keys of the honest members of the committees of each slot do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee state data.slot position.toUInt64) = .ok committees →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)}
    -- Each, in order, aggregates the committees of the slot of its data with an honest member.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config state honest key data = .ok attestation)
        datas attestations) :
    -- The attestation steps of the list succeed from the state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) state = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee index `committeeIndex` and a committee `committee`.
        ∀ committeeIndex committee,
          -- The committee index is below the count of committees of a slot.
          committeeIndex < getCommitteeCountPerSlot state data.target.epoch →
          -- The index names `committee` at the slot of the data.
          getBeaconCommittee state data.slot committeeIndex = .ok committee →
            -- Each honest member then holds the timely target flag of the target epoch.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  -- From Izar no honest aggregate is built, so there is no data and no attestation.
  by_cases pq : .izar ≤ fork
  · cases built with
    | nil => exact ⟨state, rfl, fun data member => absurd member List.not_mem_nil⟩
    | cons head _ => simp [honestSlotAggregate, pq, throw, throwThe, MonadExceptOf.throw] at head
  have before : fork < .izar := Nat.lt_of_not_le pq
  have beforePq : fork < .pq := Nat.lt_trans before (by decide)
  -- An epoch has two slots at least, and twice its slots fit in the buffer of roots.
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  -- Each aggregate passes on every state like the first, which has spent no budget.
  obtain ⟨after, folded, -, -, flagged⟩ := foldlM_processAttestation_of_accepted_from (scale := 1)
    altair increment scaled storedBound (AttestingSetsInRange.of_lt beforePq state)
    (AttestingSetHeld.of_lt beforePq state _) (AttestingSetsWellFormed.of_lt beforePq state).active
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq)) (by omega) (by omega)
    (fun _ => state.validators.data.size)
    (fun (data : AttestationData) index =>
      getBlockRoot state data.target.epoch = .ok data.target.root ∧
      ∃ committeeIndex committee,
        committeeIndex < getCommitteeCountPerSlot state data.target.epoch ∧
        getBeaconCommittee state data.slot committeeIndex = .ok committee ∧
        index ∈ committee ∧ index ∈ honest)
    (fun data => data.target.epoch == getCurrentEpoch state)
    (((List.forall₂_and_left _ _).mpr
      ⟨fun data member => And.intro (recent data member) (And.intro (slotEpoch data member)
        (And.intro (past data member) (And.intro (early data member)
          (And.intro (indexed data member) (And.intro (shuffleRoom data member)
            (And.intro (source data member) (sum data member))))))), built⟩).imp
      fun data attestation ⟨⟨recent, slotEpoch, past, early, indexed, shuffleRoom, source,
        sum⟩, head⟩ funds first shaped holds participation paid room => by
      -- The committees of the slot have values, since the aggregate reads them.
      obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra head
      rw [← slotEpoch] at committeesOk
      obtain ⟨balances, previous, current, payments, rfl⟩ := shaped
      -- The step reads only what the first state holds, so the honest aggregate is accepted.
      obtain ⟨middle, processed, flagged⟩ := processAttestation_honestSlotAggregate
        (state := { state with
          balances := balances, previousEpochParticipation := previous,
          currentEpochParticipation := current, builderPendingPayments := payments }) electra
        parentSlot roots gloasRoots slotRoom increment scaled holds participation paid
        (by simpa [preset.baseRewardCeilingAt_of_lt_izar before] using room) recent
        slotEpoch past early
        indexed
        (by rw [← slotEpoch]; exact committeesOk)
        (by rw [← slotEpoch]; exact shuffleRoom) source
        registered (sum committees committeesOk) proposer head
      refine ⟨middle, processed, fun _ attestersOk => by
          have le := length_attesters_le_size (AttestingSetsInRange.of_lt beforePq _) attestersOk
          exact le,
        fun index ⟨rooted, committeeIndex, committee, below, committeeOk, inside, honestIndex⟩ =>
          ?_⟩
      exact flagged rooted committee (mem_of_mapM_getBeaconCommittee committeesOk
        (UInt64.lt_iff_toNat_lt.mp below) committeeOk) index inside honestIndex)
    state 0 (Shaped.refl state) (by simpa using holds) participation
    (paymentRoom_of_weight holds paymentRoom) (fun _ _ => Nat.le_refl _)
    (by simp only [sum_map_const, Nat.add_zero, max_self, Nat.mul_one]; exact room)
  exact ⟨after, folded, fun data member rooted committeeIndex committee below committeeOk index
    inside honestIndex => flagged data member index
      ⟨rooted, committeeIndex, committee, below, committeeOk, inside, honestIndex⟩⟩

/-- Before PQ, from Altair, the attestation steps keep a budget that grows with each step.

From PQ the share counts the actual attesters instead; see `foldlM_processAttestation_collected`. -/
theorem foldlM_processAttestation_withinBudget {budget scoreBound : Nat}
    -- The checks `checks` and parent slot `parentSlot`, and the fork is Altair or later.
    {checks : SignatureChecks} {parentSlot : Slot} (altair : .altair ≤ fork)
    -- The fork is before PQ.
    (early : fork < .pq)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    -- For every list of attestations, and a first state after `spent` reward shares.
    ∀ {attestations : List (Attestation preset fork)} {after : BeaconState preset fork}
      {spent : Nat} {first : BeaconState preset fork},
      -- The first state has the registry of `state`.
      first.validators = state.validators →
      -- It is within the budget plus `spent` shares, a share bounding the reward of the proposer.
      WithinBudget (budget + spent * (state.validators.data.size *
        (64 * preset.baseRewardCeilingAt fork) / 448)) scoreBound first →
      -- Its lists of flags have one entry for each validator.
      ParticipationMatches first →
      -- The budget, `spent` plus one share per step and 64 reward bounds per validator fit 64 bits.
      budget + (spent + attestations.length) * (state.validators.data.size *
        (64 * preset.baseRewardCeilingAt fork) / 448) +
          state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64 →
      -- The attestation steps of the list take the first state to `after`.
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok after →
      -- The state after keeps the registry.
      after.validators = state.validators ∧
        -- It is within the budget plus one more share for each step.
        WithinBudget (budget + (spent + attestations.length) * (state.validators.data.size *
          (64 * preset.baseRewardCeilingAt fork) / 448)) scoreBound after ∧
        -- Its lists of flags keep one entry for each validator.
        ParticipationMatches after
  | [], after, spent, first, validators, holds, participation, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simpa using ⟨validators, holds, participation⟩
  | attestation :: rest, after, spent, first, validators, holds, participation, room,
      computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, processed, computed⟩ := computed
    rw [List.length_cons] at room
    have spentLe : spent *
        (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448) ≤
        (spent + (rest.length + 1)) *
          (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448) :=
      Nat.mul_le_mul_right _ (by omega)
    -- Before PQ the step reads no attesting set, and each attester earns at most a ceiling.
    obtain ⟨middleValidators, raisedHolds, raisedParticipation, -, -⟩ :=
      processAttestation_budgetStep (scale := 1) (weight := state.validators.data.size) altair
        increment scaled validators holds storedBound (AttestingSetsInRange.of_lt early first)
        (AttestingSetHeld.of_lt early first _) (AttestingSetsWellFormed.of_lt early first).active
        participation (fun pq => absurd pq (Nat.not_le_of_lt early))
        (fun _ attestersOk => by
          rw [← validators]
          exact length_attesters_le_size (AttestingSetsInRange.of_lt early first) attestersOk)
        (by simp only [max_self, Nat.mul_one]; omega) processed
    simp only [max_self, Nat.mul_one] at raisedHolds
    have shareStep : (spent + 1) *
        (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448) =
        spent * (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448) +
          state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448 :=
      Nat.succ_mul _ _
    have kept := foldlM_processAttestation_withinBudget altair early increment scaled storedBound
      (spent := spent + 1) middleValidators (by rw [shareStep]; exact raisedHolds)
      raisedParticipation
      (by rw [show spent + 1 + rest.length = spent + (rest.length + 1) by omega]; exact room)
      computed
    rw [show spent + 1 + rest.length = spent + (rest.length + 1) by omega] at kept
    exact kept

/-- The shares of a list, each rounded down, are at most the share of their sum. -/
private theorem sum_map_div_le {α : Type} (l : List α) (f : α → Nat) (k d : Nat) :
    (l.map fun a => f a * k / d).sum ≤ (l.map f).sum * k / d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact (Nat.add_le_add_left ih _).trans (Nat.div_add_div_le_add_div)

/-- From PQ, the attestation steps accept the groups that the honest collector emits.

The collector reads the state that the steps start from.

The data of each group meets the checks of the attestation step on that state.

Let both recent attesting sets meet `OrbitScaleFitAt` for `scale`.

Then each attester earns at most `B * max 1 scale`, for `B = baseRewardCeiling`.

`max 1` covers `scale = 0`, which an empty orbit allows.

The previous set must be held and `B * 2^26` must fit.

Let `S` be the total number of signers across the groups, the sum of their lengths.

The budget must leave room for a sum of two terms.

The first is the signers' shares, `S * 64 * (B * max 1 scale) / 448`.

The second is the undivided `S * 64 * (B * max 1 scale)`.

The steps then keep the budget, raised by at most those shares, and the flag sizes.

Each member of each group then holds the timely target flag, when the target root matches. -/
theorem foldlM_processAttestation_collected {budget scoreBound scale : Nat}
    {state : BeaconState preset .pq} (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (holds : WithinBudget budget scoreBound state)
    -- Each stored maximum is at most the largest one that a request can set.
    (storedBound : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The members of the attesting sets are positions of the registry.
    --
    -- They are active at the epoch of their set.
    --
    -- The sets of the current and previous epochs are held.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state))
    (activeSets : AttestingSetsActive state)
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    -- Both recent sets meet the orbit scaling for `scale`, and `B * 2^26` fits.
    (fitPrevious : OrbitScaleFitAt state (by decide) (getPreviousEpoch state) scale)
    (fitCurrent : OrbitScaleFitAt state (by decide) (getCurrentEpoch state) scale)
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    (participation : ParticipationMatches state)
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments (by decide)).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64)
    (pqRoom : BaseRewardRoom state)
    {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config .bls state singles attesterSlashings groups out)
    (room : budget + (groups.map (·.2.length)).sum *
      (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
        (groups.map (·.2.length)).sum *
          (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    (recent : ∀ g ∈ groups, g.1.target.epoch = getPreviousEpoch state ∨
      g.1.target.epoch = getCurrentEpoch state)
    (slotEpoch : ∀ g ∈ groups, g.1.target.epoch = computeEpochAtSlot preset g.1.slot)
    (past : ∀ g ∈ groups, g.1.slot.toNat < state.slot.toNat)
    (early : ∀ g ∈ groups,
      g.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (source : ∀ g ∈ groups, g.1.source =
      if g.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    (indexed : ∀ g ∈ groups,
      g.1.index < 2 ∧ (isAttestationSameSlot state g.1 = .ok true → g.1.index = 0))
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    ∃ after, out.toList.foldlM (processAttestation config .bls · parentSlot ·) state =
        .ok after ∧
      (∃ spent, spent ≤ (groups.map (·.2.length)).sum *
          (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) / 448 ∧
        WithinBudget (budget + spent) scoreBound after ∧ ParticipationMatches after) ∧
      ∀ g ∈ groups, getBlockRoot state g.1.target.epoch = .ok g.1.target.root →
        ∀ m ∈ g.2, TargetFlagAt (recentParticipation after (by decide)
          (g.1.target.epoch == getCurrentEpoch state)) m.attesterIndex.toNat := by
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  have few := collected.length_le
  -- The target set of each group meets the orbit scaling.
  have targetFit : ∀ g ∈ groups, OrbitScaleFitAt state (by decide) g.1.target.epoch scale := by
    intro g member
    rcases recent g member with same | same <;> rw [same]
    · exact fitPrevious
    · exact fitCurrent
  -- Each group passes on every state like the first, with room for its signers' rewards.
  obtain ⟨after, folded, kept, keptParticipation, flagged⟩ :=
    foldlM_processAttestation_of_accepted_from (scale := scale) (by decide)
    increment scaled (fun _ => storedBound) inRange held activeSets
    (fun _ => ⟨previousHeld (by decide), fitPrevious, fitCurrent, wide⟩) (by omega) (by omega)
    (fun (g : AttestationData × List SingleAttestationPq) => g.2.length)
    (fun (g : AttestationData × List SingleAttestationPq) index =>
      getBlockRoot state g.1.target.epoch = .ok g.1.target.root ∧
        ∃ m ∈ g.2, m.attesterIndex = index)
    (fun g => g.1.target.epoch == getCurrentEpoch state)
    (forall₂_imp_of_mem collected.2.2.1 fun g _ member group funds first shaped holds
        participation paid room => by
      -- The steps write only balances, flags and payments, which the collector does not read.
      have kept : AttesterReadsKept config (computeEpochAtSlot preset g.1.slot) state first := by
        obtain ⟨_, _, _, _, rfl⟩ := shaped
        exact ⟨fun _ _ _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩
      obtain ⟨_, _, _, _, rfl⟩ := shaped
      -- Each member earns at most `max B (B * C / K) ≤ B * max 1 scale` at the target set.
      obtain ⟨middle, processed, indicesOk, flags⟩ := processAttestation_collectedGroup parentSlot
        group kept positions signatureBudget (few g member) (indexed g member).1 roots gloasRoots
        slotRoom increment scaled holds storedBound inRange participation pqRoom
        (fun _ _ read _ _ => (targetFit g member).product_lt read wide)
        (fun _ read => by
          have ceiling := Nat.mul_le_mul_left g.2.length
            (Nat.mul_le_mul_left 64
              ((targetFit g member).ceiling_le read (preset.baseRewardCeilingAt .pq)))
          omega)
        (recent g member) (slotEpoch g member) (past g member) (early g member) (source g member)
        (indexed g member).2 paid proposer
      refine ⟨middle, processed, fun attesters attestersOk => ?_,
        fun index ⟨rooted, m, mIn, same⟩ => same ▸ flags rooted m mIn⟩
      -- The attesters are the members, in order of index.
      rw [indicesOk, Except.ok.injEq] at attestersOk
      subst attestersOk
      simp only [List.length_map, List.length_mergeSort, Nat.le_refl])
    state 0 (Shaped.refl state) (by simpa using holds) participation
    (paymentRoom_of_weight holds fun _ => paymentRoom)
    (fun g member => Nat.mul_le_mul_right _
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun g => g.2.length) member)))
    (by
      have := sum_map_div_le groups (fun g => g.2.length)
        (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) 448
      simp only [Nat.add_zero]
      omega)
  refine ⟨after, folded, ⟨_, ?_, by rwa [Nat.add_zero] at kept, keptParticipation⟩,
    fun g member rooted m mIn => flagged g member m.attesterIndex ⟨rooted, m, mIn, rfl⟩⟩
  exact sum_map_div_le groups (fun g => g.2.length) _ 448

end EthLib.Consensus
