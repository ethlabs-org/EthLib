module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Requests
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# Bounds for the sources of balance drift

These contracts use the amounts computed by the transition, not arbitrary accounting caps.

Epoch-interval bounds sum the per-call amounts, including queues inherited at the first state.

Deposits to withdrawn validators bypass the Electra churn and are accounted separately.

Consolidations count both their debit and credit even though their net balance change is zero.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Positive changes are summed per index, so a transfer cannot cancel a loss elsewhere. -/
def balanceCredits {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range t.balances.data.size,
    (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)

/-- Negative changes are summed per index, as for the credits. -/
def balanceDebits {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range s.balances.data.size,
    (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, t⟩ i)

/-- Raising one balance credits exactly the amount and debits nothing. -/
theorem credits_increase {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance s i amount = .ok t) :
    balanceCredits s t = amount.toNat ∧ balanceDebits s t = 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  have point (j : Nat) :
      actualBalanceAt ⟨fork, s.putBalance i.toNat inside (s.balances.data[i.toNat] + amount)⟩ j =
        actualBalanceAt ⟨fork, s⟩ j + if j = i.toNat then amount.toNat else 0 := by
    by_cases same : j = i.toNat
    · subst j
      simp [actualBalanceAt, BeaconState.putBalance, inside, toNat_add_of_lt fits]
    · simp [actualBalanceAt, BeaconState.putBalance, same, Ne.symm same]
  have size : (s.putBalance i.toNat inside
      (s.balances.data[i.toNat] + amount)).balances.data.size =
        s.balances.data.size := by simp [BeaconState.putBalance]
  simp [balanceCredits, balanceDebits, size, point, Finset.sum_ite_eq', inside]

/-- Lowering one balance credits nothing and debits at most the amount. -/
theorem debits_decrease {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {amount : Gwei}
    (ok : decreaseBalance s i amount = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤ amount.toNat := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have point (j : Nat) :
      actualBalanceAt ⟨fork, s.putBalance i.toNat inside
        (saturatingSub s.balances.data[i.toNat] amount)⟩ j =
        actualBalanceAt ⟨fork, s⟩ j - if j = i.toNat then amount.toNat else 0 := by
    by_cases same : j = i.toNat
    · subst j
      simp [actualBalanceAt, BeaconState.putBalance, inside, toNat_saturatingSub]
    · simp [actualBalanceAt, BeaconState.putBalance, same, Ne.symm same]
  have size : (s.putBalance i.toNat inside
      (saturatingSub s.balances.data[i.toNat] amount)).balances.data.size =
        s.balances.data.size := by simp [BeaconState.putBalance]
  constructor
  · simp [balanceCredits, size, point]
  · unfold balanceDebits
    simp only [point]
    calc
      _ ≤ ∑ j ∈ Finset.range s.balances.data.size,
          if j = i.toNat then amount.toNat else 0 := by
        apply Finset.sum_le_sum
        intro j _
        omega
      _ = amount.toNat := by simp [Finset.sum_ite_eq', inside]

/-- The credits from a first state to a third are at most those through a second state. -/
theorem credits_triangle {fork : Fork} (s u t : BeaconState preset fork)
    (size : t.balances.data.size = u.balances.data.size) :
    balanceCredits s t ≤ balanceCredits s u + balanceCredits u t := by
  unfold balanceCredits
  rw [← size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

/-- The debits from a first state to a third are at most those through a second state. -/
theorem debits_triangle {fork : Fork} (s u t : BeaconState preset fork)
    (size : s.balances.data.size = u.balances.data.size) :
    balanceDebits s t ≤ balanceDebits s u + balanceDebits u t := by
  unfold balanceDebits
  rw [← size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

private theorem credits_triangle_growing {fork : Fork} (s u t : BeaconState preset fork)
    (size : u.balances.data.size ≤ t.balances.data.size) :
    balanceCredits s t ≤ balanceCredits s u + balanceCredits u t := by
  -- Indices beyond the intermediate array contribute zero to its credits.
  have extend : (∑ i ∈ Finset.range t.balances.data.size,
      (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, s⟩ i)) = balanceCredits s u := by
    symm
    apply Finset.sum_subset (Finset.range_mono size)
    intro i _ outside
    simp only [Finset.mem_range, not_lt] at outside
    simp [actualBalanceAt, Array.getElem?_eq_none outside]
  unfold balanceCredits at *
  rw [← extend, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

private theorem debits_triangle_growing {fork : Fork} (s u t : BeaconState preset fork)
    (size : s.balances.data.size ≤ u.balances.data.size) :
    balanceDebits s t ≤ balanceDebits s u + balanceDebits u t := by
  have upper : (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤ balanceDebits u t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono size)
    intros
    omega
  unfold balanceDebits at *
  have point : (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤
        (∑ i ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, u⟩ i)) +
        (∑ i ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, t⟩ i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    omega
  omega

/-- Rewards and ordinary penalties are kept separate from the inactivity pass. -/
def rewardPasses (config : Config) {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (List (Array Gwei × Array Gwei)) := do
  if getCurrentEpoch s = GENESIS_EPOCH then return []
  if altair : .altair ≤ fork then
    (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM (getFlagIndexDeltas config s altair)
  else
    let early := Nat.lt_of_not_le altair
    return [← getSourceDeltas s early, ← getTargetDeltas s early,
      ← getHeadDeltas s early, ← getInclusionDelayDeltas s early]

/-- Both recipient credits are included, also when proposer and whistleblower coincide. -/
theorem initial_slashing_bounds {fork : Fork} (s t : BeaconState preset fork)
    (i : ValidatorIndex) (whistleblower : Option ValidatorIndex) (v : Validator)
    (found : getValidator s i = .ok v)
    (ok : slashValidator config s i whistleblower = .ok t) :
    balanceDebits s t ≤ v.effectiveBalance.toNat /
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
    balanceCredits s t ≤ v.effectiveBalance.toNat /
      (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  obtain ⟨run, final⟩ := slashValidator_ok ok
  have exitFacts : run.exited.balances = s.balances ∧
      run.validator.effectiveBalance = v.effectiveBalance := by
    obtain ⟨balances, -, -, e, eFound, effective⟩ :=
      effectiveBalance_initiateValidatorExit found run.exitedOk
    rw [run.validatorOk, Except.ok.injEq] at eFound
    subst eFound
    exact ⟨balances, effective⟩
  have markedBalance : run.marked.balances = s.balances := by
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    exact exitFacts.1
  have shareLe : run.reward.toNat ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat :=
    proposerShare_le run.rewardOk
  have lo := debits_decrease run.loweredOk
  have up := credits_increase run.raisedOk
  have tail := credits_increase run.lastOk
  have firstCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_increaseBalance run.raisedOk).2
  have firstDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_decreaseBalance run.loweredOk).2.symm
  have secondCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.raised run.last
      (sameSizes_increaseBalance run.lastOk).2
  have secondDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.raised run.last
      ((sameSizes_increaseBalance run.raisedOk).2.trans
        (sameSizes_decreaseBalance run.loweredOk).2).symm
  have leftReward : (run.validator.effectiveBalance /
      (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
        (run.validator.effectiveBalance /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat -
            run.reward.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr shareLe)
  have bound : balanceDebits { run.marked with slashings := run.slashings } run.last ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT).toNat ∧
      balanceCredits { run.marked with slashings := run.slashings } run.last ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat := by
    dsimp only at firstCredits firstDebits secondCredits secondDebits ⊢
    omega
  have finalBalance : t.balances = run.last.balances := by
    rw [final, run.balances_result]
  simpa only [balanceDebits, balanceCredits, actualBalanceAt, finalBalance, markedBalance,
    UInt64.toNat_div, exitFacts.2] using bound

/-- Sum only due penalties, with the fork's actual rounding and adjusted slashing balance. -/
def delayedSlashingLimit {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError Nat := do
  let total ← liftAccessor (getTotalActiveBalance s)
  let slashed ← slashingsSum s
  let adjusted := min (slashed.toNat *
    (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat) total.toNat
  let increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  return (s.validators.data.toList.map fun v =>
    if SlashingPenaltyDue preset (getCurrentEpoch s) v then
      if .pectra ≤ fork then
        adjusted / (total.toNat / increment) * (v.effectiveBalance.toNat / increment)
      else v.effectiveBalance.toNat / increment * adjusted / total.toNat * increment
    else 0).sum

/-- No penalty is charged merely because a validator has effective stake. -/
theorem delayed_slashing_bounds {fork : Fork} (s t : BeaconState preset fork)
    (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) :
    ∃ limit, delayedSlashingLimit s = .ok limit ∧
      balanceCredits s t = 0 ∧ balanceDebits s t ≤ limit := by
  have sumLookup (xs : List Nat) (n : Nat) :
      (∑ i ∈ Finset.range n, xs[i]?.getD 0) ≤ xs.sum := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ']
        simpa [Nat.add_comm] using Nat.add_le_add_right (ih n) x
  have aggregate (penalty : Validator → Nat)
      (point : ∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i -
        ((s.validators.data[i]?).map penalty).getD 0) :
      balanceCredits s t = 0 ∧
      balanceDebits s t ≤ (s.validators.data.toList.map penalty).sum := by
    constructor
    · simp [balanceCredits, point]
    · calc
        balanceDebits s t ≤ ∑ i ∈ Finset.range s.balances.data.size,
            ((s.validators.data[i]?).map penalty).getD 0 := by
          unfold balanceDebits
          apply Finset.sum_le_sum
          intro i _
          rw [point]
          omega
        _ ≤ _ := by
          simpa using sumLookup (s.validators.data.toList.map penalty) s.balances.data.size
  have pointOf (penalty : Validator → Nat)
      (each : ∀ i, (i < s.validators.data.size → ∃ v,
        s.validators.data[i]? = some v ∧
        t.balances.data[i]?.map UInt64.toNat = s.balances.data[i]?.map
          (fun b => b.toNat - penalty v)) ∧
        (s.validators.data.size ≤ i → t.balances.data[i]? = s.balances.data[i]?)) :
      ∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i -
        ((s.validators.data[i]?).map penalty).getD 0 := by
    intro i
    -- The slashing pass leaves balances beyond the registry unchanged.
    by_cases inside : i < s.validators.data.size
    · obtain ⟨v, found, h⟩ := (each i).1 inside
      unfold actualBalanceAt
      rw [h, found]
      cases s.balances.data[i]? <;> simp
    · simp [actualBalanceAt, (each i).2 (Nat.le_of_not_gt inside),
        Array.getElem?_eq_none (Nat.le_of_not_gt inside)]
  by_cases electra : .pectra ≤ fork
  · obtain ⟨total, slashed, totalOk, slashedOk, _, each⟩ :=
      processSlashings_balances_toNat_of_electra electra indexable ok
    let penalty (v : Validator) : Nat :=
      if SlashingPenaltyDue preset (getCurrentEpoch s) v then
        min (slashed.toNat *
          (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
          total.toNat / (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
            (v.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      else 0
    refine ⟨(s.validators.data.toList.map penalty).sum, ?_,
      aggregate penalty (pointOf penalty each)⟩
    simp [delayedSlashingLimit, liftAccessor, totalOk, slashedOk, electra, penalty,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · obtain ⟨total, slashed, totalOk, slashedOk, _, each⟩ :=
      processSlashings_balances_toNat_of_lt_electra (Nat.lt_of_not_le electra) ok
    let penalty (v : Validator) : Nat :=
      if SlashingPenaltyDue preset (getCurrentEpoch s) v then
        v.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          min (slashed.toNat *
            (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
            total.toNat / total.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      else 0
    refine ⟨(s.validators.data.toList.map penalty).sum, ?_,
      aggregate penalty (pointOf penalty each)⟩
    simp [delayedSlashingLimit, liftAccessor, totalOk, slashedOk, electra, penalty,
      bind, Except.bind, pure, Except.pure, Except.mapError]

theorem sync_reward_bounds {fork : Fork} (s t : BeaconState preset fork)
    (reward proposerReward : Gwei) (proposer : Except AccessorError ValidatorIndex)
    (member : ValidatorIndex × Bool)
    (ok : applySyncReward reward proposerReward proposer s member = .ok t) :
    balanceCredits s t ≤ (if member.2 then reward.toNat + proposerReward.toNat else 0) ∧
    balanceDebits s t ≤ (if member.2 then 0 else reward.toNat) := by
  cases signed : member.2
  · have bounds := debits_decrease ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
    simpa using bounds
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed ok
    -- The arithmetic must see the result and the state after the share as one term.
    unfold SignedSyncRewardRun.result
    have firstBounds := credits_increase run.raisedOk
    have lastBounds := credits_increase run.paidOk
    have credits := credits_triangle s run.raised run.paid (sameSizes_increaseBalance run.paidOk).2
    have debits :=
      debits_triangle s run.raised run.paid (sameSizes_increaseBalance run.raisedOk).2.symm
    simp only [↓reduceIte]
    omega

/-- Recompute the proposer credit from the newly set participation flags. -/
def attestationCredit (config : Config) {fork : Fork} (s : BeaconState preset fork)
    (att : Attestation preset fork) (parent : Slot) : Except TransitionError Nat := do
  if altair : .altair ≤ fork then
    let earned ← liftAccessor
      (getAttestationParticipationFlagIndices s att.data (s.slot - att.data.slot) parent)
    let participation := if att.data.target.epoch == getCurrentEpoch s then
        s.currentEpochParticipation altair else s.previousEpochParticipation altair
    -- From PQ the base rewards read the active and reserve balances together.
    let total ← liftAccessor (getBaseRewardTotal config s)
    let attesters ← liftAccessor (getAttestingIndices s att)
    let (_, numerator) ← attesters.foldlM (addAttesterFlags s total earned) (participation, 0)
    let denominator :=
      (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT
    return (numerator / denominator).toNat
  else return 0

/-- An attestation debits nothing, and credits at most its proposer reward.

The reward is the checked numerator divided by the protocol denominator, at every fork. -/
theorem attestation_proposer_bound {fork : Fork} (s t : BeaconState preset fork)
    (att : Attestation preset fork) (parent : Slot)
    (ok : processAttestation config checks s parent att = .ok t) :
    ∃ credit, attestationCredit config s att parent = .ok credit ∧
      balanceDebits s t = 0 ∧ balanceCredits s t ≤ credit := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    -- The proposer reward is the last write to the balances; from Gloas a payment follows.
    obtain ⟨-, earned, _, total, attesters, updated, numerator, _, after, earnedOk, -, -,
      totalOk, attestersOk, flagsOk, -, raised, written⟩ := processAttestationAltair_reads ok
    have same : t.balances = after.balances := congrArg (·.balances) written
    refine ⟨(numerator /
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)).toNat,
      ?_, ?_⟩
    · simp only [attestationCredit, altair, ↓reduceDIte, liftAccessor, earnedOk, totalOk,
        attestersOk, Except.mapError, bind, Except.bind, flagsOk]
      rfl
    · have bounds := credits_increase raised
      have kept : (setEpochParticipation s
          (att.data.target.epoch == getCurrentEpoch s) updated).balances = s.balances := by
        unfold setEpochParticipation
        split <;> rfl
      simpa only [balanceCredits, balanceDebits, actualBalanceAt, kept, same]
        using And.intro bounds.2 bounds.1.le
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept : t.balances = s.balances := by
      have h := recordPendingAttestation_ok recorded
      split at h <;> have eq := congrArg (fun x => x.balances) h.2 <;> exact eq
    refine ⟨0, by simp [attestationCredit, altair, pure, Except.pure], ?_⟩
    simp [balanceDebits, balanceCredits, actualBalanceAt, kept]

/-- The amount is an input, so top-ups are not silently bounded by activation churn. -/
theorem deposit_credit_bound {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (deposit : PendingDeposit) (ok : applyPendingDeposit config checks s deposit = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ deposit.amount.toNat := by
  have append {t : BeaconState preset fork}
      (balances : t.balances.data = s.balances.data.push deposit.amount) :
      balanceDebits s t = 0 ∧ balanceCredits s t ≤ deposit.amount.toNat := by
    -- Matching lengths makes a new validator append, rather than overwrite, a balance.
    have old (j : Nat) (hj : j < s.balances.data.size) :
        actualBalanceAt ⟨fork, t⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
      simp [actualBalanceAt, balances, Array.getElem?_push, hj, Nat.ne_of_lt hj]
    constructor
    · apply Finset.sum_eq_zero
      intro j hj
      simp [old j (Finset.mem_range.mp hj)]
    · unfold balanceCredits
      have size : t.balances.data.size = s.balances.data.size + 1 := by
        simp [balances]
      rw [size, Finset.sum_range_succ]
      have zero : (∑ j ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, t⟩ j - actualBalanceAt ⟨fork, s⟩ j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [old j (Finset.mem_range.mp hj)]
      rw [zero]
      simp [actualBalanceAt, balances]
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, added⟩ | ⟨_, ok⟩
  · simp [balanceCredits, balanceDebits]
  · have bounds := credits_increase added
    exact ⟨bounds.2, bounds.1.le⟩
  · exact append (addValidatorToRegistry_push ok «matches»).2

/-- Deposits retained or postponed by the real pass are not charged in this interval. -/
def consumedDeposits {fork : Fork} (s t : BeaconState preset fork) (electra : .pectra ≤ fork) :
    Nat :=
  ((s.pendingDeposits electra).data.toList.map fun d => d.amount.toNat).sum -
    ((t.pendingDeposits electra).data.toList.map fun d => d.amount.toNat).sum


/-- A write that keeps the balances and the size of the registry. -/
def BalancesFrame {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  t.balances = s.balances ∧ t.validators.data.size = s.validators.data.size

theorem BalancesFrame.trans {fork : Fork} {s u t : BeaconState preset fork}
    (one : BalancesFrame s u) (two : BalancesFrame u t) : BalancesFrame s t :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

private theorem balancesFrame_setValidatorAt {fork : Fork} {s t : BeaconState preset fork}
    {i : Nat} {v : Validator} (set : s.setValidatorAt i v = .ok t) : BalancesFrame s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact ⟨rfl, by simp [BeaconState.putValidator]⟩

private theorem balancesFrame_setValidator {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {v : Validator} (set : s.setValidator i v = .ok t) :
    BalancesFrame s t :=
  balancesFrame_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

/-- From PQ, a seat booking writes the churn of consolidations, a record and an activation epoch.

So it keeps the balances and the size of the registry. -/
private theorem balancesFrame_moveToAttestingSet {fork : Fork} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (ok : moveToAttestingSet config s pq index balance = .ok (t, epoch)) : BalancesFrame s t := by
  unfold moveToAttestingSet at ok
  obtain ⟨⟨churned, booked⟩, churnOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    have frame := balancesFrame_setValidator set
    exact ⟨frame.1, frame.2⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨rfl, rfl⟩

/-- From PQ, a replacement books a seat and dates a record, and keeps the balances. -/
private theorem balancesFrame_replaceAttestingValidator {fork : Fork} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (ok : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    BalancesFrame s t := by
  unfold replaceAttestingValidator at ok
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp ok
  have first := balancesFrame_moveToAttestingSet movedOk
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact first.trans ⟨rfl, rfl⟩
    · cases rest
  · cases rest

/-- From PQ, the replacement of the smallest attesting validator keeps the balances. -/
private theorem balancesFrame_replaceSmallest {fork : Fork} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {won : Bool}
    (ok : replaceSmallestAttestingValidator config s pq index balance = .ok (t, won)) :
    BalancesFrame s t := by
  rcases replaceSmallestAttestingValidator_cases ok with ⟨-, rfl⟩ | ⟨-, _, replaced⟩
  · exact ⟨rfl, rfl⟩
  · exact balancesFrame_replaceAttestingValidator replaced

/-- From PQ, a pending deposit has the cases of the original applicator, then writes no balance.

Replacement, registration and the fast exit change no balance and no registry size. -/
theorem applyPendingDepositPq_cases_balances {fork : Fork} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks s pq deposit = .ok t) :
    BalancesFrame s t ∨
      (∃ (index : ValidatorIndex) (u : BeaconState preset fork),
        increaseBalance s index deposit.amount = .ok u ∧ BalancesFrame u t) ∨
      ∃ u, addValidatorToRegistry s deposit.pubkey deposit.withdrawalCredentials
        deposit.amount = .ok u ∧ BalancesFrame u t := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨index, _, top⟩ := computed
    unfold applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    refine .inr (.inl ⟨index, credited, credit, ?_⟩)
    simp only [pure, Except.pure] at rest
    split at rest
    · obtain ⟨_, -, ⟨_, _⟩, replacedOk, rest⟩ := bind_ok_iff.mp rest |>.imp fun _ h =>
        h.imp_right bind_ok_iff.mp
      cases rest
      exact balancesFrame_replaceSmallest replacedOk
    · cases rest
      exact ⟨rfl, rfl⟩
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest; exact .inl ⟨rfl, rfl⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, _, branch⟩ := rest
  refine .inr (.inr ⟨added, add, ?_⟩)
  split at branch
  · -- The registration of the key writes only the list of registrations.
    simp only [pure, Except.pure, Except.ok.injEq] at branch
    subst branch
    exact ⟨rfl, rfl⟩
  · -- Every other new validator exits at once.
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at branch
    obtain ⟨_, -, set⟩ := branch
    exact balancesFrame_setValidator set

/-- One pending deposit leaves the balances, raises one balance, or appends one, up to a frame.

Both applicators, before and from PQ, have this shape. -/
private def DepositStep {fork : Fork} (s : BeaconState preset fork) (d : PendingDeposit)
    (t : BeaconState preset fork) : Prop :=
  BalancesFrame s t ∨
    (∃ (index : ValidatorIndex) (u : BeaconState preset fork),
      increaseBalance s index d.amount = .ok u ∧ BalancesFrame u t) ∨
    ∃ u, addValidatorToRegistry s d.pubkey d.withdrawalCredentials d.amount = .ok u ∧
      BalancesFrame u t

private theorem depositStep_applyPendingDeposit {fork : Fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (ok : applyPendingDeposit config checks s d = .ok t) :
    DepositStep s d t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨index, raised⟩ | ⟨_, added⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨index, t, raised, rfl, rfl⟩)
  · exact .inr (.inr ⟨t, added, rfl, rfl⟩)

/-- A frame keeps every quantity read from the balances. -/
private theorem BalancesFrame.reads {fork : Fork} {u t : BeaconState preset fork}
    (frame : BalancesFrame u t) (s : BeaconState preset fork) :
    (BalancesMatch u → BalancesMatch t) ∧ t.balances.data.size = u.balances.data.size ∧
      (∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, u⟩ i) ∧
      balanceCredits s t = balanceCredits s u ∧ balanceDebits s t = balanceDebits s u := by
  refine ⟨fun hm => ?_, by rw [frame.1], fun i => by simp [actualBalanceAt, frame.1],
    by simp [balanceCredits, actualBalanceAt, frame.1],
    by simp [balanceDebits, actualBalanceAt, frame.1]⟩
  unfold BalancesMatch at hm ⊢
  rw [frame.1, frame.2]
  exact hm

/-- One deposit step debits nothing, credits at most its amount, and raises one position. -/
private theorem depositStep_bounds {fork : Fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (hm : BalancesMatch s) (step : DepositStep s d t) :
    BalancesMatch t ∧ balanceDebits s t = 0 ∧ balanceCredits s t ≤ d.amount.toNat ∧
      s.balances.data.size ≤ t.balances.data.size ∧
      ∃ j, ∀ i, i ≠ j → actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
  rcases step with frame | ⟨index, u, raised, frame⟩ | ⟨u, added, frame⟩
  · obtain ⟨matchT, size, read, credits, debits⟩ := frame.reads s
    refine ⟨matchT hm, ?_, ?_, size.ge, 0, fun i _ => (read i).le⟩
    · rw [debits]; simp [balanceDebits]
    · rw [credits]; simp [balanceCredits]
  · obtain ⟨matchT, size, read, credits, debits⟩ := frame.reads s
    have bounds := credits_increase raised
    have sizes := sameSizes_increaseBalance raised
    refine ⟨matchT (by unfold BalancesMatch at hm ⊢; rw [sizes.1, sizes.2]; exact hm),
      debits.trans bounds.2, (credits.trans bounds.1).le, by rw [size, sizes.2],
      index.toNat, fun i apart => ?_⟩
    have kept := actualBalanceAt_increaseBalance raised i
    simp only [apart.symm, ↓reduceIte] at kept
    rw [read i]
    omega
  · obtain ⟨matchT, size, read, credits, debits⟩ := frame.reads s
    have pushed := addValidatorToRegistry_push added hm
    have old (j : Nat) (hj : j < s.balances.data.size) :
        actualBalanceAt ⟨fork, u⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
      simp [actualBalanceAt, pushed.2, Array.getElem?_push, hj, Nat.ne_of_lt hj]
    have matchU : BalancesMatch u := by
      unfold BalancesMatch at hm ⊢; rw [pushed.1, pushed.2, Array.size_push, Array.size_push, hm]
    refine ⟨matchT matchU, ?_, ?_, ?_, s.balances.data.size, fun i apart => ?_⟩
    · rw [debits]
      apply Finset.sum_eq_zero
      intro j hj
      simp [old j (Finset.mem_range.mp hj)]
    · rw [credits]
      unfold balanceCredits
      have usize : u.balances.data.size = s.balances.data.size + 1 := by simp [pushed.2]
      rw [usize, Finset.sum_range_succ]
      have zero : (∑ j ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, u⟩ j - actualBalanceAt ⟨fork, s⟩ j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [old j (Finset.mem_range.mp hj)]
      rw [zero]
      simp [actualBalanceAt, pushed.2]
    · rw [size, pushed.2, Array.size_push]; omega
    · rw [read i]
      simp [actualBalanceAt, pushed.2, Array.getElem?_push, apart]

/-- A pass whose every deposit is a deposit step raises few balances, by at most what it uses. -/
private theorem pending_deposit_rises_of {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s) (electra : .pectra ≤ fork)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (stepOk : ∀ {a b : BeaconState preset fork} {d : PendingDeposit},
      applyOne a d = .ok b → DepositStep a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra ∧
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  have fold (ds : List PendingDeposit) (s t : BeaconState preset fork)
      (hm : BalancesMatch s)
      (ok : ds.foldlM applyOne s = .ok t) :
      balanceDebits s t = 0 ∧
        balanceCredits s t ≤ (ds.map fun d => d.amount.toNat).sum ∧
        s.balances.data.size ≤ t.balances.data.size ∧
        ((Finset.range t.balances.data.size).filter fun i =>
          actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤ ds.length := by
    induction ds generalizing s with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons d ds ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      obtain ⟨hu, a1, a2, sizes, j, kept⟩ := depositStep_bounds hm (stepOk first)
      have b := ih u hu last
      have credits := credits_triangle_growing s u t b.2.2.1
      have debits := debits_triangle_growing s u t sizes
      have subset : ((Finset.range t.balances.data.size).filter fun i =>
          actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i) ⊆
          insert j ((Finset.range t.balances.data.size).filter fun i =>
            actualBalanceAt ⟨fork, u⟩ i < actualBalanceAt ⟨fork, t⟩ i) := by
        intro i member
        rw [Finset.mem_filter] at member
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases rise : actualBalanceAt ⟨fork, u⟩ i < actualBalanceAt ⟨fork, t⟩ i
        · exact .inr ⟨member.1, rise⟩
        · left
          by_contra apart
          have := kept i apart
          omega
      have count := (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      exact ⟨by omega, by omega, sizes.trans b.2.2.1, by omega⟩
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  have bounds := fold run.applied s run.next «matches» run.applies
  have amounts := (run.perm.map (fun d => d.amount.toNat)).sum_eq
  -- Postponed deposits return to the queue, so only applied amounts are consumed.
  have consumed : consumedDeposits s run.result electra =
      (run.applied.map fun d => d.amount.toNat).sum := by
    unfold consumedDeposits
    rw [run.split]
    change _ - (run.pending.data.toList.map _).sum = _
    rw [run.pushed]
    simp only [List.map_append, List.sum_append] at amounts ⊢
    omega
  rw [consumed]
  exact ⟨bounds.1, bounds.2.1, bounds.2.2.2.trans (run.appliedSublist.length_le.trans run.bounded)⟩

/-- The pending-deposit pass raises the balances at no more positions than it may read. -/
theorem pending_deposit_rises {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (electra : .pectra ≤ fork)
    (ok : processPendingDeposits config checks s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra ∧
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat :=
  pending_deposit_rises_of s t «matches» electra depositStep_applyPendingDeposit ok

/-- At every fork, the executed pending-deposit stage raises few balances.

Before PQ it is the original pass. From PQ the same pass runs another applicator, whose
replacement, registration and fast exit write no balance. -/
theorem pending_deposit_rises_atFork {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (electra : .pectra ≤ fork)
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra ∧
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  unfold processPendingDepositsAtFork at ok
  split at ok
  · exact pending_deposit_rises_of s t «matches» electra
      (fun step => .elim (applyPendingDepositPq_cases_balances step) .inl
        (fun rest => .inr rest)) ok
  · exact pending_deposit_rises s t «matches» electra ok

/-- This covers top-ups and withdrawn-key exceptions without charging an unprocessed queue. -/
theorem pending_deposit_bound {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (electra : .pectra ≤ fork)
    (ok : processPendingDeposits config checks s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra :=
  ⟨(pending_deposit_rises s t «matches» electra ok).1,
    (pending_deposit_rises s t «matches» electra ok).2.1⟩

/-- At every fork, the executed pending-deposit stage debits nothing and credits what it uses.

This covers top-ups and withdrawn-key exceptions without charging an unprocessed queue. -/
theorem pending_deposit_bound_atFork {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (electra : .pectra ≤ fork)
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra :=
  ⟨(pending_deposit_rises_atFork s t «matches» electra ok).1,
    (pending_deposit_rises_atFork s t «matches» electra ok).2.1⟩

/-- The real pass removes a prefix; slashed entries are dropped without a transfer. -/
def consumedConsolidations {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) : Nat :=
  (((s.pendingConsolidations electra).data.toList.take
    ((s.pendingConsolidations electra).data.size - (t.pendingConsolidations electra).data.size)).map
      fun c => match s.validators.data[c.sourceIndex.toNat]? with
        | none => 0
        | some v => if v.slashed then 0 else v.effectiveBalance.toNat).sum

/-- From PQ the frozen raise keeps the slot and the balances.

It writes at most the effective balance of its target, which is active in the current epoch. -/
private theorem frozen_raise_active {fork : Fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
    {amount : Gwei} {state after : BeaconState preset fork}
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    after.slot = state.slot ∧ after.balances = state.balances ∧
      ∀ i : Nat, after.validators.data[i]? = state.validators.data[i]? ∨
        ∃ (v : Validator) (effective : Gwei), state.validators.data[i]? = some v ∧
          isActiveValidator v (getCurrentEpoch state) = true ∧
          after.validators.data[i]? = some { v with effectiveBalance := effective } := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i v found
  have present := getValidator_eq_ok_iff.mp found
  split at computed
  · cases computed
    exact ⟨rfl, rfl, fun _ => .inl rfl⟩
  rename_i reserve
  split at computed
  · cases computed
    exact ⟨rfl, rfl, fun _ => .inl rfl⟩
  split at computed
  · cases computed
  obtain ⟨inside, rfl⟩ := setValidator_ok computed
  have active : isActiveValidator v (getCurrentEpoch state) = true := by
    simp only [isReserveValidator, present, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.not_eq_false'] at reserve
    by_contra inactive
    simp only [Bool.not_eq_true] at inactive
    exact absurd reserve (by simp [inactive])
  refine ⟨rfl, rfl, fun i => ?_⟩
  by_cases same : i = index.toNat
  · subst same
    exact .inr ⟨v, _, present, active, by
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
      exact Array.getElem?_set_self inside⟩
  · left
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne inside (Ne.symm same)

/-- Every active, unslashed validator cannot withdraw in the next epoch. -/
def ActiveNotWithdrawable {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.slashed = false →
    isActiveValidator v (getCurrentEpoch s) = true → getCurrentEpoch s + 1 < v.withdrawableEpoch

/-- The pass moves at most the effective balance of each consumed, unslashed source.

Its credits and its debits are each at most that amount.

From PQ every active, unslashed validator must not be able to withdraw in the next epoch.

The frozen raise then reaches no source that the pass consumes. -/
theorem consolidation_transfer_bound {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (settled : .pq ≤ fork → ActiveNotWithdrawable s)
    (ok : processPendingConsolidations s electra = .ok t) :
    balanceCredits s t ≤ consumedConsolidations s t electra ∧
    balanceDebits s t ≤ consumedConsolidations s t electra := by
  let cost (c : PendingConsolidation) : Nat :=
    match s.validators.data[c.sourceIndex.toNat]? with
    | none => 0
    | some v => if v.slashed then 0 else v.effectiveBalance.toNat
  -- A validator either keeps its start value, or is a raised target that cannot withdraw yet.
  let Frame (x : BeaconState preset fork) : Prop :=
    ∀ i : Nat, x.validators.data[i]? = s.validators.data[i]? ∨
      ∃ v w : Validator, s.validators.data[i]? = some v ∧ x.validators.data[i]? = some w ∧
        w.slashed = v.slashed ∧ w.withdrawableEpoch = v.withdrawableEpoch ∧
        (v.slashed = false → getCurrentEpoch s + 1 < v.withdrawableEpoch)
  -- The cost of a source read at a framed state is its start cost, when the pass reaches it.
  have slashedCost {x : BeaconState preset fork} (frame : Frame x) {c : PendingConsolidation}
      {v : Validator} (found : x.validators.data[c.sourceIndex.toNat]? = some v)
      (slashed : v.slashed = true) : cost c = 0 := by
    rcases frame c.sourceIndex.toNat with same | ⟨u, w, start, now, flag, -⟩
    · simp [cost, ← same, found, slashed]
    · rw [found] at now
      cases now
      simp [cost, start, ← flag, slashed]
  have movedCost {x : BeaconState preset fork} (frame : Frame x) {c : PendingConsolidation}
      {v : Validator} (found : x.validators.data[c.sourceIndex.toNat]? = some v)
      (unslashed : ¬ v.slashed = true)
      (ready : ¬ getCurrentEpoch s + 1 < v.withdrawableEpoch) :
      cost c = v.effectiveBalance.toNat := by
    rcases frame c.sourceIndex.toNat with same | ⟨u, w, start, now, flag, epoch, later⟩
    · simp [cost, ← same, found, unslashed]
    · rw [found] at now
      cases now
      rw [epoch] at ready
      exact absurd (later (by simpa [flag] using unslashed)) ready
  have pass (cs : List PendingConsolidation) (x t : BeaconState preset fork) (read : Nat)
      (slot : x.slot = s.slot) (frame : Frame x)
      (ok : passPendingConsolidations (getCurrentEpoch s + 1) x cs = .ok (t, read)) :
      read ≤ cs.length ∧ t.balances.data.size = x.balances.data.size ∧
      balanceCredits x t ≤ ((cs.take read).map cost).sum ∧
      balanceDebits x t ≤ ((cs.take read).map cost).sum := by
    induction cs generalizing x read with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons c cs ih =>
      simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨v, found, ok⟩ := ok
      have found' : x.validators.data[c.sourceIndex.toNat]? = some v :=
        getValidator_eq_ok_iff.mp found
      split at ok
      · rename_i slashed
        simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨⟨u, n⟩, rest, rfl, rfl⟩ := ok
        have later := ih x n slot frame rest
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
          slashedCost frame found' slashed, Nat.zero_add]
        exact ⟨Nat.succ_le_succ later.1, later.2⟩
      · rename_i notSlashed
        split at ok
        · cases ok
          simp [balanceCredits, balanceDebits]
        · rename_i ready
          simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨balance, readBalance, lowered, lower, raised, raise, ok⟩ := ok
          have kept := (increaseBalance_validators raise).trans (decreaseBalance_validators lower)
          have raisedSlot : raised.slot = s.slot := by
            obtain ⟨_, setLower⟩ := decreaseBalance_ok lower
            obtain ⟨_, setRaise⟩ := increaseBalance_ok raise
            rw [setBalance_slot setRaise, setBalance_slot setLower, slot]
          have raisedFrame : Frame raised := by
            intro i
            rw [kept]
            exact frame i
          -- The frozen raise, when it runs, keeps the slot, the balances and the frame.
          obtain ⟨y, ySlot, yBalances, yFrame, ok⟩ : ∃ y : BeaconState preset fork,
              y.slot = s.slot ∧ y.balances = raised.balances ∧ Frame y ∧
              ∃ r, passPendingConsolidations (getCurrentEpoch s + 1) y cs = .ok r ∧
                r.1 = t ∧ r.2 + 1 = read := by
            split at ok
            · rename_i pq
              simp only [bind_ok_iff, liftAccessor_ok] at ok
              obtain ⟨y, frozen, ok⟩ := ok
              obtain ⟨ySlot, yBalances, written⟩ := frozen_raise_active frozen
              obtain ⟨r, rest, done⟩ := ok
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
              refine ⟨y, ySlot.trans raisedSlot, yBalances, fun i => ?_, r, rest, done⟩
              rcases written i with same | ⟨w, effective, before, active, after⟩
              · rw [same]
                exact raisedFrame i
              · right
                rcases raisedFrame i with start | ⟨u, w', start, now, flag, epoch, later⟩
                · refine ⟨w, _, start ▸ before, after, rfl, rfl, fun unslashed => ?_⟩
                  have epochEq : getCurrentEpoch raised = getCurrentEpoch s := by
                    simp only [getCurrentEpoch, raisedSlot]
                  rw [epochEq] at active
                  exact settled pq w (Array.mem_of_getElem? (start ▸ before)) unslashed active
                · rw [before] at now
                  cases now
                  exact ⟨u, _, start, after, flag, epoch, later⟩
            · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
              obtain ⟨y, same, r, rest, done⟩ := ok
              subst same
              exact ⟨raised, raisedSlot, rfl, raisedFrame, r, rest, done⟩
          obtain ⟨⟨u, n⟩, rest, rfl, rfl⟩ := ok
          have later := ih y n ySlot yFrame rest
          dsimp only at later
          have sameCredits : balanceCredits raised u = balanceCredits y u := by
            simp only [balanceCredits, actualBalanceAt, yBalances]
          have sameDebits : balanceDebits raised u = balanceDebits y u := by
            simp only [balanceDebits, actualBalanceAt, yBalances]
          have ySize : y.balances.data.size = raised.balances.data.size := by rw [yBalances]
          have lo := debits_decrease lower
          have up := credits_increase raise
          have size1 := (sameSizes_decreaseBalance lower).2
          have size2 := (sameSizes_increaseBalance raise).2
          have firstCredits := credits_triangle x lowered raised size2
          have firstDebits := debits_triangle x lowered raised size1.symm
          have nextCredits := credits_triangle x raised u (later.2.1.trans ySize)
          have nextDebits := debits_triangle x raised u (size2.trans size1).symm
          have cap : (min balance v.effectiveBalance).toNat ≤ v.effectiveBalance.toNat := by
            rw [UInt64.toNat_min]
            exact Nat.min_le_right _ _
          have head := movedCost frame found' notSlashed ready
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, head]
          exact ⟨by simpa using Nat.succ_le_succ later.1,
            later.2.1.trans (ySize.trans (size2.trans size1)), by omega, by omega⟩
  obtain ⟨⟨u, n⟩, processed, balances, queue⟩ := processPendingConsolidations_pass ok
  have facts := pass _ s u n rfl (fun _ => .inl rfl) processed
  have count : (s.pendingConsolidations electra).data.size -
      (t.pendingConsolidations electra).data.size = n := by
    have lengths := congrArg List.length queue
    simp only [Array.length_toList, List.length_drop] at lengths
    have le := facts.1
    simp only [Array.length_toList] at le
    omega
  refine ⟨?_, ?_⟩
  · simpa only [consumedConsolidations, count, balanceCredits, actualBalanceAt, balances]
      using facts.2.2.1
  · simpa only [consumedConsolidations, count, balanceDebits, actualBalanceAt, balances]
      using facts.2.2.2

/-! ## Validators that cannot withdraw yet, through the stages of an epoch

From PQ the registry updates and the pending deposits keep `ActiveNotWithdrawable`.

An ejected validator waits a positive withdrawal delay after an exit past the current epoch.

Every other validator that these stages write is unchanged in its epochs, or is not active. -/

/-- A validator that is active and unslashed in an epoch cannot withdraw in the next epoch. -/
private abbrev Settled (epoch : Epoch) (v : Validator) : Prop :=
  v.slashed = false → isActiveValidator v epoch = true → epoch + 1 < v.withdrawableEpoch

/-- A step keeps the slot, and keeps `ActiveNotWithdrawable`. -/
private def SettledKept {fork : Fork} (a b : BeaconState preset fork) : Prop :=
  b.slot = a.slot ∧ (ActiveNotWithdrawable a → ActiveNotWithdrawable b)

private theorem SettledKept.refl {fork : Fork} (a : BeaconState preset fork) : SettledKept a a :=
  ⟨rfl, id⟩

private theorem SettledKept.trans {fork : Fork} {a b c : BeaconState preset fork}
    (one : SettledKept a b) (two : SettledKept b c) : SettledKept a c :=
  ⟨two.1.trans one.1, two.2 ∘ one.2⟩

/-- A step keeps the order when it keeps the slot and settles each validator that it leaves.

It may assume that the validator at the same index before was settled. -/
private theorem SettledKept.of_each {fork : Fork} {a b : BeaconState preset fork}
    (slot : b.slot = a.slot)
    (each : ∀ (i : Nat) (w : Validator), b.validators.data[i]? = some w →
      (∀ v, a.validators.data[i]? = some v → Settled (getCurrentEpoch a) v) →
      Settled (getCurrentEpoch a) w) :
    SettledKept a b := by
  refine ⟨slot, fun held w member => ?_⟩
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by simp only [getCurrentEpoch, slot]
  obtain ⟨i, inside, read⟩ := Array.mem_iff_getElem.mp member
  rw [epoch]
  exact each i w (by simp [← read, inside]) fun v found => held v (Array.mem_of_getElem? found)

private theorem SettledKept.of_validators {fork : Fork} {a b : BeaconState preset fork}
    (validators : b.validators.data = a.validators.data) (slot : b.slot = a.slot) :
    SettledKept a b :=
  .of_each slot fun _ w read before => before w (validators ▸ read)

/-- A state with the same registry and slot keeps `ActiveNotWithdrawable`. -/
theorem ActiveNotWithdrawable.of_validators {fork : Fork} {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (slot : b.slot = a.slot)
    (held : ActiveNotWithdrawable a) : ActiveNotWithdrawable b :=
  (SettledKept.of_validators (by rw [validators]) slot).2 held

/-- A write of one validator keeps the order when the written validator is settled.

It may assume that the validator it replaces was settled. -/
private theorem SettledKept.put {fork : Fork} {a : BeaconState preset fork} {j : Nat}
    (inside : j < a.validators.data.size) {w : Validator}
    (settled : (∀ v, a.validators.data[j]? = some v → Settled (getCurrentEpoch a) v) →
      Settled (getCurrentEpoch a) w) :
    SettledKept a (a.putValidator j inside w) := by
  refine .of_each rfl fun i x read before => ?_
  by_cases same : i = j
  · subst same
    have : x = w := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside] using
        read.symm
    subst this
    exact settled before
  · refine before x ?_
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same] using read

/-- A validator with no activation epoch is active in no epoch. -/
private theorem settled_of_far {v : Validator} (far : v.activationEpoch = FAR_FUTURE_EPOCH)
    (epoch : Epoch) : Settled epoch v := by
  intro _ active
  have high := v.exitEpoch.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  simp only [isActiveValidator, far, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active
  omega

/-- A validator whose activation epoch is after an epoch is not active in it. -/
private theorem settled_of_late {v : Validator} {epoch : Epoch}
    (late : epoch.toNat < v.activationEpoch.toNat) : Settled epoch v := by
  intro _ active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le] at active
  omega

/-- A validator that exits at an epoch is not active in it. -/
private theorem settled_of_exit {v : Validator} {epoch : Epoch} (exit : v.exitEpoch = epoch) :
    Settled epoch v := by
  intro _ active
  simp only [isActiveValidator, exit, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.lt_irrefl, and_false] at active

/-- From PQ, a seat booking keeps the order: it books an activation after the current epoch. -/
private theorem settledKept_seatBooked {fork : Fork} {a b : BeaconState preset fork}
    (booked : SeatBooked ((getCurrentEpoch a).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) a b) :
    SettledKept a b := by
  refine .of_each booked.1 fun i w read before => ?_
  have inside : i < a.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp read).1
    have := booked.2.1
    omega
  obtain ⟨v, found, rest, activation⟩ :=
    booked.2.2 i (a.validators.data[i]) (Array.getElem?_eq_getElem inside)
  rw [read, Option.some.injEq] at found
  subst found
  rcases activation with same | ⟨-, late⟩
  · rw [← same] at rest
    have equal : w = a.validators.data[i] := by
      cases w
      exact rest
    rw [equal]
    exact before _ (Array.getElem?_eq_getElem inside)
  · exact settled_of_late (by omega)

/-- From PQ, joining the attesting set keeps the order. -/
private theorem settledKept_moveToAttestingSet {fork : Fork} {pq : .pq ≤ fork}
    {a b : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config a pq index balance = .ok (b, epoch)) :
    SettledKept a b := by
  obtain ⟨low, slot, size, each⟩ := moveToAttestingSet_activation computed
  exact settledKept_seatBooked ⟨slot, size, fun i v read => by
    obtain ⟨w, later, rest, activation⟩ := each i v read
    exact ⟨w, later, rest, activation.imp_right fun ⟨far, eq⟩ => ⟨far, eq ▸ low⟩⟩⟩

/-- An update of one registry entry keeps the order, from PQ.

It queues a validator for activation, which keeps its epochs, or it ejects an active one.

An ejected validator exits after the current epoch, and can withdraw a positive delay later. -/
private theorem settledKept_updateRegistryEntryElectra {fork : Fork} (pq : .pq ≤ fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {a b : BeaconState preset fork} {position : Nat}
    (computed : updateRegistryEntryElectra config 0 a position = .ok b) : SettledKept a b := by
  unfold updateRegistryEntryElectra at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨v, found, computed⟩ := computed
  have present := getValidatorAt_eq_ok_iff.mp found
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    exact .put inside fun before => before v present
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨index, indexOk, exitOk⟩ := computed
    have slot := (activeStep_initiateValidatorExit exitOk).1
    obtain ⟨read, readOk, ⟨-, rfl⟩ | ⟨-, queued, exitEpoch, withdrawableEpoch, queue, summed,
      set⟩⟩ := initiateValidatorExit_ok exitOk
    · exact .refl _
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have same := (exitQueue_validators_removed queue).1
    have queuedSlot : queued.slot = a.slot := by
      simpa [BeaconState.putValidator] using slot
    have epoch : getCurrentEpoch queued = getCurrentEpoch a := by
      simp only [getCurrentEpoch, queuedSlot]
    refine ⟨slot, fun held => ?_⟩
    have frame : SettledKept queued (queued.putValidator index.toNat inside
        { read with exitEpoch, withdrawableEpoch }) := .put inside fun _ _ active => by
      -- The exit comes after the current epoch, and the withdrawal a positive delay after it.
      have sum := (addChecked_ok_iff.mp summed).2
      have bound := withdrawableEpoch.toNat_lt
      have exitBound := exitEpoch.toNat_lt
      have one : (1 : UInt64).toNat = 1 := rfl
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt] at active
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      simp only [UInt64.toNat_one]
      omega
    refine frame.2 fun w member unslashed active => ?_
    rw [same] at member
    rw [epoch]
    exact held w member unslashed (epoch ▸ active)
  split at computed
  · rename_i chosen
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
    exact absurd chosen.1 (Nat.not_lt_of_le pq)
  · cases computed
    exact .refl _

/-- From PQ, the registry updates keep `ActiveNotWithdrawable` when the delay is positive.

The pruning writes only the records.

The seat pass books activations after the current epoch.

The unseated entrants that exit were never activated. -/
theorem activeNotWithdrawable_processRegistryUpdates {fork : Fork} (pq : .pq ≤ fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {a b : BeaconState preset fork} (computed : processRegistryUpdates config a = .ok b) :
    b.slot = a.slot ∧ (ActiveNotWithdrawable a → ActiveNotWithdrawable b) := by
  unfold processRegistryUpdates at computed
  simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨pruned, pruneOk, updated, passOk, seated, seatOk, exitOk⟩ := computed
  have prune : SettledKept a pruned := by
    unfold pruneAttesterRecords at pruneOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp pruneOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact .of_validators rfl rfl
  have pass : SettledKept pruned updated :=
    foldlM_ok_invariant (SettledKept pruned)
      (fun _ _ _ held step => held.trans (settledKept_updateRegistryEntryElectra pq delay step))
      (.refl _) passOk
  have unseated : SettledKept seated b := by
    have exits := exitUnseatedEntrants_unactivated exitOk
    refine .of_each (mutatorEpochFrameLaws.exitUnseatedEntrants exitOk).slot
      fun i w read before => ?_
    have inside : i < seated.validators.data.size := by
      have := (Array.getElem?_eq_some_iff.mp read).1
      have := exits.1
      omega
    obtain ⟨x, later, activation, rest⟩ :=
      exits.2 i (seated.validators.data[i]) (Array.getElem?_eq_getElem inside)
    rw [read, Option.some.injEq] at later
    subst later
    rcases rest with same | ⟨far, -⟩
    · rw [same]
      exact before _ (Array.getElem?_eq_getElem inside)
    · exact settled_of_far (activation.trans far) _
  exact (prune.trans (pass.trans ((settledKept_seatBooked
    (processSeatUpdates_seatBooked seatOk)).trans unseated)))

/-- From PQ, a pending deposit keeps the order.

A top-up credits a balance and may book a seat, and a new validator is not yet active. -/
private theorem settledKept_applyPendingDepositPq {fork : Fork} {pq : .pq ≤ fork}
    {deposit : PendingDeposit} {a b : BeaconState preset fork}
    (computed : applyPendingDepositPq config checks a pq deposit = .ok b) : SettledKept a b := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    exact applyTopUp_of SettledKept SettledKept.refl (fun one two => one.trans two)
      (fun raise => .of_validators (by rw [increaseBalance_validators raise])
        (by obtain ⟨_, set⟩ := increaseBalance_ok raise; exact setBalance_slot set))
      (fun move => settledKept_moveToAttestingSet move)
      (fun _ _ => .of_validators rfl rfl) top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest
    exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
  have pushed := addValidatorToRegistry_validators_eq_push add
  have addedSlot := (activeStep_addValidatorToRegistry add).1
  -- The new validator has no activation epoch, so it is active in no epoch.
  have grown : SettledKept a added := by
    refine .of_each addedSlot fun i w read before => ?_
    rw [pushed, Array.getElem?_push] at read
    split at read
    · rw [Option.some.injEq] at read
      subst read
      exact settled_of_far rfl _
    · exact before w read
  have far : v.activationEpoch = FAR_FUTURE_EPOCH := by
    have read := getValidator_eq_ok_iff.mp found
    rw [pushed, (getIndexForNewValidator_ok_iff.mp indexOk).2] at read
    simp only [Array.getElem?_push_size, Option.some.injEq] at read
    rw [← read]
    rfl
  refine grown.trans ?_
  split at branch
  · simp only [pure, Except.pure, Except.ok.injEq] at branch
    subst branch
    exact .of_validators rfl rfl
  simp only [bind_ok_iff, liftAccessor_ok] at branch
  obtain ⟨_, _, set⟩ := branch
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact .put inside fun _ => settled_of_far (by exact far) _

/-- From PQ, the pending deposits keep `ActiveNotWithdrawable`. -/
theorem activeNotWithdrawable_processPendingDepositsAtFork {fork : Fork} (pq : .pq ≤ fork)
    {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks a electra = .ok b) :
    b.slot = a.slot ∧ (ActiveNotWithdrawable a → ActiveNotWithdrawable b) := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (applyOne := fun s => applyPendingDepositPq config checks s pq)
    SettledKept SettledKept.refl (fun one two => one.trans two)
    (fun step => settledKept_applyPendingDepositPq step)
    (fun _ _ _ => .of_validators rfl rfl) computed

/-- Withdrawals debit at most their amounts, and credit nothing.

From Gloas a withdrawal to a builder lowers the balance of the builder, so it debits nothing. -/
theorem withdrawal_debit_bound {fork : Fork} (s t : BeaconState preset fork)
    (withdrawals : Array Withdrawal) (ok : applyWithdrawals s withdrawals = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤
      ((withdrawals.toList.filter fun w =>
        !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)).map
          fun w => w.amount.toNat).sum := by
  have one {s t : BeaconState preset fork} (w : Withdrawal)
      (ok : applyWithdrawal s w = .ok t) :
      balanceCredits s t = 0 ∧ balanceDebits s t ≤
        if !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex) then
          w.amount.toNat else 0 := by
    obtain ⟨_, ⟨named, _, rfl⟩ | ⟨other, lowered⟩⟩ := applyWithdrawal_cases ok
    · simp [balanceCredits, balanceDebits, actualBalanceAt, BeaconState.putBuilder]
    · have kept : (!(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)) = true := by
        by_cases gloas : .glamsterdam ≤ fork <;> simp_all
      simp only [kept, ↓reduceIte]
      exact debits_decrease lowered
  have fold (ws : List Withdrawal) (s t : BeaconState preset fork)
      (ok : ws.foldlM applyWithdrawal s = .ok t) :
      balanceCredits s t = 0 ∧
        balanceDebits s t ≤ ((ws.filter fun w =>
          !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)).map
            fun w => w.amount.toNat).sum ∧
        t.balances.data.size = s.balances.data.size := by
    induction ws generalizing s with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons w ws ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      have a := one w first
      have b := ih u last
      have sizes := (sameSizes_applyWithdrawal first).2
      have credits := credits_triangle s u t b.2.2
      have debits := debits_triangle s u t sizes.symm
      refine ⟨by omega, ?_, b.2.2.trans sizes⟩
      rw [List.filter_cons]
      split <;> rename_i kept
      · simp only [kept, ↓reduceIte] at a
        simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [kept, Bool.false_eq_true, ↓reduceIte] at a
        omega
  exact (fold withdrawals.toList s t (by simpa [applyWithdrawals,
    ← Array.foldlM_toList] using ok)).imp_right And.left

theorem excess_queue_debit {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (i : ValidatorIndex) (balance : Gwei)
    (read : getBalance s i = .ok balance)
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤
      (balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  -- The balance that the run reads is the balance given.
  obtain rfl : run.balance = balance := Except.ok.inj (run.balanceOk.symm.trans read)
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · have decreased : decreaseBalance s i
        (run.balance - preset.MIN_ACTIVATION_BALANCE) = .ok run.lowered := by
      simp only [decreaseBalance, read, bind, Except.bind]
      have eq : saturatingSub run.balance (run.balance - preset.MIN_ACTIVATION_BALANCE) =
          preset.MIN_ACTIVATION_BALANCE := by
        apply UInt64.toNat_inj.mp
        rw [toNat_saturatingSub, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
        have := UInt64.lt_iff_toNat_lt.mp above
        omega
      simpa [eq] using run.loweredOk above
    have bounds := debits_decrease decreased
    have balances : run.result.balances = run.lowered.balances := by
      rw [run.balances_result, ite_eq_left above]
    simpa [balanceCredits, balanceDebits, actualBalanceAt, balances,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)] using bounds
  · have balances : run.result.balances = s.balances := by
      rw [run.balances_result, ite_eq_right above]
    simp [balanceCredits, balanceDebits, actualBalanceAt, balances]

/-- The crossing queues balance instead of losing it; the debit is counted before later credits. -/
theorem electra_upgrade_debit (s : BeaconState preset .dencun) (t : BeaconState preset .pectra)
    (ok : upgradeToElectra config s = .ok t) :
    (∑ i ∈ Finset.range t.balances.data.size,
      (actualBalanceAt ⟨.pectra, t⟩ i - actualBalanceAt ⟨.dencun, s⟩ i)) = 0 ∧
    (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨.dencun, s⟩ i - actualBalanceAt ⟨.pectra, t⟩ i)) ≤
      ((t.pendingDeposits (by decide)).data.toList.map fun d => d.amount.toNat).sum := by
  let queued (s : BeaconState preset .pectra) :=
    ((s.pendingDeposits (by decide)).data.toList.map fun d => d.amount.toNat).sum
  let bound (s t : BeaconState preset .pectra) :=
    t.balances.data.size = s.balances.data.size ∧ balanceCredits s t = 0 ∧
      balanceDebits s t + queued s ≤ queued t
  -- Each upgrade pass pays for its debit by appending the same amount to the queue.
  have excess (s t : BeaconState preset .pectra) (i : ValidatorIndex)
      (ok : queueExcessActiveBalance s (by decide) i = .ok t) : bound s t := by
    obtain ⟨run, _⟩ := queueExcessActiveBalance_steps ok
    have bounds := excess_queue_debit s t (by decide) i run.balance run.balanceOk ok
    obtain ⟨_, added, queue, amount⟩ := queueExcessActiveBalance_balance run.balanceOk ok
    have sum : queued t = queued s + (added.map fun d => d.amount.toNat).sum := by
      simp only [queued, queue, List.map_append, List.sum_append]
    have minimum : (min run.balance preset.MIN_ACTIVATION_BALANCE).toNat ≤
        preset.MIN_ACTIVATION_BALANCE.toNat := by
      rw [UInt64.toNat_min]
      exact Nat.min_le_right _ _
    exact ⟨(sameSizes_queueExcessActiveBalance ok).2, bounds.1, by omega⟩
  have pre (s t : BeaconState preset .pectra) (i : ValidatorIndex)
      (ok : queuePreActivation s (by decide) i = .ok t) : bound s t := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨v, _, b, read, pending, appended, u, setBalance, w, setValidator, rfl⟩ := ok
    have decreased : decreaseBalance s i b = .ok u := by
      simpa [decreaseBalance, read, bind, Except.bind, saturatingSub] using setBalance
    have bounds := debits_decrease decreased
    have size := (sameSizes_decreaseBalance decreased).2
    obtain ⟨_, rfl⟩ := setValidator_ok setValidator
    have sum : (pending.data.toList.map fun d => d.amount.toNat).sum = queued s + b.toNat := by
      rw [appendWithinLimit_data appended]
      simp [queued]
    refine ⟨size, bounds.1, ?_⟩
    change balanceDebits s u + queued s ≤ _
    change balanceDebits s u + queued s ≤
      (pending.data.toList.map fun d => d.amount.toNat).sum
    omega
  have compound (s t : BeaconState preset .pectra) (i : Nat)
      (ok : queueCompoundingExcess s (by decide) i = .ok t) : bound s t := by
    unfold queueCompoundingExcess at ok
    split at ok
    · split at ok
      · exact excess s t _ (liftAccessor_ok.mp ok)
      · cases ok
        simp [bound, balanceCredits, balanceDebits]
    · cases ok
      simp [bound, balanceCredits, balanceDebits]
  have fold {α : Type} (f : BeaconState preset .pectra → α →
      Except TransitionError (BeaconState preset .pectra))
      (step : ∀ s t a, f s a = .ok t → bound s t)
      (xs : List α) (s t : BeaconState preset .pectra)
      (ok : xs.foldlM f s = .ok t) : bound s t := by
    induction xs generalizing s with
    | nil => cases ok; simp [bound, balanceCredits, balanceDebits]
    | cons x xs ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      have a := step s u x first
      have b := ih u last
      have credits := credits_triangle s u t b.1
      have debits := debits_triangle s u t a.1.symm
      exact ⟨b.1.trans a.1, by omega, by omega⟩
  simp only [upgradeToElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨activationExit, _, earliestExit, _, exitChurn, _, consolidationChurn, _,
    u, first, last⟩ := ok
  have firstBound := fold _ pre _ _ u first
  have lastBound := fold _ compound _ u t last
  have trans {s u t : BeaconState preset .pectra} (a : bound s u) (b : bound u t) :
      bound s t := by
    have credits := credits_triangle s u t b.1
    have debits := debits_triangle s u t a.1.symm
    exact ⟨b.1.trans a.1, by omega, by omega⟩
  have combined := trans firstBound lastBound
  have before : ¬ Fork.pectra ≤ Fork.dencun := by decide
  simpa [bound, queued, balanceCredits, balanceDebits, actualBalanceAt,
    carryFields, carryList, before] using combined.2

end EthLib.Consensus
