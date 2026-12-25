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
    Except TransitionError (List RewardsAndPenalties) := do
  if getCurrentEpoch s = GENESIS_EPOCH then return []
  if altair : .altair ≤ fork then
    (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM (getFlagIndexDeltas config s altair)
  else
    let early := Nat.lt_of_not_le altair
    return [← getSourceDeltas s early, ← getTargetDeltas s early,
      ← getHeadDeltas s early, ← getInclusionDelayDeltas s early]

/-- Both recipient credits are included, also when proposer and whistleblower coincide. -/
theorem initial_slashing_bounds
    -- The states before and after, the slashed index, the optional whistleblower and a validator.
    {fork : Fork} (s t : BeaconState preset fork)
    (i : ValidatorIndex) (whistleblower : Option ValidatorIndex) (v : Validator)
    -- The validator at index `i` of `s` is `v`.
    (found : getValidator s i = .ok v)
    -- Slashing that validator on `s` succeeds with the state `t`.
    (ok : slashValidator config s i whistleblower = .ok t) :
    -- The balances fall in all by at most the effective balance of `v` over the penalty quotient.
    balanceDebits s t ≤ v.effectiveBalance.toNat /
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
    -- They rise in all by at most that effective balance over the whistleblower reward quotient.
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
  have tail := credits_increase run.whistleblowerPaidOk
  have firstCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_increaseBalance run.raisedOk).2
  have firstDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_decreaseBalance run.loweredOk).2.symm
  have secondCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.raised run.whistleblowerPaid
      (sameSizes_increaseBalance run.whistleblowerPaidOk).2
  have secondDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.raised run.whistleblowerPaid
      ((sameSizes_increaseBalance run.raisedOk).2.trans
        (sameSizes_decreaseBalance run.loweredOk).2).symm
  have leftReward : (run.validator.effectiveBalance /
      (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
        (run.validator.effectiveBalance /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat -
            run.reward.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr shareLe)
  have bound : balanceDebits { run.marked with slashings := run.slashings } run.whistleblowerPaid ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT).toNat ∧
      balanceCredits { run.marked with slashings := run.slashings } run.whistleblowerPaid ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat := by
    dsimp only at firstCredits firstDebits secondCredits secondDebits ⊢
    omega
  have finalBalance : t.balances = run.whistleblowerPaid.balances := by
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
    -- From PQ the base rewards read all active stake, and an orbit attester's is scaled.
    let total ← liftAccessor (getBaseRewardTotal config s)
    let attesters ← liftAccessor (getAttestingIndices s att)
    let (_, numerator) ← attesters.foldlM
      (addAttesterFlags s total earned att.data.target.epoch) (participation, 0)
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
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have same : run.result.balances = run.raised.balances := congrArg (·.balances) run.result_writes
    refine ⟨(run.numerator /
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)).toNat,
      ?_, ?_⟩
    · simp only [attestationCredit, altair, ↓reduceDIte, liftAccessor, run.earnedOk, run.totalOk,
        run.attestersOk, Except.mapError, bind, Except.bind, run.foldedOk]
      rfl
    · have bounds := credits_increase run.raisedOk
      have kept : (setEpochParticipation s
          (att.data.target.epoch == getCurrentEpoch s) run.updated).balances = s.balances := by
        rw [setEpochParticipation_eq]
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
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, added⟩ |
    ⟨-, pushed, addOk, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
  · simp [balanceCredits, balanceDebits]
  · have bounds := credits_increase added
    exact ⟨bounds.2, bounds.1.le⟩
  · exact append (addValidatorToRegistry_push addOk «matches»).2
  -- From PQ an exit at once writes only the exit of the validator just added.
  · exact append (by
      rw [(exitAtOnce_spec addOk position read written).2.1]
      exact (addValidatorToRegistry_push addOk «matches»).2)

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

/-- One pending deposit leaves the balances, raises one balance, or appends one, up to a frame.

From PQ a new validator may then register, which writes no balance. -/
private def DepositStep {fork : Fork} (s : BeaconState preset fork) (d : PendingDeposit)
    (t : BeaconState preset fork) : Prop :=
  BalancesFrame s t ∨
    (∃ (index : ValidatorIndex) (u : BeaconState preset fork),
      increaseBalance s index d.amount = .ok u ∧ BalancesFrame u t) ∨
    ∃ u pubkey xmssPubkey vrfRoot, addValidatorToRegistry s pubkey d.withdrawalCredentials d.amount
      xmssPubkey vrfRoot = .ok u ∧ BalancesFrame u t

private theorem depositStep_applyPendingDeposit {fork : Fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (ok : applyPendingDeposit config checks s d = .ok t) :
    DepositStep s d t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨index, raised⟩ |
    ⟨-, added, addedOk, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨index, t, raised, rfl, rfl⟩)
  · exact .inr (.inr ⟨t, _, _, _, addedOk, rfl, rfl⟩)
  -- From PQ an exit at once writes only the exit of the validator just added.
  · exact .inr (.inr ⟨added, _, _, _, addedOk, (exitAtOnce_spec addedOk position read written).2.1,
      balancesFrame_setValidator written |>.2⟩)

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
  rcases step with frame | ⟨index, u, raised, frame⟩ | ⟨u, _, _, _, added, frame⟩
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

/-- A fold of deposit steps raises few balances, by at most the amounts of its deposits. -/
private theorem deposit_steps_rises {fork : Fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    -- Each application of a deposit is a deposit step.
    (stepOk : ∀ {a b : BeaconState preset fork} {d : PendingDeposit},
      applyOne a d = .ok b → DepositStep a d b)
    -- The registry and the balances of `s` have one entry for each validator.
    (ds : List PendingDeposit) (s t : BeaconState preset fork) (hm : BalancesMatch s)
    -- Folding the deposits `ds` from `s` gives `t`.
    (ok : ds.foldlM applyOne s = .ok t) :
    -- No balance falls from `s` to `t`.
    balanceDebits s t = 0 ∧
      -- The balances rise by at most the amounts of the deposits.
      balanceCredits s t ≤ (ds.map fun d => d.amount.toNat).sum ∧
      -- The balances do not shrink.
      s.balances.data.size ≤ t.balances.data.size ∧
      -- At most one balance rises for each deposit.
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

/-- A pass whose every deposit is a deposit step raises few balances, by at most what it uses. -/
private theorem pending_deposit_rises_of
    -- The states before and after the pass.
    {fork : Fork} (s t : BeaconState preset fork)
    -- The state `s` has one balance for each validator.
    («matches» : BalancesMatch s)
    -- The fork is Electra or later, so the state holds pending deposits.
    (electra : .pectra ≤ fork)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (stepOk : ∀ {a b : BeaconState preset fork} {d : PendingDeposit},
      applyOne a d = .ok b → DepositStep a d b)
    -- The pass of pending deposits on `s` succeeds with the state `t`.
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    -- No balance falls.
    balanceDebits s t = 0 ∧
      -- The balances rise in all by at most the amount that leaves the pending deposits.
      balanceCredits s t ≤ consumedDeposits s t electra ∧
      -- The positions whose balance rises number at most the limit of pending deposits per epoch.
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  have bounds := deposit_steps_rises stepOk run.applied s run.next «matches» run.applies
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

/-- From Izar, the pending deposits raise few balances, by at most what they use.

Each deposit creates one validator, and an epoch applies a bounded number of them. -/
private theorem pending_deposit_rises_izar {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s) (electra : .pectra ≤ fork)
    (ok : processPendingDepositsIzar s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra ∧
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR.toNat := by
  obtain ⟨slot, applied, pending, -, fold, rest, rfl⟩ := processPendingDepositsIzar_ok ok
  have bounds := deposit_steps_rises (fun added => .inr (.inr ⟨_, _, _, _, added, rfl, rfl⟩))
    _ s applied «matches» fold
  -- The queue is the ready deposits, then the queue that stays.
  have consumed : consumedDeposits s { applied with pendingDeposits := fun _ => pending } electra =
      ((readyPendingDeposits s electra slot).map fun d => d.amount.toNat).sum := by
    unfold consumedDeposits
    rw [← readyPendingDeposits_append (electra := electra) (finalizedSlot := slot), rest]
    simp only [List.map_append, List.sum_append]
    omega
  rw [consumed]
  exact ⟨bounds.1, bounds.2.1, bounds.2.2.2.trans (List.length_take_le _ _)⟩

/-- At every fork, the executed pending-deposit stage raises few balances.

Izar has a limit of its own on the pending deposits of an epoch. -/
theorem pending_deposit_rises_atFork {fork : Fork} (s t : BeaconState preset fork)
    -- The registry and the balances of `s` have one entry for each validator.
    («matches» : BalancesMatch s)
    -- The state is at Electra or later.
    (electra : .pectra ≤ fork)
    -- The pending-deposits stage of the fork takes `s` to `t`.
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    -- No balance falls, and the balances rise by at most the deposits that the stage consumed.
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra ∧
      -- The number of balances that rise is at most the limit of pending deposits per epoch.
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          -- From Izar that limit is the one of Izar.
          (if .pq ≤ fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR
            else preset.MAX_PENDING_DEPOSITS_PER_EPOCH).toNat := by
  unfold processPendingDepositsAtFork at ok
  split at ok
  · rename_i pq
    rw [ite_eq_left pq]
    exact pending_deposit_rises_izar s t «matches» electra ok
  · rename_i before
    rw [ite_eq_right before]
    exact pending_deposit_rises s t «matches» electra ok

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

/-- Every active, unslashed validator cannot withdraw in the next epoch. -/
def ActiveNotWithdrawable {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.slashed = false →
    isActiveValidator v (getCurrentEpoch s) = true → getCurrentEpoch s + 1 < v.withdrawableEpoch

/-- The pass moves at most the effective balance of each consumed, unslashed source.

Its credits and its debits are each at most that amount. -/
theorem consolidation_transfer_bound {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (ok : processPendingConsolidations s electra = .ok t) :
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
      obtain ⟨v, found, branch⟩ := passPendingConsolidations_steps ok
      have found' : x.validators.data[c.sourceIndex.toNat]? = some v :=
        getValidator_eq_ok_iff.mp found
      rcases branch with ⟨slashed, _, n, rest, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩ |
        ⟨notSlashed, ready, balance, lowered, raised, _, n, -, lower, raise, rest, ⟨⟩⟩
      · have later := ih x n slot frame rest
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
          slashedCost frame found' slashed, Nat.zero_add]
        exact ⟨Nat.succ_le_succ later.1, later.2⟩
      · simp [balanceCredits, balanceDebits]
      have kept := (increaseBalance_validators raise).trans (decreaseBalance_validators lower)
      have raisedSlot : raised.slot = s.slot := by
        obtain ⟨_, setLower⟩ := decreaseBalance_ok lower
        obtain ⟨_, setRaise⟩ := increaseBalance_ok raise
        rw [setBalance_slot setRaise, setBalance_slot setLower, slot]
      -- Transfers keep the registry, so the credited state stays framed by the start.
      have raisedFrame : Frame raised := by
        intro i
        rw [kept]
        exact frame i
      have later := ih raised n raisedSlot raisedFrame rest
      have lo := debits_decrease lower
      have up := credits_increase raise
      have size1 := (sameSizes_decreaseBalance lower).2
      have size2 := (sameSizes_increaseBalance raise).2
      have firstCredits := credits_triangle x lowered raised size2
      have firstDebits := debits_triangle x lowered raised size1.symm
      have nextCredits := credits_triangle x raised t later.2.1
      have nextDebits := debits_triangle x raised t (size2.trans size1).symm
      have cap : (min balance v.effectiveBalance).toNat ≤ v.effectiveBalance.toNat := by
        rw [UInt64.toNat_min]
        exact Nat.min_le_right _ _
      have head := movedCost frame found' notSlashed ready
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, head]
      exact ⟨by simpa using Nat.succ_le_succ later.1,
        later.2.1.trans (size2.trans size1), by omega, by omega⟩
  obtain ⟨-, passed, read, left, pass', queue, rfl⟩ := processPendingConsolidations_eq ok
  have facts := pass _ s passed read rfl (fun _ => .inl rfl) pass'
  have count : (s.pendingConsolidations electra).data.size - left.data.size = read := by
    have le := facts.1
    simp only [Array.length_toList] at le
    rw [queue, Array.size_extract]
    omega
  refine ⟨?_, ?_⟩
  · simpa only [consumedConsolidations, count, balanceCredits, actualBalanceAt]
      using facts.2.2.1
  · simpa only [consumedConsolidations, count, balanceDebits, actualBalanceAt]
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

/-- An update of one registry entry keeps the order, when activations land after its epoch.

It queues a validator, which keeps its epochs, or ejects an active one.

Or it activates one at the given epoch, after the current one.

An ejected validator exits after the current epoch, and can withdraw a positive delay later. -/
private theorem settledKept_updateRegistryEntryElectra {fork : Fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {a b : BeaconState preset fork} {activation : Epoch} {position : Nat}
    (late : (getCurrentEpoch a).toNat < activation.toNat)
    (computed : updateRegistryEntryElectra config activation a position = .ok b) :
    SettledKept a b := by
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
    have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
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
  -- An activation lands after the current epoch, so the validator is not yet active.
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp computed)
    exact .put inside fun _ => settled_of_late late
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl _

/-- From Electra, the registry updates keep `ActiveNotWithdrawable` when the delay is positive.

They activate validators only at the activation epoch, after the current one. -/
theorem activeNotWithdrawable_processRegistryUpdates {fork : Fork} (pq : .pq ≤ fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {a b : BeaconState preset fork} (computed : processRegistryUpdates config a = .ok b) :
    b.slot = a.slot ∧ (ActiveNotWithdrawable a → ActiveNotWithdrawable b) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  unfold processRegistryUpdates at computed
  simp only [electra, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
    at computed
  obtain ⟨activation, activationOk, computed⟩ := computed
  have late : (getCurrentEpoch a).toNat < activation.toNat := by
    have := (computeActivationExitEpoch_ok_iff.mp activationOk).2
    omega
  exact foldlM_ok_invariant (SettledKept a)
    (fun c _ _ held step => held.trans (settledKept_updateRegistryEntryElectra delay
      (by have : getCurrentEpoch c = getCurrentEpoch a := by
            simp only [getCurrentEpoch, held.1]
          rw [this]; exact late) step))
    (.refl _) computed

/-- A new validator keeps the order: it has no activation epoch, so it is active in no epoch. -/
private theorem settledKept_addValidatorToRegistry {fork : Fork} {a b : BeaconState preset fork}
    {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey}
    {vrfRoot : VRFRoot}
    (add : addValidatorToRegistry a pubkey credentials amount xmssPubkey vrfRoot = .ok b) :
    SettledKept a b := by
  refine .of_each (activeStep_addValidatorToRegistry add).1 fun i w read before => ?_
  rw [addValidatorToRegistry_validators_eq_push add, Array.getElem?_push] at read
  split at read
  · rw [Option.some.injEq] at read
    subst read
    exact settled_of_far rfl _
  · exact before w read

/-- From PQ, the pending deposits keep `ActiveNotWithdrawable`. -/
theorem activeNotWithdrawable_processPendingDepositsAtFork {fork : Fork} (pq : .pq ≤ fork)
    {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks a electra = .ok b) :
    b.slot = a.slot ∧ (ActiveNotWithdrawable a → ActiveNotWithdrawable b) := by
  rw [processPendingDepositsAtFork_of_pq _ _ _ _ pq] at computed
  exact processPendingDepositsIzar_of SettledKept SettledKept.refl (fun one two => one.trans two)
    (fun add => settledKept_addValidatorToRegistry add)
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
    rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
    · simp [bound, balanceCredits, balanceDebits]
    · exact excess s t _ queueOk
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
