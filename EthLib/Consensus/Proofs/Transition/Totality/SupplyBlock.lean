module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.ParticipationFrames
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair
import EthLib.Consensus.Proofs.Transition.Totality.Supply
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: a block raises the supply by its deposits and its rewards

The supply is the balances plus, from Electra, the pending deposits.

A block raises it in four ways:

- It brings in the amounts of its deposits and of its deposit requests.
- A slashing moves at most the whistleblower reward into the balances, beyond its penalty.
- From Altair, the proposer earns at most the rise of the weight of the flags, over 448.
  - Each flag of each validator is newly set at most once in the previous and the current epoch.
- The sync committee members that sign earn a fixed reward, and the proposer a share of it.

Every other step of a block moves balances out of the supply, or within it.

With the effective balances within a budget, the cap on the rewards reads only the budget.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The Gwei that the deposits and the deposit requests of a block body bring in.

Deposits come with the block before Heze.

Deposit requests come with the block from Electra, and with the payload of its parent from Gloas.

From Izar a block applies no deposit request, so there the amount is only an upper bound. -/
def blockDepositAmount (body : BeaconBlockBody preset fork) : Nat :=
  (if before : fork < .hegota then
    ((body.deposits before).data.toList.map (·.data.amount.toNat)).sum
  else 0) +
  (if gloas : .glamsterdam ≤ fork then
    ((body.parentExecutionRequests gloas).deposits.data.toList.map (·.amount.toNat)).sum
  else if electra : .pectra ≤ fork then
    ((body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
      (·.amount.toNat)).sum
  else 0)

/-- From Altair, the base reward of one increment at the base reward total of a state.

Before PQ that total is the total active balance; from PQ it adds the reserve.

It is zero outside the sync forks, and when the total or the reward cannot be computed. -/
def blockPerIncrement (preset : Preset) (config : Config) (state : BeaconState preset fork) :
    Nat :=
  if .altair ≤ fork then
    match getBaseRewardTotal config state with
    | .ok total =>
      match getBaseRewardPerIncrement preset total with
      | .ok perIncrement => perIncrement.toNat
      | .error _ => 0
    | .error _ => 0
  else 0

/-- The three participation flags weigh 54 before PQ and 56 from PQ (`cf229747e`). -/
def flagWeightTotal (fork : Fork) : Nat := if .pq ≤ fork then 56 else 54

/-- The weighted base reward of each flag set, for one validator. -/
def flagValue (fork : Fork) (flags : ParticipationFlags) (base : Nat) : Nat :=
  ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
    if hasFlag flags flag.val.toUInt64 then base * (participationFlagWeight fork flag).toNat
    else 0).sum

/-- The weighted base rewards of the flags set in a list, over its first `count` positions.

Position `j` weighs its flags by the base reward `base j`.

A position past the end of the list weighs nothing. -/
def flagSumOf (base : Nat → Nat) (count : Nat) (participation : EpochParticipation preset fork) :
    Nat :=
  ((List.range count).map fun j =>
    ((participation.data[j]?).map (flagValue fork · (base j))).getD 0).sum

/-- From Altair, the weight of the participation flags of a state, at a base reward per increment.

It is zero before Altair. -/
def flagRewardWeight (preset : Preset) (perIncrement : Nat) (state : BeaconState preset fork) :
    Nat :=
  if altair : .altair ≤ fork then
    -- Count the whole increments of the effective balance of a validator.
    --
    -- Its base reward is that count times the given base reward per increment.
    let base (j : Nat) : Nat :=
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement
    -- The weight sums over the positions of the registry, in the previous and the current epoch.
    --
    -- Each flag set counts the base reward of its validator times the weight of the flag.
    flagSumOf base state.validators.data.size (state.previousEpochParticipation altair) +
      flagSumOf base state.validators.data.size (state.currentEpochParticipation altair)
  else 0

/-- From PQ, what the orbit of an epoch adds to the base reward of a position: its uplift.

An orbit attester's flags read its base reward times `C / K`, rounded down.

`C` is the candidate count of the set and `K` the size of its orbit (`get_attester_base_reward`).

The orbit adds the uplift `base j * C / K - base j` on top of the base reward `base j`.

So the two together are `max (base j) (base j * C / K)`.

At `C ≤ K` the orbit adds nothing.

It adds nothing before PQ, outside the orbit, and when the set cannot be read. -/
def orbitBase (state : BeaconState preset fork) (epoch : Epoch) (base : Nat → Nat) (j : Nat) :
    Nat :=
  if pq : .pq ≤ fork then
    match getAttestingSet state pq epoch with
    | .ok attestingSet =>
      if attestingSet.orbit.data.any (·.toNat == j) then
        base j * attestingSet.orbitCandidateCount.toNat / attestingSet.orbit.data.size - base j
      else 0
    | .error _ => 0
  else 0

/-- From PQ, the weight of the orbit's participation flags of a state.

It reads a given base reward per increment.

Each flag set at an orbit position counts the part that the orbit adds to its base reward.

The previous epoch reads the orbit of the previous epoch, and the current epoch its own.

It is zero before PQ. -/
def orbitFlagWeight (preset : Preset) (perIncrement : Nat) (state : BeaconState preset fork) :
    Nat :=
  if pq : .pq ≤ fork then
    let base (j : Nat) : Nat :=
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement
    flagSumOf (orbitBase state (getPreviousEpoch state) base) state.validators.data.size
        (state.previousEpochParticipation (Nat.le_trans (by decide) pq)) +
      flagSumOf (orbitBase state (getCurrentEpoch state) base) state.validators.data.size
        (state.currentEpochParticipation (Nat.le_trans (by decide) pq))
  else 0

/-- From PQ, a bound on the weight of the orbit's flags of a state.

It reads the base reward of one increment of the state.

Each member of the orbit of each recent epoch counts the uplift of its base reward once per flag.

The uplift is its base reward times `C / K`, less the base reward that the flags already count.

The flags weigh 56 from PQ.

It is zero before PQ. -/
def orbitFlagBound (preset : Preset) (config : Config) (state : BeaconState preset fork) : Nat :=
  if pq : .pq ≤ fork then
    let base (j : Nat) : Nat := effectiveAt ⟨fork, state⟩ j /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * blockPerIncrement preset config state
    let ofEpoch (epoch : Epoch) : Nat :=
      match getAttestingSet state pq epoch with
      | .ok attestingSet =>
        (attestingSet.orbit.data.toList.map fun i =>
          base i.toNat * attestingSet.orbitCandidateCount.toNat /
            attestingSet.orbit.data.size - base i.toNat).sum * 56
      | .error _ => 0
    ofEpoch (getPreviousEpoch state) + ofEpoch (getCurrentEpoch state)
  else 0

/-- From PQ, the gross bound on the orbit's flags.

Each member counts its whole scaled base reward once per flag.

It does so as if the flags did not already count its base reward.

It is at least `orbitFlagBound` (`orbitFlagBound_le_gross`). -/
def orbitFlagBoundGross (preset : Preset) (config : Config) (state : BeaconState preset fork) :
    Nat :=
  if pq : .pq ≤ fork then
    let base (j : Nat) : Nat := effectiveAt ⟨fork, state⟩ j /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * blockPerIncrement preset config state
    let ofEpoch (epoch : Epoch) : Nat :=
      match getAttestingSet state pq epoch with
      | .ok attestingSet =>
        (attestingSet.orbit.data.toList.map fun i =>
          base i.toNat * attestingSet.orbitCandidateCount.toNat /
            attestingSet.orbit.data.size).sum * 56
      | .error _ => 0
    ofEpoch (getPreviousEpoch state) + ofEpoch (getCurrentEpoch state)
  else 0

/-- The uplift bound on the orbit's flags is at most the gross one. -/
theorem orbitFlagBound_le_gross (state : BeaconState preset fork) :
    orbitFlagBound preset config state ≤ orbitFlagBoundGross preset config state := by
  unfold orbitFlagBound orbitFlagBoundGross
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    -- Each uplift is at most the scaled reward it subtracts from.
    refine Nat.add_le_add ?_ ?_ <;> cases getAttestingSet state pq _ <;> simp only <;>
      first
        | exact Nat.le_refl _
        | exact Nat.mul_le_mul_right 56 (sum_map_le_sum_map fun _ _ => Nat.sub_le _ _)
  · simp only [pq, ↓reduceDIte, Nat.le_refl]

/-- From Altair, a bound on the rewards that a block pays for its sync aggregate.

It reads the base reward of one increment at the total active balance of the state.

Each sync committee member earns at most the participant reward, and the proposer a share.

It is zero outside the sync forks, and when the total or the reward cannot be computed. -/
def syncRewardCap (preset : Preset) (state : BeaconState preset fork) : Nat :=
  if .altair ≤ fork ∧ fork < .izar then
    match getTotalActiveBalance state with
    | .ok total =>
      match getBaseRewardPerIncrement preset total with
      | .ok perIncrement =>
        let participant := total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          perIncrement.toNat * SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat /
            preset.SLOTS_PER_EPOCH.toNat / preset.SYNC_COMMITTEE_SIZE.toNat
        preset.SYNC_COMMITTEE_SIZE.toNat * (participant + participant * PROPOSER_WEIGHT.toNat /
          (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat))
      | .error _ => 0
    | .error _ => 0
  else 0

/-- From Altair, a bound on the rewards that a block pays to its proposer and its sync committee. -/
def blockRewardCap (preset : Preset) (config : Config) (state : BeaconState preset fork) :
    Nat :=
  -- The attestations set each flag of each validator at most once in each of two epochs.
  --
  -- So they pay the proposer at most twice the base rewards of all the validators.
  --
  -- The proposer receives the weighted amount divided by 448.
  --
  -- The flags weigh 54 before PQ and 56 from PQ.
  --
  -- The proposer share divides their sum by 448.
  --
  -- From PQ an orbit attester reads its base reward times `C / K`.
  --
  -- `orbitFlagBound` adds the part above the base reward.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  (2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      blockPerIncrement preset config state * flagWeightTotal fork +
        orbitFlagBound preset config state) / 448 +
    -- The sync aggregate adds its own bound.
    syncRewardCap preset state

/-! ## The supply and its rise -/

section Rise

/-- The balances plus the pending deposits of a state. -/
private def supply (state : BeaconState preset fork) : Nat :=
  balanceSum state + pendingDepositSum state

/-- The quotient of the whistleblower reward at the fork, on natural numbers. -/
private def quotient (preset : Preset) (fork : Fork) : Nat :=
  (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- A step raises the supply by at most an amount, plus a share of the new slashed balances.

The share is the rise of the slashed balances over the whistleblower quotient.

The slashed balances do not fall. -/
private def Rise (amount : Nat) (a b : BeaconState preset fork) : Prop :=
  slashedBalanceSum a ≤ slashedBalanceSum b ∧
    supply b ≤ supply a + amount +
      (slashedBalanceSum b - slashedBalanceSum a) / quotient preset fork

private theorem Rise.refl (a : BeaconState preset fork) : Rise 0 a a :=
  ⟨Nat.le_refl _, by simp⟩

private theorem Rise.trans {one two : Nat} {a b c : BeaconState preset fork}
    (first : Rise one a b) (second : Rise two b c) : Rise (one + two) a c := by
  refine ⟨Nat.le_trans first.1 second.1, ?_⟩
  have floors := Nat.div_add_div_le_add_div (x := slashedBalanceSum b - slashedBalanceSum a)
    (y := slashedBalanceSum c - slashedBalanceSum b) (z := quotient preset fork)
  have sum : slashedBalanceSum b - slashedBalanceSum a +
      (slashedBalanceSum c - slashedBalanceSum b) =
      slashedBalanceSum c - slashedBalanceSum a := by
    have := first.1
    have := second.1
    omega
  rw [sum] at floors
  have := first.2
  have := second.2
  omega

private theorem Rise.mono {small large : Nat} {a b : BeaconState preset fork}
    (rise : Rise small a b) (le : small ≤ large) : Rise large a b :=
  ⟨rise.1, by have := rise.2; omega⟩

/-- A step that keeps the slashed balances and raises the supply by at most an amount. -/
private theorem Rise.of_le {amount : Nat} {a b : BeaconState preset fork}
    (slashings : b.slashings = a.slashings) (le : supply b ≤ supply a + amount) :
    Rise amount a b := by
  have same : slashedBalanceSum b = slashedBalanceSum a := by
    unfold slashedBalanceSum
    rw [slashings]
  refine ⟨Nat.le_of_eq same.symm, ?_⟩
  rw [same, Nat.sub_self, Nat.zero_div, Nat.add_zero]
  exact le

/-- A fold raises the supply by at most the sum of the amounts of its steps. -/
private theorem Rise.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    {amount : α → Nat} (each : ∀ a x b, step a x = .ok b → Rise (amount x) a b)
    {items : List α} {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) :
    Rise ((items.map amount).sum) a b := by
  simpa using foldlM_ok_weighted (fun s c => Rise c a s) amount
    (fun _ x _ _ held ok => held.trans (each _ x _ ok)) (c := 0) (Rise.refl a) computed

/-- A fold of steps that each raise nothing raises nothing. -/
private theorem Rise.foldlM_zero {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → Rise 0 a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) : Rise 0 a b := by
  have := Rise.foldlM (amount := fun _ => 0) each computed
  simpa using this

end Rise

/-! ## Steps that keep the supply -/

section Fixed

/-- A step that keeps the balances, the pending deposits and the slashed balances.

It also keeps the participation flags of both recent epochs. -/
private def Fixed (a b : BeaconState preset fork) : Prop :=
  b.balances = a.balances ∧ b.pendingDeposits = a.pendingDeposits ∧ b.slashings = a.slashings ∧
    b.previousEpochParticipation = a.previousEpochParticipation ∧
    b.currentEpochParticipation = a.currentEpochParticipation

private theorem Fixed.refl (a : BeaconState preset fork) : Fixed a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Fixed.trans {a b c : BeaconState preset fork} (one : Fixed a b)
    (two : Fixed b c) : Fixed a c :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.trans one.2.2.2.2⟩

private theorem Fixed.same {a b : BeaconState preset fork} (fixed : Fixed a b) :
    supply b = supply a := by
  unfold supply balanceSum pendingDepositSum
  rw [fixed.1, fixed.2.1]

private theorem Fixed.rise {a b : BeaconState preset fork} (fixed : Fixed a b) : Rise 0 a b :=
  Rise.of_le fixed.2.2.1 (Nat.le_of_eq fixed.same)

private theorem fixed_setValidator {s t : BeaconState preset fork} {i : ValidatorIndex}
    {v : Validator} (ok : s.setValidator i v = .ok t) : Fixed s t := by
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  exact Fixed.refl _

private theorem fixed_exit {s t : BeaconState preset fork} {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : Fixed s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact Fixed.refl _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    have set := fixed_setValidator set
    exact Fixed.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ set

/-- Starting an exit keeps both lists of flags. -/
theorem flags_exit {s t : BeaconState preset fork} {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : ParticipationKept s t :=
  (fixed_exit ok).2.2.2

private theorem fixed_exitChurn {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {balance : Gwei} {epoch : Epoch}
    (ok : computeExitEpochAndUpdateChurn config s electra balance = .ok (t, epoch)) :
    Fixed s t := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_consolidationChurn {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {balance : Gwei} {epoch : Epoch}
    (ok : computeConsolidationEpochAndUpdateChurn config s electra balance = .ok (t, epoch)) :
    Fixed s t := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_partialWithdrawal {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index validator amount owed = .ok t) :
    Fixed s t := by
  rcases requestPartialWithdrawal_steps ok with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact Fixed.refl _
  · exact (fixed_exitChurn churned).trans ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A withdrawal request exits a validator or queues a partial withdrawal, at every fork. -/
private theorem fixed_withdrawalRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : Fixed s t := by
  unfold processWithdrawalRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact Fixed.refl _)
    | exact fixed_exit (liftAccessor_ok.mp ok)
    | exact fixed_partialWithdrawal ok

private theorem fixed_queueConsolidation {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    Fixed s t := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  exact ((fixed_consolidationChurn run.churned).trans (fixed_setValidator run.writtenOk)).trans
    ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_voluntaryExit {s t : BeaconState preset fork}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t) : Fixed s t :=
  fixed_exit (processVoluntaryExit_initiates ok)

private theorem fixed_blsChange {s t : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : Fixed s t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have set := run.nextOk
  exact fixed_setValidator set

private theorem fixed_header {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    (ok : processBlockHeader s block = .ok t) : Fixed s t := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_randao {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (ok : processRandao config checks s body = .ok t) : Fixed s t := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fixed_eth1 {s t : BeaconState preset fork} {before : fork < .hegota}
    {body : BeaconBlockBody preset fork} (ok : processEth1Data before s body = .ok t) :
    Fixed s t := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩

end Fixed

/-! ## Steps that move the supply -/

section Moves

/-- Writing a balance replaces its old value in the sum of the balances. -/
private theorem balanceSum_putBalance (s : BeaconState preset fork) {i : Nat}
    (inside : i < s.balances.data.size) (v : Gwei) :
    balanceSum (s.putBalance i inside v) + s.balances.data[i].toNat = balanceSum s + v.toNat := by
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := s.balances.data.toList.map (·.toNat)) (i := i)
    (by simpa using inside) v.toNat
  simp only [List.getElem_map, Array.getElem_toList] at this
  exact this

/-- Lowering a balance, down to zero at most, does not raise the sum of the balances. -/
private theorem balanceSum_decreaseBalance_le {s t : BeaconState preset fork}
    {i : ValidatorIndex} {d : Gwei} (ok : decreaseBalance s i d = .ok t) :
    balanceSum t ≤ balanceSum s := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have sum := balanceSum_putBalance s inside (Uint64.saturatingSub s.balances.data[i.toNat] d)
  rw [Uint64.toNat_saturatingSub] at sum
  omega

/-- A deposit at the end of the queue adds its amount to the pending deposits. -/
theorem pendingDepositSum_of_push {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {deposit : PendingDeposit}
    (pushed : (t.pendingDeposits electra).data = (s.pendingDeposits electra).data.push deposit) :
    pendingDepositSum t = pendingDepositSum s + deposit.amount.toNat := by
  unfold pendingDepositSum pendingAmount
  simp [electra, pushed]

/-- A deposit request adds its amount to the pending deposits, or nothing.

From Izar a request that names a legacy key adds nothing. -/
private theorem rise_depositRequest {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : DepositRequest} (ok : processDepositRequest s electra request = .ok t) :
    Rise request.amount.toNat s t := by
  obtain ⟨_, _, shape⟩ := processDepositRequest_fields ok
  have slashings : t.slashings = s.slashings := by rw [shape]
  have summed : balanceSum t = balanceSum s := by
    unfold balanceSum
    rw [shape]
  refine Rise.of_le slashings ?_
  rcases processDepositRequest_unchanged_or_push ok with same | pushed
  · rw [same]
    exact Nat.le_add_right _ _
  unfold supply
  rw [pendingDepositSum_of_push electra pushed, summed]
  simp only [Nat.add_assoc, Nat.le_refl]

/-- Moving the balance above the activation balance to the queue keeps the supply. -/
private theorem rise_queueExcess {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (ok : queueExcessActiveBalance s electra index = .ok t) :
    Rise 0 s t := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess the balance falls by the amount of the new deposit.
  · obtain ⟨inside, lowered⟩ := setBalance_ok (run.loweredOk above)
    have old : s.balances.data[index.toNat] = run.balance := by
      have found := run.balanceOk
      unfold getBalance at found
      simpa [Array.getElem?_eq_getElem inside] using found
    have sum := balanceSum_putBalance s inside preset.MIN_ACTIVATION_BALANCE
    have balances : run.result.balances =
        (s.putBalance index.toNat inside preset.MIN_ACTIVATION_BALANCE).balances := by
      rw [run.balances_result, ite_eq_left above, lowered]
    have pend := pendingDepositSum_of_push (s := s) (t := run.result) electra (by
      rw [run.pendingDeposits_result, ite_eq_left above,
        appendWithinLimit_data (run.pendingOk above)])
    refine Rise.of_le (by rw [run.result_writes]) (Nat.le_of_eq ?_)
    have low := UInt64.lt_iff_toNat_lt.mp above
    rw [old] at sum
    unfold supply
    rw [pend, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
    have same : balanceSum run.result =
        balanceSum (s.putBalance index.toNat inside preset.MIN_ACTIVATION_BALANCE) := by
      unfold balanceSum
      rw [balances]
    omega
  -- Without an excess the state stays.
  · rw [run.result_of_not_lt above]
    exact Rise.refl _

/-- A consolidation request moves at most an excess balance to the pending deposits. -/
private theorem rise_consolidationRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : Rise 0 s t := by
  have compounding {a b : BeaconState preset fork} {index : ValidatorIndex}
      (switched : switchToCompoundingValidator a electra index = .ok b) : Rise 0 a b := by
    rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact (fixed_setValidator rWrite).rise
    exact (fixed_setValidator run.switchedOk).rise.trans (rise_queueExcess run.queuedOk)
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact Rise.refl _
  · exact compounding switched
  · exact (fixed_queueConsolidation queued).rise

/-- A withdrawal request keeps the pending deposits. -/
theorem pendingDeposits_withdrawalRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t.pendingDeposits = s.pendingDeposits :=
  (fixed_withdrawalRequest ok).2.1

/-- From Izar a consolidation request switches no validator, so it keeps the pending deposits. -/
theorem pendingDeposits_consolidationRequest (izar : .izar ≤ fork) {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    t.pendingDeposits = s.pendingDeposits := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, accepted, -⟩ | ⟨_, _, _, _, _, queued⟩
  · rfl
  · have valid := accepted.valid
    simp [isValidSwitchToCompoundingRequest, izar] at valid
  · exact (fixed_queueConsolidation queued).2.1

/-- Withdrawals lower the balances and keep the pending deposits. -/
private theorem rise_withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) : Rise 0 s t := by
  have withdraw {a b : BeaconState preset fork} {w : Withdrawal}
      (applied : applyWithdrawal a w = .ok b) : Rise 0 a b := by
    have shape := applyWithdrawal_eq applied
    have slashings : b.slashings = a.slashings := by rw [shape]
    have pending : pendingDepositSum b = pendingDepositSum a := by
      unfold pendingDepositSum
      rw [shape]
    refine Rise.of_le slashings ?_
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases applied
    · exact Nat.le_refl _
    · unfold supply
      have := balanceSum_decreaseBalance_le lowered
      omega
  have expected {a b : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals a capella expected = .ok b) : Rise 0 a b := by
    apply applyExpectedWithdrawals_of_setters (Rise 0) Rise.refl
      (fun one two => by simpa using one.trans two) withdraw _ _ _ _ _ _ applied
    all_goals exact fun _ _ => Fixed.rise ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact processWithdrawals_of (Rise 0) (Rise.refl _) (fun _ => expected) ok

/-- The execution part of a block does not raise the supply. -/
private theorem rise_blockExecution {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) : Rise 0 s t :=
  processBlockExecution_of_writes (Rise 0) (Rise.refl _) (fun one two => one.trans two)
    rise_withdrawals (fun _ _ => Fixed.rise ⟨rfl, rfl, rfl, rfl, rfl⟩) ok

/-- Raising a balance adds the amount to the supply, and keeps the slashed balances. -/
private theorem increase_facts {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) :
    t.slashings = s.slashings ∧ supply t = supply s + d.toNat := by
  have summed := balanceSum_increaseBalance ok
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  refine ⟨rfl, ?_⟩
  unfold supply at *
  rw [summed]
  simp only [pendingDepositSum, BeaconState.putBalance]
  omega

/-- Lowering a balance does not raise the supply, and keeps the slashed balances. -/
private theorem decrease_facts {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : t.slashings = s.slashings ∧ supply t ≤ supply s := by
  have lowered := balanceSum_decreaseBalance_le ok
  obtain ⟨_, set⟩ := decreaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  refine ⟨rfl, ?_⟩
  unfold supply at *
  simp only [pendingDepositSum, BeaconState.putBalance] at lowered ⊢
  omega

/-- A slashing pays at most the whistleblower reward, and adds the effective balance it reads.

That reward is the effective balance over the whistleblower quotient. -/
private theorem rise_slashValidator {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config a i whistleblower = .ok b) : Rise 0 a b := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have earlier : Fixed a run.marked :=
    (fixed_exit run.exitedOk).trans (fixed_setValidator run.markedOk)
  have low := decrease_facts run.loweredOk
  have first := increase_facts run.raisedOk
  have second := increase_facts run.whistleblowerPaidOk
  -- Cancelling the payments of builders keeps the supply and the slashed balances.
  have cancelled :
      b.slashings = run.whistleblowerPaid.slashings ∧ supply b = supply run.whistleblowerPaid := by
    rw [done, run.result_writes]
    exact ⟨rfl, rfl⟩
  have share := proposerShare_le run.rewardOk
  -- The slashed balances rise by the effective balance of the validator.
  have readOk := run.slashedOk
  have writeOk := run.slashingsOk
  have nonzero : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := by
    intro zero
    simp [readCircular, zero] at readOk
  simp only [readCircular, nonzero, ↓reduceDIte, Except.ok.injEq] at readOk
  simp only [writeCircularRooted, nonzero, ↓reduceDIte, Except.ok.injEq] at writeOk
  obtain ⟨_, totalNat⟩ := Base.Uint64.addChecked_ok_iff.mp run.totalOk
  have finalSlashings : b.slashings = run.slashings :=
    cancelled.1.trans (second.1.trans (first.1.trans low.1))
  have summed :
      slashedBalanceSum b + run.slashed.toNat = slashedBalanceSum a + run.total.toNat := by
    unfold slashedBalanceSum
    rw [finalSlashings, ← writeOk, ← readOk, ← earlier.2.2.1]
    simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.map_set]
    have moved := sum_set_add (l := run.marked.slashings.elements.toList.map (·.toNat))
      (i := (getCurrentEpoch a % preset.EPOCHS_PER_SLASHINGS_VECTOR).toNat)
      (by simp only [List.length_map, Vector.length_toList]; exact toNat_mod_lt nonzero)
      run.total.toNat
    simpa using moved
  have markedSupply : supply { run.marked with slashings := run.slashings } = supply a := by
    have := earlier.same
    unfold supply at this ⊢
    exact this
  have difference : (run.validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
      (run.validator.effectiveBalance /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat - run.reward.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr share)
  rw [UInt64.toNat_div] at share difference
  refine ⟨by omega, ?_⟩
  have rise : slashedBalanceSum b - slashedBalanceSum a = run.validator.effectiveBalance.toNat := by
    omega
  rw [rise]
  unfold quotient
  have := low.2
  rw [markedSupply] at this
  omega

/-- A new validator keeps the slashed balances and the pending deposits.

It raises the sum of the balances by at most its amount. -/
private theorem add_facts {s t : BeaconState preset fork} {key : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
      balanceSum t ≤ balanceSum s + amount.toNat := by
  have sum := balanceSum_addValidatorToRegistry_le ok
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨rfl, rfl, sum⟩

/-- A deposit of a block raises the supply by at most its amount. -/
private theorem rise_deposit {s t : BeaconState preset fork} {before : fork < .hegota}
    {deposit : Deposit} (ok : processDeposit config checks before s deposit = .ok t) :
    Rise deposit.data.amount.toNat s t := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok ok
  have start : Fixed s { s with eth1DepositIndex := fun _ => next } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  suffices rest : ∀ {u : BeaconState preset fork}, applyDeposit config checks u
      deposit.data.pubkey deposit.data.withdrawalCredentials deposit.data.amount
      deposit.data.signature = .ok t → Rise deposit.data.amount.toNat u t by
    simpa using start.rise.trans (rest applied)
  intro u applied
  have queue {middle : BeaconState preset fork} (electra : .pectra ≤ fork)
      (queued : addPendingDeposit middle electra ⟨deposit.data.pubkey,
        deposit.data.withdrawalCredentials, deposit.data.amount, deposit.data.signature,
        GENESIS_SLOT⟩ = .ok t) :
      t.slashings = middle.slashings ∧
        supply t = supply middle + deposit.data.amount.toNat := by
    simp only [addPendingDeposit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at queued
    obtain ⟨pending, appended, rfl⟩ := queued
    have pend := pendingDepositSum_of_push (s := middle)
      (t := { middle with pendingDeposits := fun _ => pending }) electra
      (appendWithinLimit_data appended)
    refine ⟨rfl, ?_⟩
    unfold supply
    rw [pend]
    simp only [balanceSum]
    omega
  unfold applyDeposit at applied
  split at applied
  · rename_i electra
    unfold applyDepositElectra at applied
    split at applied
    · simp only [bind_ok_iff] at applied
      obtain ⟨_, _, applied⟩ := applied
      split at applied
      · simp only [bind_ok_iff, liftAccessor_ok] at applied
        obtain ⟨middle, added, queued⟩ := applied
        obtain ⟨slashings, pending, balances⟩ := add_facts added
        have pendingSum : pendingDepositSum middle = pendingDepositSum u := by
          unfold pendingDepositSum
          rw [pending]
        have queued := queue electra queued
        refine Rise.of_le (queued.1.trans slashings) ?_
        rw [queued.2]
        unfold supply
        simp only [UInt64.toNat_zero, Nat.add_zero] at balances
        omega
      · cases applied
        exact (Rise.refl _).mono (Nat.zero_le _)
    · have queued := queue electra (liftAccessor_ok.mp applied)
      exact Rise.of_le queued.1 (Nat.le_of_eq queued.2)
  · rename_i early
    have balances := balanceSum_applyPendingDeposit_le applied
    have pending : pendingDepositSum t = pendingDepositSum u := by
      unfold pendingDepositSum
      simp [early]
    have slashings : t.slashings = u.slashings := by
      rcases applyPendingDeposit_cases_of_lt_pq (Nat.lt_trans before (by decide)) applied with
        rfl | ⟨_, raised⟩ | ⟨_, added⟩
      · rfl
      · exact (increase_facts raised).1
      · exact (add_facts added).1
    refine Rise.of_le slashings ?_
    unfold supply
    simp only at balances
    omega

private theorem rise_proposerSlashing {a b : BeaconState preset fork}
    {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks a slashing = .ok b) : Rise 0 a b := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact rise_slashValidator slashed

private theorem rise_attesterSlashing {a b : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) : Rise 0 a b := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel (Rise 0) Rise.refl .trans
    (fun _ _ slashed => rise_slashValidator slashed) folded

end Moves

/-! ## Steps that keep the participation flags -/

section Kept

private theorem Fixed.flags {a b : BeaconState preset fork} (fixed : Fixed a b) :
    ParticipationKept a b :=
  fixed.2.2.2

private theorem flags_setBalance {s t : BeaconState preset fork} {i : ValidatorIndex} {v : Gwei}
    (ok : s.setBalance i v = .ok t) : ParticipationKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl⟩

/-- A balance increase keeps both lists of flags. -/
theorem flags_increase {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : ParticipationKept s t :=
  flags_setBalance (increaseBalance_ok ok).choose_spec

/-- A balance decrease keeps both lists of flags. -/
theorem flags_decrease {s t : BeaconState preset fork} {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : ParticipationKept s t :=
  flags_setBalance (decreaseBalance_ok ok).choose_spec

private theorem flags_depositRequest {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : DepositRequest} (ok : processDepositRequest s electra request = .ok t) :
    ParticipationKept s t := by
  obtain ⟨_, _, rfl⟩ := processDepositRequest_fields ok
  exact ⟨rfl, rfl⟩

private theorem flags_queueExcess {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (ok : queueExcessActiveBalance s electra index = .ok t) :
    ParticipationKept s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact ⟨rfl, rfl⟩

private theorem flags_consolidationRequest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    ParticipationKept s t := by
  have compounding {a b : BeaconState preset fork} {index : ValidatorIndex}
      (switched : switchToCompoundingValidator a electra index = .ok b) :
      ParticipationKept a b := by
    rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact (fixed_setValidator rWrite).flags
    exact (fixed_setValidator run.switchedOk).flags.trans (flags_queueExcess run.queuedOk)
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact ParticipationKept.refl _
  · exact compounding switched
  · exact (fixed_queueConsolidation queued).flags

private theorem flags_withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) : ParticipationKept s t := by
  have withdraw {a b : BeaconState preset fork} {w : Withdrawal}
      (applied : applyWithdrawal a w = .ok b) : ParticipationKept a b := by
    have shape := applyWithdrawal_eq applied
    exact ⟨by rw [shape], by rw [shape]⟩
  have expected {a b : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals a capella expected = .ok b) : ParticipationKept a b := by
    apply applyExpectedWithdrawals_of_setters ParticipationKept ParticipationKept.refl
      (fun one two => one.trans two) withdraw _ _ _ _ _ _ applied
    all_goals exact fun _ _ => ⟨rfl, rfl⟩
  exact processWithdrawals_of ParticipationKept (ParticipationKept.refl _) (fun _ => expected) ok

private theorem flags_blockExecution {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ParticipationKept s t :=
  processBlockExecution_of_writes ParticipationKept (ParticipationKept.refl _)
    (fun one two => one.trans two) flags_withdrawals (fun _ _ => ⟨rfl, rfl⟩) ok

/-- A step that raises no supply and keeps both lists of flags. -/
private def Calm (a b : BeaconState preset fork) : Prop := Rise 0 a b ∧ ParticipationKept a b

private theorem Calm.refl (a : BeaconState preset fork) : Calm a a :=
  ⟨Rise.refl a, ParticipationKept.refl a⟩

private theorem Calm.trans {a b c : BeaconState preset fork} (one : Calm a b) (two : Calm b c) :
    Calm a c :=
  ⟨by simpa using one.1.trans two.1, one.2.trans two.2⟩

private theorem Fixed.calm {a b : BeaconState preset fork} (fixed : Fixed a b) : Calm a b :=
  ⟨fixed.rise, fixed.2.2.2⟩

/-- A late registration moves a balance to the queue, so it keeps the supply and the flags. -/
private theorem calm_lateRegistration {pq : .pq ≤ fork} {a b : BeaconState preset fork}
    {request : ValidatorPQRegistrationRequest} (run : LateRegistration a pq request b) :
    Calm a b := by
  obtain ⟨i, inside, pending, rfl, -, held, queue⟩ := run.after_eq
  refine ⟨Rise.of_le rfl (Nat.le_of_eq ?_), rfl, rfl⟩
  have moved := balanceSum_putBalance a inside 0
  have pend := pendingDepositSum_of_push (s := a)
    (t := { a.putBalance i inside 0 with pendingDeposits := fun _ => pending })
    (Nat.le_trans (by decide) pq) queue
  have same : balanceSum { a.putBalance i inside 0 with pendingDeposits := fun _ => pending } =
      balanceSum (a.putBalance i inside 0) := rfl
  unfold supply
  rw [pend, same]
  rw [held] at moved
  simp only [lateRegistrationDeposit, UInt64.toNat_zero] at moved ⊢
  omega

/-- The payload of the parent queues its deposit requests between steps that raise no supply.

The other requests and writes keep the supply and the flags, or lower the supply.

A late registration moves a balance to the queue, so it keeps the supply too. -/
private theorem parentPayload_split {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    t = s ∨ ∃ settled deposited, Calm s settled ∧
      (body.parentExecutionRequests gloas).appliedDeposits.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      Calm deposited t := by
  rcases processParentExecutionPayload_cases ok with rfl | applied
  · exact .inl rfl
  obtain ⟨settled, requested, _, settledOk, ran, _, rfl⟩ :=
    applyParentExecutionPayload_writes applied
  have settle : Fixed s settled := by
    rw [settleParentPayment_eq settledOk]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList] at ran
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, builderExited,
    exitsOk, last⟩ := ran
  refine .inr ⟨settled, _, settle.calm, depositsOk, ?_⟩
  have withdrawals := foldlM_ok_rel Calm Calm.refl Calm.trans
    (fun _ _ _ ok => (fixed_withdrawalRequest ok).calm) withdrawalsOk
  have consolidations := foldlM_ok_rel Calm Calm.refl Calm.trans
    (fun _ _ _ ok => ⟨rise_consolidationRequest ok, flags_consolidationRequest ok⟩)
    consolidationsOk
  have builders := foldlM_ok_rel Calm Calm.refl Calm.trans (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact Fixed.calm ⟨rfl, rfl, rfl, rfl, rfl⟩) buildersOk
  have exits := foldlM_ok_rel Calm Calm.refl Calm.trans (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    exact Fixed.calm ⟨rfl, rfl, rfl, rfl, rfl⟩) exitsOk
  have tail : Calm builderExited requested :=
    processParentPqRegistrations_of Calm Calm.refl Calm.trans
      (fun _ _ _ => Fixed.calm ⟨rfl, rfl, rfl, rfl, rfl⟩) calm_lateRegistration last
  exact withdrawals.trans <| consolidations.trans <| builders.trans <| exits.trans <|
    tail.trans (Fixed.calm ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The payload of the parent raises the supply by at most the amounts of its deposit requests. -/
private theorem rise_parentPayload {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    Rise (((body.parentExecutionRequests gloas).deposits.data.toList.map
      (·.amount.toNat)).sum) s t := by
  rcases parentPayload_split ok with rfl | ⟨_, _, settle, depositsOk, rest⟩
  · exact (Rise.refl _).mono (Nat.zero_le _)
  have deposits := Rise.foldlM (amount := fun request : DepositRequest => request.amount.toNat)
    (fun _ _ _ ok => rise_depositRequest ok) depositsOk
  refine ((settle.1.trans deposits).trans rest.1).mono ?_
  -- From Izar no deposit request applies.
  unfold ExecutionRequests.appliedDeposits
  split <;> simp

private theorem flags_parentPayload {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    ParticipationKept s t := by
  rcases parentPayload_split ok with rfl | ⟨_, _, settle, depositsOk, rest⟩
  · exact ParticipationKept.refl _
  exact settle.2.trans <|
    (ParticipationKept.foldlM (fun _ _ _ ok => flags_depositRequest ok) depositsOk).trans rest.2

/-- From Electra to Fulu, the requests of a block keep both lists of flags. -/
theorem flags_processExecutionRequests {body : BeaconBlockBody preset fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : ParticipationKept s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (ParticipationKept.foldlM (fun _ _ _ ok => flags_depositRequest ok) deposits).trans <|
    (ParticipationKept.foldlM (fun _ _ _ ok => (fixed_withdrawalRequest ok).flags)
      withdrawals).trans
      (ParticipationKept.foldlM (fun _ _ _ ok => flags_consolidationRequest ok) consolidations)

private theorem flags_slashValidator {a b : BeaconState preset fork} {i : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config a i whistleblower = .ok b) : ParticipationKept a b := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have earlier := (fixed_exit run.exitedOk).trans (fixed_setValidator run.markedOk)
  refine earlier.flags.trans <| (flags_decrease run.loweredOk).trans <|
    (flags_increase run.raisedOk).trans <| (flags_increase run.whistleblowerPaidOk).trans ?_
  rw [done, run.result_writes]
  exact ⟨rfl, rfl⟩

/-- A proposer slashing keeps both lists of flags. -/
theorem flags_proposerSlashing {a b : BeaconState preset fork}
    {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks a slashing = .ok b) : ParticipationKept a b := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact flags_slashValidator slashed

/-- An attester slashing keeps both lists of flags. -/
theorem flags_attesterSlashing {a b : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) : ParticipationKept a b := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel ParticipationKept ParticipationKept.refl .trans
    (fun _ _ slashed => flags_slashValidator slashed) folded

/-- The steps before the operations keep the participation flags. -/
theorem flags_operationsInput {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    ParticipationKept state input :=
  started.step_of ParticipationKept ParticipationKept.refl ParticipationKept.trans
    (fun _ ok => flags_parentPayload ok)
    (fun ok => (fixed_header ok).flags) (fun _ ok => flags_blockExecution ok)
    (fun ok => (fixed_randao ok).flags) (fun _ ok => (fixed_eth1 ok).flags)

/-- A step that grows the registry, keeps its effective balances and the flags below its size. -/
private def Tail (a b : BeaconState preset fork) : Prop :=
  a.validators.data.size ≤ b.validators.data.size ∧ EffectiveKept a b ∧ ParticipationKeptBelow a b

private theorem Tail.refl (a : BeaconState preset fork) : Tail a a :=
  ⟨Nat.le_refl _, EffectiveKept.refl a, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem Tail.trans {a b c : BeaconState preset fork} (one : Tail a b) (two : Tail b c) :
    Tail a c :=
  ⟨Nat.le_trans one.1 two.1, EffectiveKept.trans one.2.1 two.2.1 one.1,
    one.2.2.trans two.2.2 one.1⟩

private theorem Tail.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b → Tail a b) {items : List α}
    {a b : BeaconState preset fork} (computed : items.foldlM step a = .ok b) : Tail a b :=
  foldlM_ok_rel Tail Tail.refl Tail.trans each computed

private theorem Tail.of_flags {a b : BeaconState preset fork}
    (grows : a.validators.data.size ≤ b.validators.data.size) (kept : EffectiveKept a b)
    (flags : ParticipationKept a b) : Tail a b :=
  ⟨grows, kept, flags.below⟩

/-- A new validator takes the position at the end of the registry, and keeps the earlier flags. -/
theorem flagsBelow_add {s t : BeaconState preset fork} {key : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    ParticipationKeptBelow s t := by
  intro altair j inside
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok ok
  have apart : j ≠ s.validators.data.size := by omega
  exact ⟨by simpa [apart] using run.previousOk altair j,
    by simpa [apart] using run.currentOk altair j⟩

/-- A deposit of a block keeps the flags below the size of the registry. -/
theorem flagsBelow_deposit {s t : BeaconState preset fork} {before : fork < .hegota}
    {deposit : Deposit} (ok : processDeposit config checks before s deposit = .ok t) :
    ParticipationKeptBelow s t := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok ok
  suffices rest : ∀ {u : BeaconState preset fork}, u.validators = s.validators →
      ParticipationKept s u →
      applyDeposit config checks u deposit.data.pubkey deposit.data.withdrawalCredentials
        deposit.data.amount deposit.data.signature = .ok t → ParticipationKeptBelow s t from
    rest (u := { s with eth1DepositIndex := fun _ => next }) rfl ⟨rfl, rfl⟩ applied
  intro u validators flags applied altair j inside
  have kept : ∀ {v : BeaconState preset fork}, ParticipationKept u v →
      ParticipationKeptBelow s v := by
    intro v later _ _ _
    exact ⟨by rw [later.1, flags.1], by rw [later.2, flags.2]⟩
  have added : ∀ {v w : BeaconState preset fork} {amount : Gwei},
      addValidatorToRegistry u deposit.data.pubkey deposit.data.withdrawalCredentials amount =
        .ok v → ParticipationKept v w → ParticipationKeptBelow s w := by
    intro v w amount addedOk later _ i below
    have below' : i < u.validators.data.size := by rw [validators]; exact below
    have step := flagsBelow_add addedOk altair i below'
    exact ⟨by rw [later.1, step.1, flags.1], by rw [later.2, step.2, flags.2]⟩
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, addedOk⟩, -, rfl⟩ | ⟨_, applied⟩
  · exact kept (ParticipationKept.refl _) altair j inside
  · exact kept ⟨rfl, rfl⟩ altair j inside
  · exact added addedOk ⟨rfl, rfl⟩ altair j inside
  · rcases applyPendingDeposit_cases_of_lt_pq (Nat.lt_trans before (by decide)) applied with
      rfl | ⟨_, raised⟩ | ⟨_, addedOk⟩
    · exact kept (ParticipationKept.refl _) altair j inside
    · exact kept (flags_increase raised) altair j inside
    · exact added addedOk (ParticipationKept.refl _) altair j inside

end Kept

/-! ## The active balance along a block -/

section Totals

/-- Before PQ, a step keeps the total active balance.

It keeps the slot, the activity and the earlier effective balances. -/
private theorem total_congr_of_lt (early : fork < .pq) {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (active : ActiveKept (activityFixedEpoch s) s t)
    (kept : EffectiveKept s t) :
    getTotalActiveBalance t = getTotalActiveBalance s :=
  DirectSafety.total_active_congr (active.mono (getCurrentEpoch_le_activityFixedEpoch s))
    (by simp only [getCurrentEpoch, slot]) kept early early

/-- The positions of a list whose entries pass a test, read over the positions of the list. -/
private theorem filterMap_zipIdx_eq_range_length {α : Type} (test : α → Bool)
    (list : List α) :
    (list.zipIdx.filterMap fun (value, index) => if test value then some index else none) =
      (List.range list.length).filterMap fun index =>
        if (list[index]?.map test).getD false then some index else none := by
  generalize size : list.length = n
  induction n generalizing list with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero size]
    rfl
  | succ n more =>
    have nonempty : list ≠ [] := by
      intro empty
      simp [empty] at size
    rw [← List.dropLast_concat_getLast nonempty] at size ⊢
    generalize list.dropLast = init at size ⊢
    generalize list.getLast nonempty = last
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at size
    rw [List.zipIdx_append, List.filterMap_append, List.range_succ, List.filterMap_append,
      more init size]
    congr 1
    · refine filterMap_congr fun index member => ?_
      simp [List.getElem?_append_left (size ▸ List.mem_range.mp member)]
    · subst size
      rw [Nat.zero_add, List.zipIdx_singleton, List.filterMap_cons, List.filterMap_cons,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp

/-- The positions of a list whose entries pass a test, read over the first `n` positions. -/
private theorem filterMap_zipIdx_eq_range {α : Type} (test : α → Bool) (list : List α) :
    ∀ {n : Nat}, list.length ≤ n →
      (list.zipIdx.filterMap fun (value, index) => if test value then some index else none) =
        (List.range n).filterMap fun index =>
          if (list[index]?.map test).getD false then some index else none
  | n, le => by
    induction n with
    | zero =>
      rw [filterMap_zipIdx_eq_range_length, Nat.le_zero.mp le]
    | succ n more =>
      rcases Nat.lt_or_ge n list.length with lt | ge
      · rw [filterMap_zipIdx_eq_range_length, Nat.le_antisymm le lt]
      · rw [more ge, List.range_succ, List.filterMap_append]
        simp [List.getElem?_eq_none ge]

/-- The positions of the validators active in an epoch, read over the first `n` positions. -/
private theorem activePositions_eq_range (s : BeaconState preset fork) (epoch : Epoch) {n : Nat}
    (le : s.validators.data.size ≤ n) :
    (s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
        if isActiveValidator validator epoch then some index else none) =
      (List.range n).filterMap fun index =>
        if isActiveAt s epoch index then some index else none := by
  rw [filterMap_zipIdx_eq_range (isActiveValidator · epoch) _ (by simpa using le)]
  exact filterMap_congr fun index _ => by rw [Array.getElem?_toList]; rfl

/-- A step keeps the active stake, with its errors.

It keeps the epoch, the activity and the earlier effective balances.

The stake reads every validator active in the epoch, so the attesting sets play no part. -/
private theorem getTotalActiveStake_congr {s t : BeaconState preset fork}
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (active : ActiveKept (getCurrentEpoch s) s t) (kept : EffectiveKept s t) :
    getTotalActiveStake t = getTotalActiveStake s := by
  classical
  have positions :
      (t.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
          if isActiveValidator validator (getCurrentEpoch s) then some index else none) =
        (s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
          if isActiveValidator validator (getCurrentEpoch s) then some index else none) := by
    rw [activePositions_eq_range t _ (le_max_right s.validators.data.size _),
      activePositions_eq_range s _ (le_max_left _ t.validators.data.size)]
    refine filterMap_congr fun index _ => ?_
    rw [active _ (UInt64.le_refl _) index]
  unfold getTotalActiveStake
  simp only [epoch, positions]
  cases listed : liftArith ((s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator (getCurrentEpoch s) then some index else none).mapM
        Uint64.ofNatChecked) with
  | error e => rfl
  | ok indices =>
    simp only [bind, Except.bind]
    simp only [liftArith, mapError_ok_iff, Uint64.mapM_ofNatChecked_eq_ok_iff] at listed
    obtain ⟨-, rfl⟩ := listed
    -- Each index is an active position, so it names a validator of both states.
    have inside (u : BeaconState preset fork)
        (activeAt : ∀ position, isActiveAt s (getCurrentEpoch s) position = true →
          isActiveAt u (getCurrentEpoch s) position = true) :
        ∀ i ∈ (s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
          if isActiveValidator validator (getCurrentEpoch s) then some index else none).map
            Nat.toUInt64, i.toNat < u.validators.data.size := by
      intro i member
      simp only [List.mem_map, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists] at member
      obtain ⟨x, ⟨validator, position, found, test, same⟩, rfl⟩ := member
      subst same
      have here : isActiveAt s (getCurrentEpoch s) position = true :=
        isActiveAt_eq_true_iff.mpr ⟨validator, by simpa using found, test⟩
      obtain ⟨_, there, -⟩ := isActiveAt_eq_true_iff.mp (activeAt position here)
      have below : position < u.validators.data.size :=
        (Array.getElem?_eq_some_iff.mp there).1
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) below
    have source := inside s fun _ here => here
    have target := inside t fun position here => by
      rw [active _ (UInt64.le_refl _) position]
      exact here
    generalize (s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator (getCurrentEpoch s) then some index else none).map
        Nat.toUInt64 = indices at source target
    have sum : Models.stake (fun i => balanceAt t i.toNat) indices.toFinset =
        Models.stake (fun i => balanceAt s i.toNat) indices.toFinset := by
      apply Finset.sum_congr rfl
      intro i member
      exact kept i.toNat (source i (List.mem_toFinset.mp member))
    have sourceNone : indices.find? (s.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := source i member
      simp only [decide_eq_true_eq]
      omega
    have targetNone : indices.find? (t.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := target i member
      simp only [decide_eq_true_eq]
      omega
    simp only [getTotalBalance, sourceNone, targetNone, sumMarked_markIndices_eq_stake, sum]

/-- A step keeps the total that the base reward curve reads, with its errors.

It keeps the slot, the activity and the earlier effective balances.

From PQ that total is the active stake, which the attesting sets do not enter. -/
private theorem baseTotal_congr {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (active : ActiveKept (activityFixedEpoch s) s t) (kept : EffectiveKept s t) :
    getBaseRewardTotal config t = getBaseRewardTotal config s := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  by_cases pq : Fork.pq ≤ fork
  · simp only [getBaseRewardTotal, pq, ↓reduceIte]
    exact getTotalActiveStake_congr epoch
      (active.mono (getCurrentEpoch_le_activityFixedEpoch s)) kept
  · simp only [getBaseRewardTotal, pq, ↓reduceIte]
    exact total_congr_of_lt (Nat.lt_of_not_le pq) slot active kept

/-- A step that keeps the effective balances and the size of the registry. -/
private def Steady (a b : BeaconState preset fork) : Prop :=
  EffectiveKept a b ∧ b.validators.data.size = a.validators.data.size

private theorem Steady.refl (a : BeaconState preset fork) : Steady a a :=
  ⟨EffectiveKept.refl a, rfl⟩

private theorem Steady.trans {a b c : BeaconState preset fork} (one : Steady a b)
    (two : Steady b c) : Steady a c :=
  ⟨EffectiveKept.trans one.1 two.1 (Nat.le_of_eq one.2.symm), two.2.trans one.2⟩

private theorem Steady.of_validators {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) : Steady a b :=
  ⟨effectiveKept_data (congrArg (·.data) validators), by rw [validators]⟩

/-- A step that keeps the size of the registry and each effective balance keeps their sum. -/
theorem effectiveBalanceSum_eq_of_effectiveKept {a b : BeaconState preset fork}
    (sized : b.validators.data.size = a.validators.data.size) (kept : EffectiveKept a b) :
    effectiveBalanceSum b = effectiveBalanceSum a := by
  refine effectiveBalanceSum_eq_of_map (Array.ext (by simpa using sized) fun j inB inA => ?_)
  have same := kept j (by simpa using inA)
  simp only [effectiveAt, Array.getElem?_eq_getElem (by simpa using inB),
    Array.getElem?_eq_getElem (by simpa using inA), Option.map_some, Option.getD_some] at same
  simpa using UInt64.toNat_inj.mp same

/-- A steady step keeps the sum of the effective balances. -/
private theorem Steady.effectiveBalanceSum_eq {a b : BeaconState preset fork}
    (steady : Steady a b) :
    effectiveBalanceSum b = effectiveBalanceSum a :=
  effectiveBalanceSum_eq_of_effectiveKept steady.2 steady.1

/-- The deposits of a block keep the total active balance, with its errors.

A new validator is not active, and a deposit changes no earlier effective balance. -/
theorem foldlM_processDeposit_getTotalActiveBalance {before : fork < .hegota}
    {deposits : List Deposit} {a b : BeaconState preset fork}
    (computed : deposits.foldlM (processDeposit config checks before) a = .ok b) :
    getTotalActiveBalance b = getTotalActiveBalance a := by
  obtain ⟨step, kept, grows⟩ := foldlM_ok_rel (fun a b : BeaconState preset fork =>
      ActiveStep a b ∧ EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨ActiveStep.refl a, EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1, EffectiveKept.trans one.2.1 two.2.1 one.2.2,
      Nat.le_trans one.2.2 two.2.2⟩)
    (fun _ _ _ ok => ⟨activeStep_processDeposit ok, effectiveKept_processDeposit ok,
      (stepKeeps_processDeposit ok).1⟩) computed
  have early : fork < .pq := Nat.lt_trans before (by decide)
  exact total_congr_of_lt early step.1 step.2 kept

end Totals

/-! ## The flags of participation as a potential -/

section Flags

/-- The base reward of a position, read from the effective balances of a fixed state. -/
private def baseAt (first : BeaconState preset fork) (perIncrement : Nat) (j : Nat) : Nat :=
  effectiveAt ⟨fork, first⟩ j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement

/-- The base reward of a position at an epoch, with the part that the orbit of that epoch adds.

Both read the effective balances and the attesting sets of a fixed state. -/
private def fullBase (first : BeaconState preset fork) (perIncrement : Nat) (epoch : Epoch)
    (j : Nat) : Nat :=
  baseAt first perIncrement j + orbitBase first epoch (baseAt first perIncrement) j

/-- The weighted base rewards of the flags set in a list, over the positions of a fixed registry.

The flags are those of one epoch, and each weighs its base reward with the orbit's part. -/
private def flagSum (first : BeaconState preset fork) (perIncrement : Nat) (epoch : Epoch)
    (participation : EpochParticipation preset fork) : Nat :=
  flagSumOf (fullBase first perIncrement epoch) first.validators.data.size participation

/-- A sum over a list with no repeat gains one term when one test turns from false to true. -/
private theorem sum_ite_flip {α : Type} [DecidableEq α] {P Q : α → Bool} {c : α → Nat} {f : α}
    (here : P f = false) (there : Q f = true) (others : ∀ g, g ≠ f → Q g = P g) :
    ∀ {l : List α}, l.Nodup → f ∈ l →
      (l.map fun g => if Q g then c g else 0).sum =
        (l.map fun g => if P g then c g else 0).sum + c f
  | [], _, member => absurd member List.not_mem_nil
  | g :: l, distinct, member => by
    rw [List.nodup_cons] at distinct
    simp only [List.map_cons, List.sum_cons]
    by_cases same : g = f
    · subst same
      have rest : (l.map fun h => if Q h then c h else 0) =
          l.map fun h => if P h then c h else 0 :=
        List.map_congr_left fun h inside => by
          rw [others h fun equal => distinct.1 (equal ▸ inside)]
      rw [rest, here, there]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [others g same, sum_ite_flip here there others distinct.2
        ((List.mem_cons.mp member).resolve_left (Ne.symm same))]
      omega

/-- Setting a flag not yet set adds its weighted base reward. -/
private theorem flagValue_addFlag (fork : Fork) {flags : ParticipationFlags}
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} (unset : hasFlag flags flag.val.toUInt64 = false)
    (base : Nat) :
    flagValue fork (addFlag flags flag.val.toUInt64) base =
      flagValue fork flags base + base * (participationFlagWeight fork flag).toNat := by
  have key := sum_ite_flip (P := fun g : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      hasFlag flags g.val.toUInt64)
    (Q := fun g => hasFlag (addFlag flags flag.val.toUInt64) g.val.toUInt64)
    (c := fun g => base * (participationFlagWeight fork g).toNat) (f := flag) unset
    (hasFlag_addFlag flags _) (fun _ different => hasFlag_addFlag_of_ne flags different)
    (List.nodup_finRange _) (List.mem_finRange _)
  unfold flagValue
  exact key

/-- The flags of one validator weigh at most the total flag weight in base rewards.

The weights before PQ: Altair beacon chain specification, §Constants, Incentivization weights. -/
theorem flagValue_le (fork : Fork) (flags : ParticipationFlags) (base : Nat) :
    flagValue fork flags base ≤ base * flagWeightTotal fork := by
  unfold flagValue
  have bound := sum_map_le_sum_map (xs := List.finRange PARTICIPATION_FLAG_WEIGHTS.length)
    (f := fun flag => if hasFlag flags flag.val.toUInt64 then
      base * (participationFlagWeight fork flag).toNat else 0)
    (g := fun flag => base * (participationFlagWeight fork flag).toNat)
    fun flag _ => by
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
  refine bound.trans (Nat.le_of_eq ?_)
  by_cases pq : Fork.pq ≤ fork <;>
    simp [flagWeightTotal, participationFlagWeight, pq, List.finRange_succ,
      PARTICIPATION_FLAG_WEIGHTS, PARTICIPATION_FLAG_WEIGHTS_PQ, TIMELY_SOURCE_WEIGHT_PQ,
      TIMELY_HEAD_WEIGHT_PQ, TIMELY_SOURCE_WEIGHT, TIMELY_TARGET_WEIGHT, TIMELY_HEAD_WEIGHT] <;>
    omega

/-- No base reward weighs nothing. -/
private theorem flagValue_zero (fork : Fork) (flags : ParticipationFlags) :
    flagValue fork flags 0 = 0 := by
  simp [flagValue]

/-- A position past the fixed registry has no base reward. -/
private theorem baseAt_of_le {first : BeaconState preset fork} {perIncrement j : Nat}
    (outside : first.validators.data.size ≤ j) : baseAt first perIncrement j = 0 := by
  simp [baseAt, effectiveAt, Array.getElem?_eq_none outside]

/-- The orbit adds nothing to a zero base reward. -/
private theorem orbitBase_of_zero {first : BeaconState preset fork} {epoch : Epoch}
    {base : Nat → Nat} {j : Nat} (zero : base j = 0) : orbitBase first epoch base j = 0 := by
  unfold orbitBase
  split
  · split
    · split <;> simp [zero]
    · rfl
  · rfl

/-- A position past the fixed registry has no base reward at any epoch. -/
private theorem fullBase_of_le {first : BeaconState preset fork} {perIncrement j : Nat}
    {epoch : Epoch} (outside : first.validators.data.size ≤ j) :
    fullBase first perIncrement epoch j = 0 := by
  simp [fullBase, baseAt_of_le outside, orbitBase_of_zero (baseAt_of_le outside)]

/-- From Altair, a base reward read with the fixed registry is at most the one of its position.

The position may read any reward per increment at least the one that the reward reads. -/
private theorem baseAt_of_getBaseReward (altair : .altair ≤ fork)
    {s first : BeaconState preset fork} (validators : s.validators = first.validators)
    {total read perIncrement : Gwei}
    (readOk : getBaseRewardPerIncrement preset read = .ok total)
    (le : total.toNat ≤ perIncrement.toNat)
    {index : ValidatorIndex} {base : Gwei} (computed : getBaseReward s read index = .ok base) :
    base.toNat ≤ baseAt first perIncrement.toNat index.toNat := by
  obtain ⟨validator, _, found, per, value⟩ := getBaseReward_eq_mul_of_altair altair computed
  obtain rfl := Except.ok.inj (readOk.symm.trans per)
  rw [validators] at found
  simp only [value, baseAt, effectiveAt, found, Option.map_some, Option.getD_some]
  exact Nat.mul_le_mul_left _ le

/-- A base reward per increment exists at a positive total when it exists at another total.

Both divide the same product, and the square root of a positive total is positive. -/
private theorem getBaseRewardPerIncrement_ok_of_pos {small large perLarge : Gwei}
    (positive : 0 < small.toNat)
    (per : getBaseRewardPerIncrement preset large = .ok perLarge) :
    ∃ perSmall, getBaseRewardPerIncrement preset small = .ok perSmall := by
  unfold getBaseRewardPerIncrement liftArith at per ⊢
  simp only [mapError_ok_iff, bind_ok_iff] at per ⊢
  obtain ⟨product, productOk, -⟩ := per
  have root := (Uint64.integerSquareroot_spec small).2
  have nonzero : Uint64.integerSquareroot small ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  exact ⟨product / Uint64.integerSquareroot small, product, productOk,
    Uint64.divChecked_ok_iff.mpr ⟨nonzero, UInt64.toNat_div _ _⟩⟩

/-- From Altair, a base reward read at the total of the curve is at most that of its position.

The position reads the base reward per increment of the state before the block.

The state must have the registry of `first`, and the base reward total before the block. -/
private theorem baseAt_of_block (altair : .altair ≤ fork) {s first state : BeaconState preset fork}
    (validators : s.validators = first.validators)
    (same : getBaseRewardTotal config s = getBaseRewardTotal config state)
    {read : Gwei} {index : ValidatorIndex} {base : Gwei}
    (readOk : getBaseRewardTotal config s = .ok read)
    (computed : getBaseReward s read index = .ok base) :
    base.toNat ≤ baseAt first (blockPerIncrement preset config state) index.toNat := by
  obtain ⟨perRead, perReadOk⟩ :
      ∃ perRead, getBaseRewardPerIncrement preset read = .ok perRead := by
    obtain ⟨_, perRead, -, perReadOk, -⟩ := getBaseReward_eq_mul_of_altair altair computed
    exact ⟨perRead, perReadOk⟩
  have reads : blockPerIncrement preset config state = perRead.toNat := by
    simp only [blockPerIncrement, altair, ↓reduceIte, ← same, readOk, perReadOk]
  rw [reads]
  exact baseAt_of_getBaseReward altair validators perReadOk (Nat.le_refl _) computed

/-- From Altair, each attester reward that the attestations read is at most a fixed bound.

The bound is the base reward of its position, plus what the orbit of the target epoch adds.

The position reads the base reward per increment of the state before the block.

The state of each read keeps the registry, the slot and the attesting sets of `first`. -/
private theorem based_of_block (altair : .altair ≤ fork) {first state : BeaconState preset fork}
    (same : getBaseRewardTotal config first = getBaseRewardTotal config state) :
    ∀ (s : BeaconState preset fork) target read index base, s.validators = first.validators →
      s.slot = first.slot → SetsKept first s →
      getBaseRewardTotal config s = .ok read →
      attesterRewardAt s read index target = .ok base →
        base.toNat ≤ fullBase first (blockPerIncrement preset config state) target index.toNat := by
  intro s target read index base validators slot sets readOk ok
  -- The base reward that the attester reward scales is at most that of the position.
  have one (b : Gwei) (computed : getBaseReward s read index = .ok b) :
      b.toNat ≤ baseAt first (blockPerIncrement preset config state) index.toNat :=
    baseAt_of_block altair validators
      ((getBaseRewardTotal_congr validators (by simp only [getCurrentEpoch, slot])).trans same)
      readOk computed
  unfold fullBase
  by_cases pq : Fork.pq ≤ fork
  · simp only [attesterRewardAt, pq, ↓reduceDIte, getAttesterBaseReward, bind_ok_iff] at ok
    obtain ⟨b, bOk, attestingSet, setOk, rest⟩ := ok
    have bLe := one b bOk
    rw [sets.getAttestingSet_eq] at setOk
    by_cases member : attestingSet.orbit.data.contains index = true
    · -- An orbit attester reads `⌊b·C⌋ / K`, at most the orbit's part.
      simp only [member, Bool.not_true, Bool.false_eq_true, ↓reduceIte, liftArith,
        mapError_ok_iff, bind_ok_iff] at rest
      obtain ⟨product, productOk, size, sizeOk, quotientOk⟩ := rest
      obtain ⟨-, productNat⟩ := Uint64.mulChecked_ok_iff.mp productOk
      obtain ⟨-, quotientNat⟩ := Uint64.divChecked_ok_iff.mp quotientOk
      obtain ⟨-, sizeNat⟩ := Uint64.ofNatChecked_ok_iff.mp sizeOk
      have any : attestingSet.orbit.data.any (·.toNat == index.toNat) = true := by
        obtain ⟨i, inside, equal⟩ :=
          Array.mem_iff_getElem.mp (Array.contains_iff_mem.mp member)
        exact Array.any_eq_true.mpr ⟨i, inside, by simp [equal]⟩
      have scaled : base.toNat ≤ baseAt first (blockPerIncrement preset config state)
          index.toNat * attestingSet.orbitCandidateCount.toNat /
            attestingSet.orbit.data.size := by
        rw [quotientNat, productNat, sizeNat]
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _ bLe)
      simp only [orbitBase, pq, ↓reduceDIte, setOk, any, ↓reduceIte]
      omega
    · simp only [member, Bool.not_false, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at rest
      subst rest
      omega
  · rw [attesterRewardAt_of_lt_pq (Nat.lt_of_not_le pq)] at ok
    have := one base ok
    omega

/-- Writing the flags of one position moves the flag sum by the change at that position. -/
private theorem flagSumOf_step {base : Nat → Nat} {count : Nat}
    {p q : EpochParticipation preset fork} {i a c : Nat} {old new : ParticipationFlags}
    (inside : i < count) (oldAt : p.data[i]? = some old) (newAt : q.data[i]? = some new)
    (others : ∀ j, j ≠ i → q.data[j]? = p.data[j]?)
    (step : a + flagValue fork old (base i) ≤ c + flagValue fork new (base i)) :
    a + flagSumOf base count p ≤ c + flagSumOf base count q := by
  unfold flagSumOf
  refine add_sum_map_range_le inside (by simpa [oldAt, newAt] using step) fun j _ apart => ?_
  rw [others j apart]

/-- Positions whose base reward is zero add nothing to the flag sum. -/
private theorem flagSumOf_of_le {base : Nat → Nat} {size : Nat}
    (zero : ∀ j, size ≤ j → base j = 0) {participation : EpochParticipation preset fork} :
    ∀ {count : Nat}, size ≤ count →
      flagSumOf base count participation = flagSumOf base size participation
  | 0, le => by rw [Nat.le_zero.mp le]
  | count + 1, le => by
    rcases Nat.lt_or_eq_of_le le with lt | same
    · have rest := flagSumOf_of_le zero (participation := participation) (Nat.le_of_lt_succ lt)
      -- The position at `count` is past the registry, so its base reward is zero.
      have nothing : ((participation.data[count]?).map
          (flagValue fork · (base count))).getD 0 = 0 := by
        rw [zero count (Nat.le_of_lt_succ lt)]
        cases participation.data[count]? <;> simp [flagValue_zero]
      rw [← rest]
      simp only [flagSumOf, List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, nothing, Nat.add_zero]
    · rw [same]

/-- Setting the flags of one attester raises its flag value by at least the numerator gained. -/
private theorem flagValue_foldlM_addFlagReward
    -- A state, a total active balance, the earned flags, an attester and a bound `b`.
    {s : BeaconState preset fork} {total : Gwei}
    {earned : List UInt64} {target : Epoch} {index : ValidatorIndex} {b : Nat}
    -- The base reward of the attester is at most `b`, whenever it is read.
    (based : ∀ base, attesterRewardAt s total index target = .ok base → base.toNat ≤ b)
    -- A list of flags, the flags of the attester before, the numerator before, and the result.
    {flagList : List (Fin PARTICIPATION_FLAG_WEIGHTS.length)} {flags : ParticipationFlags}
    {numerator : Gwei} {result : ParticipationFlags × Gwei}
    -- Setting the earned flags of the list, in order, gives `result`.
    (computed : flagList.foldlM (addFlagReward s total earned target index) (flags, numerator) =
      .ok result) :
    -- The new numerator plus the old flag value is at most the old numerator plus the new value.
    result.2.toNat + flagValue fork flags b ≤ numerator.toNat + flagValue fork result.1 b := by
  refine foldlM_ok_invariant (fun step : ParticipationFlags × Gwei =>
      step.2.toNat + flagValue fork flags b ≤ numerator.toNat + flagValue fork step.1 b)
    (fun step flag next before ok => ?_) (Nat.le_refl _) computed
  obtain ⟨current, gained⟩ := step
  simp only [addFlagReward] at ok
  split at ok
  · rename_i newly
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨reward, rewardOk, weighted, weightedOk, added, addedOk, rfl⟩ := ok
    rw [Uint64.mulChecked_ok_iff] at weightedOk
    rw [Uint64.addChecked_ok_iff] at addedOk
    have value := flagValue_addFlag fork newly.2 b
    -- The weight of the flag scales the bound on the base reward.
    have read := Nat.mul_le_mul_right (participationFlagWeight fork flag).toNat
      (based reward (by simpa only [attesterRewardAt] using rewardOk))
    simp only at before ⊢
    rw [value, addedOk.2, weightedOk.2]
    omega
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact before

/-- Setting the flags of the attesters raises the flag sum by at least the numerator gained. -/
theorem flagSumOf_foldlM_addAttesterFlags
    -- A state, a total active balance, the earned flags, a base reward per position and a count.
    {s : BeaconState preset fork} {total : Gwei}
    {earned : List UInt64} {target : Epoch} {base : Nat → Nat} {count : Nat}
    -- The attesters, the flags of the epoch before, the numerator before, and the result.
    {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
    {numerator : Gwei} {result : EpochParticipation preset fork × Gwei}
    -- Each attester is among the first `count` positions.
    (based : ∀ a ∈ attesters, a.toNat < count ∧
      -- Its base reward is at most the one of its position, whenever it is read.
      ∀ reward, attesterRewardAt s total a target = .ok reward → reward.toNat ≤ base a.toNat)
    -- Setting the flags of the attesters, in order, gives `result`.
    (computed : attesters.foldlM (addAttesterFlags s total earned target)
      (participation, numerator) = .ok result) :
    -- The new numerator plus the old flag sum is at most the old numerator plus the new sum.
    result.2.toNat + flagSumOf base count participation ≤
      numerator.toNat + flagSumOf base count result.1 := by
  refine foldlM_ok_invariant_of_mem (fun step : EpochParticipation preset fork × Gwei =>
      step.2.toNat + flagSumOf base count participation ≤
        numerator.toNat + flagSumOf base count step.1)
    (fun step index next member before ok => ?_) (Nat.le_refl _) computed
  obtain ⟨current, gained⟩ := step
  obtain ⟨below, reads⟩ := based index member
  unfold addAttesterFlags at ok
  dsimp only at ok
  split at ok
  · rename_i inside
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨flags, raised⟩, loop, rfl⟩ := ok
    have inner := flagValue_foldlM_addFlagReward reads loop
    simp only at before inner ⊢
    have moved := flagSumOf_step (base := base) (p := current)
      (q := ⟨current.data.set index.toNat flags inside, by simpa using current.bound⟩)
      below (Array.getElem?_eq_getElem inside) (by simp)
      (fun j apart => by simp [Ne.symm apart]) inner
    omega
  · cases ok

/-- Setting the flags of the attesters raises the flag sum by at least the numerator gained. -/
private theorem flagSum_foldlM_addAttesterFlags
    -- A state, a state `first` with the fixed registry, a total, a reward per increment, flags.
    {s first : BeaconState preset fork}
    {total : Gwei} {perIncrement : Nat} {earned : List UInt64} {target : Epoch}
    -- The reward of each index, whenever it is read, is at most its base reward in `first`.
    --
    -- The base reward is the one at the target epoch.
    (based : ∀ index base, attesterRewardAt s total index target = .ok base →
      base.toNat ≤ fullBase first perIncrement target index.toNat)
    -- The attesters, the flags of the epoch before, the numerator before, and the result.
    {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
    {numerator : Gwei} {result : EpochParticipation preset fork × Gwei}
    -- Setting the flags of the attesters, in order, gives `result`.
    (computed : attesters.foldlM (addAttesterFlags s total earned target)
      (participation, numerator) = .ok result) :
    -- The new numerator plus the old flag sum is at most the old numerator plus the new sum.
    result.2.toNat + flagSum first perIncrement target participation ≤
      numerator.toNat + flagSum first perIncrement target result.1 := by
  -- No premise ties the registry of `s` to `first`, so an attester may lie past `first`'s registry.
  --
  -- Every index is below `2 ^ 64`, so summing that far past the registry takes in each attester.
  have wide := flagSumOf_foldlM_addAttesterFlags
    (base := fullBase first perIncrement target)
    (count := first.validators.data.size + 2 ^ 64)
    (fun index _ => ⟨by have := index.toNat_lt; omega,
      fun reward ok => based index reward ok⟩) computed
  have zero := fun j (outside : first.validators.data.size ≤ j) =>
    fullBase_of_le (perIncrement := perIncrement) (epoch := target) outside
  unfold flagSum
  rwa [flagSumOf_of_le zero (Nat.le_add_right _ _),
    flagSumOf_of_le zero (Nat.le_add_right _ _)] at wide

/-- The flag sums of both recent epochs of a state, over its first `count` positions.

Position `j` weighs its flags by the base reward `base j`. -/
def recentFlagSum (s : BeaconState preset fork) (altair : .altair ≤ fork) (base : Nat → Nat)
    (count : Nat) : Nat :=
  flagSumOf base count (s.previousEpochParticipation altair) +
    flagSumOf base count (s.currentEpochParticipation altair)

/-- The flags of one epoch weigh at most the total flag weight in base rewards at each position.

The weights before PQ: Altair beacon chain specification, §Constants, Incentivization weights. -/
theorem flagSumOf_le (base : Nat → Nat) (count : Nat)
    (participation : EpochParticipation preset fork) :
    flagSumOf base count participation ≤
      ((List.range count).map base).sum * flagWeightTotal fork := by
  unfold flagSumOf
  rw [← sum_map_mul_right]
  refine sum_map_le_sum_map fun j _ => ?_
  cases participation.data[j]? with
  | none => exact Nat.zero_le _
  | some flags => exact flagValue_le fork flags (base j)

/-- The flag sums of the two recent epochs of a state, over a fixed registry.

The previous epoch reads the orbit of the previous epoch of `first`, the current one its own. -/
private def potential (altair : .altair ≤ fork) (first : BeaconState preset fork)
    (perIncrement : Nat) (s : BeaconState preset fork) : Nat :=
  flagSum first perIncrement (getPreviousEpoch first) (s.previousEpochParticipation altair) +
    flagSum first perIncrement (getCurrentEpoch first) (s.currentEpochParticipation altair)

/-- The potential is the flag sum of each recent epoch. -/
private theorem potential_eq (altair : .altair ≤ fork) (first : BeaconState preset fork)
    (perIncrement : Nat) (s : BeaconState preset fork) :
    potential altair first perIncrement s =
      flagSum first perIncrement (getPreviousEpoch first) (s.previousEpochParticipation altair) +
        flagSum first perIncrement (getCurrentEpoch first)
          (s.currentEpochParticipation altair) := rfl

/-- From Altair, an attestation pays its proposer at most the rise of the flag sums over 448.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
private theorem rise_attestation
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- A state `first` with the fixed registry, the states before and after, and an amount.
    {first s t : BeaconState preset fork}
    {perIncrement : Nat}
    -- The state before has the slot of `first`.
    (slot : s.slot = first.slot)
    -- Each attester reward that the attestation reads is at most a fixed bound.
    --
    -- The bound is the base reward of its position, plus the orbit's part at the target epoch.
    (based : ∀ target read index base, getBaseRewardTotal config s = .ok read →
      attesterRewardAt s read index target = .ok base →
        base.toNat ≤ fullBase first perIncrement target index.toNat)
    -- The slot of the parent and an attestation.
    {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The attestation takes `s` to `t`.
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    -- The flag sums of the two recent epochs do not fall.
    potential altair first perIncrement s ≤ potential altair first perIncrement t ∧
      -- A rise of at most their rise over 448: the supply grows by that, beyond the slashing share.
      Rise ((potential altair first perIncrement t -
        potential altair first perIncrement s) / 448) s t := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have targets := run.recentOk
  have flags := flagSum_foldlM_addAttesterFlags (fun _ _ ok => based _ _ _ _ run.totalOk ok)
    run.foldedOk
  have epochs : getCurrentEpoch s = getCurrentEpoch first ∧
      getPreviousEpoch s = getPreviousEpoch first := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot, and_self]
  dsimp only at flags
  have raisedFacts := increase_facts run.raisedOk
  -- Weighing a payment from Gloas changes only the pending payments of builders.
  have tail : run.result.previousEpochParticipation = run.raised.previousEpochParticipation ∧
      run.result.currentEpochParticipation = run.raised.currentEpochParticipation ∧
      run.result.slashings = run.raised.slashings ∧ supply run.result = supply run.raised := by
    rw [run.result_writes]
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- Raising the balance of the proposer keeps the flags.
  have kept : run.raised.previousEpochParticipation = (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s)
          run.updated).previousEpochParticipation ∧
      run.raised.currentEpochParticipation = (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s)
          run.updated).currentEpochParticipation := by
    obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
    obtain ⟨_, same⟩ := setBalance_ok set
    rw [same]
    exact ⟨rfl, rfl⟩
  have denominator : ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT).toNat = 448 := by decide
  rw [UInt64.toNat_div, denominator] at raisedFacts
  -- Writing the flags keeps the supply and the slashed balances.
  have written : supply (setEpochParticipation s
      (attestation.data.target.epoch == getCurrentEpoch s) run.updated) = supply s ∧
      (setEpochParticipation s (attestation.data.target.epoch == getCurrentEpoch s)
        run.updated).slashings = s.slashings := by
    rw [setEpochParticipation_eq]
    exact ⟨rfl, rfl⟩
  have moved : run.numerator.toNat + potential altair first perIncrement s ≤
      potential altair first perIncrement run.result := by
    simp only [potential_eq]
    rw [tail.1, tail.2.1, kept.1, kept.2]
    by_cases current : (attestation.data.target.epoch == getCurrentEpoch s) = true
    · -- The target is the current epoch, whose flags the attestation writes.
      have target : attestation.data.target.epoch = getCurrentEpoch first :=
        (beq_iff_eq.mp current).trans epochs.1
      simp only [current, ↓reduceIte, UInt64.toNat_zero, Nat.zero_add] at flags
      rw [target] at flags
      simp only [setEpochParticipation, current, ↓reduceIte]
      omega
    · -- Otherwise the target is the previous epoch.
      have target : attestation.data.target.epoch = getPreviousEpoch first := by
        rcases targets with previous | same
        · exact previous.trans epochs.2
        · exact absurd (beq_iff_eq.mpr same) current
      simp only [current, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.zero_add] at flags
      rw [target] at flags
      simp only [setEpochParticipation, current, Bool.false_eq_true, ↓reduceIte]
      omega
  refine ⟨by omega, Rise.of_le (tail.2.2.1.trans (raisedFacts.1.trans written.2)) ?_⟩
  rw [tail.2.2.2, raisedFacts.2, written.1]
  have := Nat.div_le_div_right (c := 448) (show run.numerator.toNat ≤
    potential altair first perIncrement run.result -
      potential altair first perIncrement s by omega)
  omega

/-- Setting the flags of one attester does not lower its flag value, at any base reward. -/
private theorem flagValue_foldlM_addFlagReward_mono {s : BeaconState preset fork} {total : Gwei}
    {earned : List UInt64} {target : Epoch} {index : ValidatorIndex} (b : Nat)
    {flagList : List (Fin PARTICIPATION_FLAG_WEIGHTS.length)} {flags : ParticipationFlags}
    {numerator : Gwei} {result : ParticipationFlags × Gwei}
    (computed : flagList.foldlM (addFlagReward s total earned target index) (flags, numerator) =
      .ok result) :
    flagValue fork flags b ≤ flagValue fork result.1 b := by
  refine foldlM_ok_invariant (fun step : ParticipationFlags × Gwei =>
      flagValue fork flags b ≤ flagValue fork step.1 b)
    (fun step flag next before ok => ?_) (Nat.le_refl _) computed
  obtain ⟨current, gained⟩ := step
  simp only [addFlagReward] at ok
  split at ok
  · rename_i newly
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, rfl⟩ := ok
    have value := flagValue_addFlag fork newly.2 b
    simp only at before ⊢
    omega
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact before

/-- Setting the flags of the attesters does not lower a flag sum, at any base rewards. -/
private theorem flagSumOf_foldlM_addAttesterFlags_mono {s : BeaconState preset fork}
    {total : Gwei} {earned : List UInt64} {target : Epoch} (base : Nat → Nat) (count : Nat)
    {attesters : List ValidatorIndex} {participation : EpochParticipation preset fork}
    {numerator : Gwei} {result : EpochParticipation preset fork × Gwei}
    (computed : attesters.foldlM (addAttesterFlags s total earned target)
      (participation, numerator) = .ok result) :
    flagSumOf base count participation ≤ flagSumOf base count result.1 := by
  refine foldlM_ok_invariant (fun step : EpochParticipation preset fork × Gwei =>
      flagSumOf base count participation ≤ flagSumOf base count step.1)
    (fun step index next before ok => ?_) (Nat.le_refl _) computed
  obtain ⟨current, gained⟩ := step
  unfold addAttesterFlags at ok
  dsimp only at ok
  split at ok
  · rename_i inside
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨flags, raised⟩, loop, rfl⟩ := ok
    have inner := flagValue_foldlM_addFlagReward_mono (base index.toNat) loop
    simp only at before inner ⊢
    refine before.trans ?_
    by_cases below : index.toNat < count
    · have moved := flagSumOf_step (base := base) (a := 0) (c := 0) (p := current)
        (old := current.data[index.toNat]) (new := flags)
        (q := ⟨current.data.set index.toNat flags inside, by simpa using current.bound⟩)
        below (Array.getElem?_eq_getElem inside) (by simp)
        (fun j apart => by simp [Ne.symm apart]) (by simpa using inner)
      omega
    · -- A position past the count is not summed.
      refine Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun j member => ?_))
      have apart : index.toNat ≠ j := by
        have := List.mem_range.mp member
        omega
      simp [apart]
  · cases ok

/-- From Altair, an attestation does not lower the flag sums of either recent epoch.

That holds at any base rewards. -/
private theorem attestation_flagSumOf_le (altair : .altair ≤ fork) (base : Nat → Nat)
    (count : Nat) {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    flagSumOf base count (s.previousEpochParticipation altair) ≤
        flagSumOf base count (t.previousEpochParticipation altair) ∧
      flagSumOf base count (s.currentEpochParticipation altair) ≤
        flagSumOf base count (t.currentEpochParticipation altair) := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨-, earned, _, read, attesters, updated, numerator, proposer, raised, -, -,
    -, -, -, folded, -, raisedOk, written⟩ := processAttestationAltair_reads computed
  have grown := flagSumOf_foldlM_addAttesterFlags_mono base count folded
  have kept : raised.previousEpochParticipation = (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s) updated).previousEpochParticipation ∧
      raised.currentEpochParticipation = (setEpochParticipation s
        (attestation.data.target.epoch == getCurrentEpoch s)
          updated).currentEpochParticipation := by
    obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
    obtain ⟨_, same⟩ := setBalance_ok set
    rw [same]
    exact ⟨rfl, rfl⟩
  rw [written]
  simp only
  rw [kept.1, kept.2]
  by_cases current : (attestation.data.target.epoch == getCurrentEpoch s) = true
  · simp only [current, ↓reduceIte] at grown
    simp only [setEpochParticipation, current, ↓reduceIte]
    exact ⟨Nat.le_refl _, grown⟩
  · simp only [current, Bool.false_eq_true, ↓reduceIte] at grown
    simp only [setEpochParticipation, current, Bool.false_eq_true, ↓reduceIte]
    exact ⟨grown, Nat.le_refl _⟩

/-- A flag value is linear in the base reward. -/
private theorem flagValue_add (fork : Fork) (flags : ParticipationFlags) (a b : Nat) :
    flagValue fork flags (a + b) = flagValue fork flags a + flagValue fork flags b := by
  unfold flagValue
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun flag _ => ?_)
  split <;> simp [Nat.add_mul]

/-- A flag sum is linear in the base rewards. -/
private theorem flagSumOf_add (a b : Nat → Nat) (count : Nat)
    (participation : EpochParticipation preset fork) :
    flagSumOf (fun j => a j + b j) count participation =
      flagSumOf a count participation + flagSumOf b count participation := by
  unfold flagSumOf
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  cases participation.data[j]? <;> simp [flagValue_add]

/-- A sum over positions that each test one member gets at most that member's term. -/
private theorem sum_range_eq_le (g : Nat → Nat) (m : Nat) :
    ∀ n, ((List.range n).map fun j => if m = j then g j else 0).sum ≤ g m
  | 0 => by simp
  | n + 1 => by
    have rest := sum_range_eq_le g m n
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases here : m = n
    · subst here
      -- Every earlier position is below `m`, so it adds nothing.
      have zero : ((List.range m).map fun j => if m = j then g j else 0).sum = 0 := by
        refine List.sum_eq_zero fun x member => ?_
        obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
        have := List.mem_range.mp inside
        simp only [ite_eq_right_iff]
        omega
      simp [zero]
    · simp [here, rest]

/-- The positions that a list of members names add at most the members' terms. -/
private theorem sum_range_any_le (g : Nat → Nat) (n : Nat) :
    ∀ members : List UInt64,
      ((List.range n).map fun j => if members.any (·.toNat == j) then g j else 0).sum ≤
        (members.map fun i => g i.toNat).sum
  | [] => by simp
  | m :: rest => by
    have tail := sum_range_any_le g n rest
    have head := sum_range_eq_le g m.toNat n
    have split := sum_map_le_sum_map (xs := List.range n)
      (f := fun j => if (m :: rest).any (·.toNat == j) then g j else 0)
      (g := fun j => (if m.toNat = j then g j else 0) +
        if rest.any (·.toNat == j) then g j else 0)
      fun j _ => by
        by_cases here : m.toNat = j <;> by_cases there : rest.any (·.toNat == j) = true <;>
          simp [List.any_cons, here, there]
    rw [List.sum_map_add] at split
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From PQ, the weight of the orbit of an epoch with all three flags, over a fixed state. -/
private def orbitAt (first : BeaconState preset fork) (perIncrement : Nat) (epoch : Epoch) : Nat :=
  if pq : .pq ≤ fork then
    match getAttestingSet first pq epoch with
    | .ok attestingSet =>
      (attestingSet.orbit.data.toList.map fun i =>
        baseAt first perIncrement i.toNat * attestingSet.orbitCandidateCount.toNat /
          attestingSet.orbit.data.size - baseAt first perIncrement i.toNat).sum * 56
    | .error _ => 0
  else 0

/-- The bound on the orbit's flags is that of the two recent epochs at the block's reward. -/
private theorem orbitFlagBound_eq (state : BeaconState preset fork) :
    orbitFlagBound preset config state =
      orbitAt state (blockPerIncrement preset config state) (getPreviousEpoch state) +
        orbitAt state (blockPerIncrement preset config state) (getCurrentEpoch state) := by
  unfold orbitFlagBound orbitAt
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    rfl
  · simp only [pq, ↓reduceDIte]

/-- Two registries give the same bound on the orbits.

They have one size, the same effective balances and the same attesting sets. -/
private theorem orbitAt_congr {a b : BeaconState preset fork}
    (size : b.validators.data.size = a.validators.data.size) (kept : EffectiveKept a b)
    (sets : SetsKept a b) (perIncrement : Nat) (epoch : Epoch) :
    orbitAt b perIncrement epoch = orbitAt a perIncrement epoch := by
  have same : baseAt b perIncrement = baseAt a perIncrement := by
    funext j
    by_cases inside : j < a.validators.data.size
    · simp only [baseAt, kept j inside]
    · rw [baseAt_of_le (by omega), baseAt_of_le (by omega)]
  unfold orbitAt
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte, sets.getAttestingSet_eq, same]
  · simp only [pq, ↓reduceDIte]

/-- The orbit's part of the flags of one epoch weighs at most the orbit with all three flags. -/
private theorem flagSumOf_orbitBase_le (first : BeaconState preset fork) (perIncrement : Nat)
    (epoch : Epoch) (count : Nat) (participation : EpochParticipation preset fork) :
    flagSumOf (orbitBase first epoch (baseAt first perIncrement)) count participation ≤
      orbitAt first perIncrement epoch := by
  refine (flagSumOf_le _ _ _).trans ?_
  unfold orbitAt
  by_cases pq : Fork.pq ≤ fork
  · simp only [flagWeightTotal, pq, ↓reduceDIte, ↓reduceIte]
    cases read : getAttestingSet first pq epoch with
    | error e =>
      rw [show orbitBase first epoch (baseAt first perIncrement) = fun _ => 0 from
        funext fun j => by simp [orbitBase, pq, read]]
      simp
    | ok attestingSet =>
      simp only
      refine Nat.mul_le_mul_right 56 (Nat.le_trans (Nat.le_of_eq ?_)
        (sum_range_any_le (fun j => baseAt first perIncrement j *
          attestingSet.orbitCandidateCount.toNat / attestingSet.orbit.data.size -
            baseAt first perIncrement j) count
          attestingSet.orbit.data.toList))
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      simp [orbitBase, pq, read, Array.any_toList]
  · rw [show orbitBase first epoch (baseAt first perIncrement) = fun _ => 0 from
      funext fun j => by simp [orbitBase, pq]]
    simp

/-- Without the orbit, each registry increment counts at most once per flag.

The increments are those of the registry. -/
private theorem flagSumOf_baseAt_le (first : BeaconState preset fork) (perIncrement : Nat)
    (participation : EpochParticipation preset fork) :
    flagSumOf (baseAt first perIncrement) first.validators.data.size participation ≤
      effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (perIncrement * flagWeightTotal fork) := by
  refine (flagSumOf_le _ _ _).trans ?_
  rw [← Nat.mul_assoc]
  refine Nat.mul_le_mul_right (flagWeightTotal fork) ?_
  unfold baseAt
  rw [sum_map_mul_right
    (fun j => effectiveAt ⟨fork, first⟩ j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)]
  refine Nat.mul_le_mul_right _ ?_
  rw [effectiveBalanceSum_eq_sum_range]
  exact sum_map_div_le (fun j => effectiveAt ⟨fork, first⟩ j)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat _

/-- Each registry increment counts at most once per flag before the orbit uplift.

The orbit of the epoch adds its weight with all three flags. -/
private theorem flagSum_le (first : BeaconState preset fork) (perIncrement : Nat) (epoch : Epoch)
    (participation : EpochParticipation preset fork) :
    flagSum first perIncrement epoch participation ≤
      effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (perIncrement * flagWeightTotal fork) + orbitAt first perIncrement epoch := by
  unfold flagSum fullBase
  rw [flagSumOf_add]
  exact Nat.add_le_add (flagSumOf_baseAt_le _ _ _) (flagSumOf_orbitBase_le _ _ _ _ _)

/-- Each registry increment counts at most once per flag in each of the two recent epochs.

The orbits of both epochs add their weights with all three flags.

The weights before PQ: Altair beacon chain specification, §Constants, Incentivization weights. -/
private theorem potential_le (altair : .altair ≤ fork) (first : BeaconState preset fork)
    (perIncrement : Nat) (s : BeaconState preset fork) :
    potential altair first perIncrement s ≤
      2 * (effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        perIncrement * flagWeightTotal fork + (orbitAt first perIncrement (getPreviousEpoch first) +
          orbitAt first perIncrement (getCurrentEpoch first)) := by
  have previous := flagSum_le first perIncrement (getPreviousEpoch first)
    (s.previousEpochParticipation altair)
  have current := flagSum_le first perIncrement (getCurrentEpoch first)
    (s.currentEpochParticipation altair)
  have shape : 2 * (effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      perIncrement * flagWeightTotal fork =
      effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (perIncrement * flagWeightTotal fork) +
      effectiveBalanceSum first / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (perIncrement * flagWeightTotal fork) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.two_mul]
  simp only [potential_eq]
  omega

end Flags

/-! ## The deposits of a block -/

section Amounts

/-- From Gloas, the Gwei of the deposit requests of the parent payload, and zero before. -/
private def parentAmount (body : BeaconBlockBody preset fork) : Nat :=
  if gloas : .glamsterdam ≤ fork then
    ((body.parentExecutionRequests gloas).deposits.data.toList.map (·.amount.toNat)).sum
  else 0

/-- The Gwei of the deposits of a block body, and of its own deposit requests before Gloas. -/
private def ownAmount (body : BeaconBlockBody preset fork) : Nat :=
  (if before : fork < .hegota then
    ((body.deposits before).data.toList.map (·.data.amount.toNat)).sum
  else 0) +
  (if gloas : .glamsterdam ≤ fork then 0
  else if electra : .pectra ≤ fork then
    ((body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
      (·.amount.toNat)).sum
  else 0)

/-- The deposits of a block split into those of the parent payload and its own. -/
private theorem blockDepositAmount_eq (body : BeaconBlockBody preset fork) :
    blockDepositAmount body = parentAmount body + ownAmount body := by
  unfold blockDepositAmount parentAmount ownAmount
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte]
    omega
  · simp only [gloas, ↓reduceDIte]
    omega

end Amounts

/-! ## The block -/

section Block

/-- The steps before the operations bring only the deposit requests of the parent payload. -/
private theorem rise_operationsInput {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) :
    Rise (parentAmount block.body) state input := by
  obtain ⟨run, rfl⟩ := started.exists_run
  -- From Gloas the payload of the parent brings its deposit requests.
  have paid : Rise (parentAmount block.body) state run.parented := by
    unfold parentAmount
    by_cases gloas : .glamsterdam ≤ fork
    · simp only [gloas, ↓reduceDIte]
      exact rise_parentPayload (run.parentedOk gloas)
    · simp only [gloas, ↓reduceDIte]
      rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact Rise.refl _
  have executed : Rise 0 run.headed run.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact rise_blockExecution (run.executedOk bellatrix)
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      exact Rise.refl _
  have voted : Rise 0 run.revealed run.voted := by
    by_cases early : fork < .hegota
    · exact (fixed_eth1 (run.votedOk early)).rise
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact Rise.refl _
  have whole := paid.trans <| (fixed_header run.headedOk).rise.trans <| executed.trans <|
    (fixed_randao run.revealedOk).rise.trans voted
  simpa using whole

/-- The changes of credentials do not raise the supply. -/
private theorem rise_blsToExecutionChanges {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (computed : processBlsToExecutionChanges config checks s body = .ok t) : Rise 0 s t :=
  processBlsToExecutionChanges_step_of (Rise 0) Rise.refl (fun one two => one.trans two)
    (fun ok => (fixed_blsChange ok).rise) computed

/-- From Electra to Fulu, the requests of a block raise the supply by at most their deposits. -/
private theorem rise_executionRequests {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {range : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config s body range = .ok t) :
    Rise (((body.executionRequests range).deposits.data.toList.map (·.amount.toNat)).sum) s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, requestedDeposits, _, withdrawals, consolidations⟩ := computed
  have whole := (Rise.foldlM (amount := fun request : DepositRequest => request.amount.toNat)
    (fun _ _ _ ok => rise_depositRequest ok) requestedDeposits).trans <|
    (Rise.foldlM_zero (fun _ _ _ ok => (fixed_withdrawalRequest ok).rise) withdrawals).trans
      (Rise.foldlM_zero (fun _ _ _ ok => rise_consolidationRequest ok) consolidations)
  simpa using whole

/-- Proposer slashings, then attester slashings, add only the whistleblower share. -/
private theorem rise_slashings {body : BeaconBlockBody preset fork}
    {attesters : List (AttesterSlashing preset fork)} {a proposed b : BeaconState preset fork}
    (proposersOk : body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) a = .ok proposed)
    (attestersOk : attesters.foldlM (processAttesterSlashing config checks) proposed = .ok b) :
    Rise 0 a b :=
  (Rise.foldlM_zero (fun _ _ _ ok => rise_proposerSlashing ok) proposersOk).trans
    (Rise.foldlM_zero (fun _ _ _ ok => rise_attesterSlashing ok) attestersOk)

/-- The operations run the slashings, the attestations, then the steps that bring deposits. -/
private theorem rise_operations
    -- The states before and after, a block body and the slot of the parent.
    {input last : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The operations of the body take `input` to `last`.
    (computed : processOperations config checks input body parentSlot = .ok last) :
    -- There are states after the proposer slashings, the attester slashings and the attestations.
    ∃ proposersDone slashingsDone attested,
      -- The proposer slashings take `input` to `proposersDone`.
      body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) input =
        .ok proposersDone ∧
      -- The attester slashings take `proposersDone` to `slashingsDone`.
      body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The attestations take `slashingsDone` to `attested`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        slashingsDone = .ok attested ∧
      -- The slashings bring only their share of the new slashed balances.
      Rise 0 input slashingsDone ∧
      -- The later steps raise the supply by at most the deposits of the body, beyond that share.
      Rise (ownAmount body) attested last ∧
      -- The later steps grow the registry, and keep its effective balances and the flags below it.
      Tail attested last := by
  have exitTail {a b : BeaconState preset fork} {signed : SignedVoluntaryExit}
      (ok : processVoluntaryExit config checks a signed = .ok b) : Tail a b :=
    Tail.of_flags (frame_processVoluntaryExit ok).registryGrows (effectiveKept_voluntaryExit ok)
      (fixed_voluntaryExit ok).flags
  have changeTail {a b : BeaconState preset fork} {signed : SignedBLSToExecutionChange}
      (ok : processBlsToExecutionChange config checks a signed = .ok b) : Tail a b :=
    Tail.of_flags (frame_processBlsToExecutionChange ok).registryGrows
      (effectiveKept_blsChange ok) (fixed_blsChange ok).flags
  unfold processOperations at computed
  split at computed
  · rename_i gloas
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    refine ⟨_, _, _, run.proposerSlashedOk, run.attesterSlashedOk, run.attestedOk,
      rise_slashings run.proposerSlashedOk run.attesterSlashedOk, ?_⟩
    have whole :=
      (Rise.foldlM_zero (fun _ _ _ ok => (fixed_voluntaryExit ok).rise) run.exitedOk).trans
        (Rise.foldlM_zero (fun _ _ _ ok => (fixed_blsChange ok).rise) run.changedOk)
    refine ⟨whole.mono (Nat.zero_le _), ?_⟩
    exact (Tail.foldlM (fun _ _ _ ok => exitTail ok) run.exitedOk).trans
      (Tail.foldlM (fun _ _ _ ok => changeTail ok) run.changedOk)
  rename_i gloas
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  refine ⟨_, _, _, proposersOk, attestersOk, attestedOk, rise_slashings proposersOk attestersOk, ?_⟩
  have deposits := Rise.foldlM (amount := fun deposit : Deposit => deposit.data.amount.toNat)
    (fun _ _ _ ok => rise_deposit ok) depositedOk
  have exits := Rise.foldlM_zero (fun _ _ _ ok => (fixed_voluntaryExit ok).rise) exitsOk
  -- From Capella the changes of credentials run, and from Electra the requests.
  have changes := rise_blsToExecutionChanges changesOk
  have requested : Rise (if electra : .pectra ≤ fork then
      ((body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
        (·.amount.toNat)).sum else 0) changed last := by
    split at requestsOk
    · rename_i electra
      simp only [electra, ↓reduceDIte]
      exact rise_executionRequests requestsOk
    · rename_i electra
      simp only [electra, ↓reduceDIte]
      simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ Rise.refl _
  have whole := deposits.trans <| exits.trans <| changes.trans requested
  refine ⟨whole.mono (Nat.le_of_eq ?_), ?_⟩
  · have early : fork < .hegota := Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide)
    unfold ownAmount
    simp only [early, gloas, ↓reduceDIte, Nat.zero_add]
  -- The deposits add validators at the end, and the other steps keep the registry.
  have depositsTail := Tail.foldlM (fun _ _ _ ok => ⟨(frame_processDeposit ok).registryGrows,
    effectiveKept_processDeposit ok, flagsBelow_deposit ok⟩) depositedOk
  have changesTail : Tail exited changed :=
    processBlsToExecutionChanges_step_of Tail Tail.refl Tail.trans changeTail changesOk
  have requestsTail : Tail changed last := by
    split at requestsOk
    · simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requestsOk
      obtain ⟨_, requestedDeposits, _, withdrawals, consolidations⟩ := requestsOk
      refine (Tail.foldlM (fun _ _ _ ok => Tail.of_flags
        (Nat.le_of_eq (by rw [validators_processDepositRequest ok]))
        (effectiveKept_depositRequest ok) (flags_depositRequest ok)) requestedDeposits).trans <|
        (Tail.foldlM (fun _ _ _ ok => Tail.of_flags
          (Nat.le_of_eq (sameSizes_processWithdrawalRequest ok).1.symm)
          (effectiveKept_withdrawalRequest ok) (fixed_withdrawalRequest ok).flags)
          withdrawals).trans
        (Tail.foldlM (fun _ _ _ ok => Tail.of_flags
          (Nat.le_of_eq (sameSizes_processConsolidationRequest ok).1.symm)
          (effectiveKept_consolidationRequest ok) (flags_consolidationRequest ok))
          consolidations)
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ Tail.refl _
  exact depositsTail.trans <| (Tail.foldlM (fun _ _ _ ok => exitTail ok) exitsOk).trans <|
    changesTail.trans requestsTail

/-- Along the attestations, the registry and the slot stay, and the flag sums only grow.

The supply rises by at most the rise of the flag sums over 448.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
private def VotesKept (altair : .altair ≤ fork) (first : BeaconState preset fork)
    (perIncrement : Nat) (b : BeaconState preset fork) : Prop :=
  b.validators = first.validators ∧ b.slot = first.slot ∧
    potential altair first perIncrement first ≤ potential altair first perIncrement b ∧
    Rise ((potential altair first perIncrement b - potential altair first perIncrement first) /
      448) first b

/-- Before Altair, the attestations only record themselves. -/
private theorem rise_attestations_of_lt (before : fork < .altair)
    {first attested : BeaconState preset fork}
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    (attestedOk :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok attested) :
    Rise 0 first attested := by
  refine Rise.foldlM_zero (fun a attestation b ok => Fixed.rise ?_) attestedOk
  obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records before ok
  have kept := recordPendingAttestation_ok recorded
  split at kept
  all_goals
    obtain ⟨_, rest⟩ := kept
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [← rest]

/-- From Altair, the attestations keep the registry and do not lower the flag sums. -/
private theorem rise_attestations
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The states where the attestations start and end, and the base reward of one increment.
    {first attested : BeaconState preset fork}
    {perIncrement : Nat}
    -- With the registry, the slot and the sets of `first`, each attester reward is bounded.
    --
    -- The bound is the base reward of its position, plus the orbit's part at the target epoch.
    (based : ∀ (s : BeaconState preset fork) target read index base,
      s.validators = first.validators → s.slot = first.slot → SetsKept first s →
      getBaseRewardTotal config s = .ok read →
      attesterRewardAt s read index target = .ok base →
        base.toNat ≤ fullBase first perIncrement target index.toNat)
    -- The slot of the parent and a list of attestations.
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    -- The attestations, in order, take `first` to `attested`.
    (attestedOk :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok attested) :
    -- The registry, the slot and the attesting sets stay.
    attested.validators = first.validators ∧ attested.slot = first.slot ∧
      SetsKept first attested ∧
      -- The flag sums of the two recent epochs, at that base reward, do not fall.
      potential altair first perIncrement first ≤
        potential altair first perIncrement attested ∧
      -- A rise of at most their rise over 448: the supply grows by that, beyond the slashing share.
      --
      -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
      --
      -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
      Rise ((potential altair first perIncrement attested -
        potential altair first perIncrement first) / 448) first attested := by
  -- Along the attestations, the registry, the slot and the attesting sets stay.
  --
  -- The flag sums only grow.
  have step : ∀ (b : BeaconState preset fork) (attestation : Attestation preset fork) c,
      VotesKept altair first perIncrement b ∧ SetsKept first b →
      processAttestation config checks b parentSlot attestation = .ok c →
      VotesKept altair first perIncrement c ∧ SetsKept first c := by
    intro b attestation c ⟨⟨validators, slot, low, rise⟩, sets⟩ ok
    obtain ⟨up, stepRise⟩ :=
      rise_attestation altair slot (based b · · · · validators slot sets) ok
    refine ⟨⟨(processAttestation_registry ok).1.trans validators,
      (frame_processAttestation ok).slot.trans slot, Nat.le_trans low up,
      (rise.trans stepRise).mono ?_⟩, sets.trans (setsKept_processAttestation ok)⟩
    generalize potential altair first perIncrement first = x at low up ⊢
    generalize potential altair first perIncrement b = y at low up ⊢
    generalize potential altair first perIncrement c = z at low up ⊢
    have floors := Nat.div_add_div_le_add_div (x := y - x) (y := z - y) (z := 448)
    have sum : y - x + (z - y) = z - x := by omega
    rw [sum] at floors
    exact floors
  obtain ⟨⟨validators, slot, grown, rise⟩, sets⟩ := foldlM_ok_invariant _ step
    ⟨⟨rfl, rfl, Nat.le_refl _, by simpa using Rise.refl first⟩, SetsKept.refl first⟩ attestedOk
  exact ⟨validators, slot, sets, grown, rise⟩

/-- The reward of a sync committee member that signs, at a total and a base reward per increment.
-/
private def participantReward (preset : Preset) (total perIncrement : Gwei) : Nat :=
  total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat *
    SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.SYNC_COMMITTEE_SIZE.toNat

/-- The sync aggregate pays each seat at most the participant reward and the proposer share. -/
private theorem rise_syncAggregate
    -- From Altair, a sync aggregate, and the states before and after.
    {altair : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    {last after : BeaconState preset fork}
    -- The sync aggregate takes `last` to `after`.
    (computed : processSyncAggregate config checks last altair aggregate = .ok after) :
    -- The total active balance of `last` is some `total`.
    ∃ total perIncrement, getTotalActiveBalance last = .ok total ∧
      -- The base reward per increment at that total is `perIncrement`.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- A rise of at most one participant reward and proposer share for each committee seat.
      Rise (preset.SYNC_COMMITTEE_SIZE.toNat * (participantReward preset total perIncrement +
        participantReward preset total perIncrement * PROPOSER_WEIGHT.toNat /
          (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat))) last after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have shareOk := run.proposerRewardOk
  simp only [syncProposerReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at shareOk
  obtain ⟨scaled, scaledOk, proposerRewardOk⟩ := shareOk
  rw [Uint64.mulChecked_ok_iff] at scaledOk
  rw [Uint64.divChecked_ok_iff] at proposerRewardOk
  obtain ⟨total, perIncrement, totalOk, perIncrementOk, -, rewardValue⟩ :=
    syncParticipantReward_ok (Nat.lt_trans altair.2 (by decide)) run.rewardOk
  refine ⟨total, perIncrement, totalOk, perIncrementOk, ?_⟩
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  -- Each member pays at most the reward to itself and the share to the proposer.
  have each : ∀ (a : BeaconState preset fork) member b,
      applySyncReward run.reward run.proposerReward (getBeaconProposerIndex last) a member =
        .ok b →
        Rise (run.reward.toNat + run.proposerReward.toNat) a b := by
    intro a member b ok
    cases signed : member.2
    · have low := decrease_facts ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
      exact Rise.of_le low.1 (by omega)
    · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
      -- The arithmetic must see the result and the state after the share as one term.
      unfold SignedSyncRewardRun.result
      have one := increase_facts step.raisedOk
      have two := increase_facts step.paidOk
      exact Rise.of_le (two.1.trans one.1) (by omega)
  have whole :=
    Rise.foldlM (amount := fun _ => run.reward.toNat + run.proposerReward.toNat) each folded
  refine whole.mono ?_
  -- The members are the keys of the committee, one for each of its seats.
  have onList : (last.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
      (validatorIndexOfPubkey last) = .ok run.members.toList := by
    rw [← Array.toList_mapM, run.membersOk]
    rfl
  have length := mapM_ok_length onList
  have seats : (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList.length ≤
      preset.SYNC_COMMITTEE_SIZE.toNat := by
    simp only [Array.toList_zip, List.length_zip, Array.length_toList] at length ⊢
    simp only [Vector.size_toArray] at length
    omega
  have shares : run.reward.toNat + run.proposerReward.toNat =
      participantReward preset total perIncrement +
        participantReward preset total perIncrement * PROPOSER_WEIGHT.toNat /
          (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) := by
    have participant : run.reward.toNat = participantReward preset total perIncrement := by
      rw [rewardValue, participantReward, Nat.mul_comm perIncrement.toNat]
    rw [proposerRewardOk.2, scaledOk.2, participant]
    rfl
  simp only [List.map_const', List.sum_replicate, shares]
  exact Nat.mul_le_mul_right _ seats

/-- Where the attestations start, the registry is steady since the state before the block. -/
private theorem attestationsStart_same
    -- An execution engine, the states along the block, and the block.
    {engine : ExecutionEngine preset fork}
    {state input proposersDone first : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The steps before the operations take `state` to `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first) :
    -- The slot, the activity, the effective balances and the size of the registry stay.
    Steady state first ∧
      -- The participation flags are those before the block.
      ParticipationKept state first ∧
      -- The total that the base reward reads, the attesting sets and the slot stay.
      getBaseRewardTotal config first = getBaseRewardTotal config state ∧
      SetsKept state first ∧ first.slot = state.slot := by
  have head := started.step_of Steady Steady.refl Steady.trans
    (fun _ ok => effectiveKept_parentPayload ok)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact Steady.of_validators rfl)
    (fun _ executed => Steady.of_validators (processBlockExecution_validators executed))
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact Steady.of_validators rfl)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      exact Steady.of_validators (by rw [← rest]))
  have proposed := foldlM_ok_rel Steady Steady.refl Steady.trans (fun _ _ _ ok =>
    ⟨effectiveKept_proposerSlashing ok, (sameSizes_processProposerSlashing ok).1⟩) proposers
  have slashed := foldlM_ok_rel Steady Steady.refl Steady.trans (fun _ _ _ ok =>
    ⟨effectiveKept_attesterSlashing ok, (sameSizes_processAttesterSlashing ok).1⟩) slashings
  have steady := head.trans (proposed.trans slashed)
  -- The steps keep the slot and the ordinary activity, so the base reward total stays.
  have active : ActiveStep state first :=
    ((started.step_of ActiveStep ActiveStep.refl ActiveStep.trans
      (fun _ ok => processParentExecutionPayload_step_of ActiveStep ActiveStep.refl
        ActiveStep.trans
        (fun frame validators => ActiveStep.of_validators (congrArg (·.data) validators) frame.slot)
        activeStep_processWithdrawalRequest
        activeStep_processConsolidationRequest ok)
      activeStep_processBlockHeader (fun _ ok => activeStep_processBlockExecution ok)
      activeStep_processRandao (fun _ ok => activeStep_processEth1Data ok)).trans
      (foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processProposerSlashing ok) proposers)).trans
      (foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processAttesterSlashing ok) slashings)
  -- No step before the attestations writes the attesting sets.
  have sets : SetsKept state first :=
    ((setsKept_operationsInput started).trans
      (foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposers)).trans
      (foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processAttesterSlashing ok) slashings)
  refine ⟨steady, ?_, baseTotal_congr active.1 active.2 steady.1, sets, active.1⟩
  exact (flags_operationsInput started).trans <|
    (ParticipationKept.foldlM (fun _ _ _ ok => flags_proposerSlashing ok) proposers).trans
      (ParticipationKept.foldlM (fun _ _ _ ok => flags_attesterSlashing ok) slashings)

/-- Before the sync aggregate, the active balance is that of the state before the block. -/
theorem syncStart_same {engine : ExecutionEngine preset fork}
    {state last after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (altair : .altair ≤ fork ∧ fork < .izar)
    (synced : processSyncAggregate config checks last altair (block.body.syncAggregate altair) =
      .ok after) :
    getTotalActiveBalance last = getTotalActiveBalance state := by
  have whole := total_congr_of_lt (Nat.lt_trans altair.2 (by decide))
    (frame_processBlock computed).slot
    (activeKept_processBlock computed) (effectiveKept_processBlock computed)
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  exact whole

end Block

/-! ## The weight of the participation flags -/

section Weight

/-- From Altair, the weights of the flags and of the orbit's flags add up to the flag sums.

The flag sums are those of both epochs over the own registry. -/
private theorem weights_eq (altair : .altair ≤ fork) (perIncrement : Nat)
    (s : BeaconState preset fork) :
    flagRewardWeight preset perIncrement s + orbitFlagWeight preset perIncrement s =
      potential altair s perIncrement s := by
  have split (epoch : Epoch) (participation : EpochParticipation preset fork) :
      flagSumOf (fullBase s perIncrement epoch) s.validators.data.size participation =
        flagSumOf (baseAt s perIncrement) s.validators.data.size participation +
          flagSumOf (orbitBase s epoch (baseAt s perIncrement)) s.validators.data.size
            participation :=
    flagSumOf_add _ _ _ _
  simp only [potential_eq, flagSum, split]
  by_cases pq : Fork.pq ≤ fork
  · simp only [flagRewardWeight, orbitFlagWeight, altair, pq, ↓reduceDIte]
    have base : (fun j => ((s.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement) = baseAt s perIncrement := rfl
    rw [base]
    omega
  · have zero (epoch : Epoch) : orbitBase s epoch (baseAt s perIncrement) = fun _ => 0 :=
      funext fun j => by simp [orbitBase, pq]
    simp only [flagRewardWeight, orbitFlagWeight, altair, pq, ↓reduceDIte, zero]
    have nothing (participation : EpochParticipation preset fork) :
        flagSumOf (fun _ => 0) s.validators.data.size participation = 0 := by
      unfold flagSumOf
      refine List.sum_eq_zero fun x member => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp member
      cases participation.data[j]? <;> simp [flagValue_zero]
    simp only [nothing, Nat.add_zero]
    rfl

/-- Two states give each position the same base reward with the orbit's part.

They have one registry size, the same effective balances and the same attesting sets. -/
private theorem fullBase_congr {a b : BeaconState preset fork} (kept : EffectiveKept a b)
    (sets : SetsKept a b) (perIncrement : Nat) (epoch : Epoch) {j : Nat}
    (inside : j < a.validators.data.size) :
    fullBase b perIncrement epoch j = fullBase a perIncrement epoch j := by
  have same : baseAt b perIncrement j = baseAt a perIncrement j := by
    simp only [baseAt, kept j inside]
  unfold fullBase orbitBase
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte, sets.getAttestingSet_eq, same]
  · simp only [pq, ↓reduceDIte, same]

/-- Two registries give the same flag sums.

They have one size, the same effective balances and the same attesting sets. -/
private theorem flagSum_congr {a b : BeaconState preset fork} (size :
    b.validators.data.size = a.validators.data.size) (kept : EffectiveKept a b)
    (sets : SetsKept a b) (perIncrement : Nat) (epoch : Epoch)
    (participation : EpochParticipation preset fork) :
    flagSum b perIncrement epoch participation = flagSum a perIncrement epoch participation := by
  unfold flagSum flagSumOf
  rw [size]
  refine congrArg List.sum (List.map_congr_left fun j member => ?_)
  rw [fullBase_congr kept sets perIncrement epoch (List.mem_range.mp member)]

/-- A sum over the first positions is at most the sum over more positions. -/
private theorem sum_range_le_of_le (f : Nat → Nat) {small : Nat} :
    ∀ {large : Nat}, small ≤ large →
      ((List.range small).map f).sum ≤ ((List.range large).map f).sum
  | 0, le => by rw [Nat.le_zero.mp le]
  | large + 1, le => by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have := sum_range_le_of_le f (small := small) (large := large) (by omega)
      simp only [List.range_succ, List.map_append, List.sum_append]
      omega
    · exact Nat.le_refl _

/-- A step of the tail of a block does not lower the flag sums over its own registry.

The step keeps the slot and the attesting sets, so both read the orbits of the same epochs. -/
private theorem potential_le_of_tail (altair : .altair ≤ fork) (perIncrement : Nat)
    {a b : BeaconState preset fork} (tail : Tail a b) (sets : SetsKept a b)
    (slot : b.slot = a.slot) :
    potential altair a perIncrement a ≤ potential altair b perIncrement b := by
  have one (epoch : Epoch) (select : BeaconState preset fork → EpochParticipation preset fork)
      (same : ∀ j, j < a.validators.data.size → (select b).data[j]? = (select a).data[j]?) :
      flagSum a perIncrement epoch (select a) ≤ flagSum b perIncrement epoch (select b) := by
    unfold flagSum flagSumOf
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left
      fun j member => ?_))) (sum_range_le_of_le _ tail.1)
    have inside := List.mem_range.mp member
    rw [same j inside, fullBase_congr tail.2.1 sets perIncrement epoch inside]
  have epochs : getPreviousEpoch b = getPreviousEpoch a ∧
      getCurrentEpoch b = getCurrentEpoch a := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot, and_self]
  simp only [potential_eq, epochs.1, epochs.2]
  have previous := one (getPreviousEpoch a) (fun s => s.previousEpochParticipation altair)
    fun j inside => (tail.2.2 altair j inside).1
  have current := one (getCurrentEpoch a) (fun s => s.currentEpochParticipation altair)
    fun j inside => (tail.2.2 altair j inside).2
  omega

end Weight

/-- Each registry increment counts at most once per flag in each of two epochs.

The weights before PQ: Altair beacon chain specification, §Constants, Incentivization weights. -/
theorem flagRewardWeight_le (perIncrement : Nat) (state : BeaconState preset fork) :
    flagRewardWeight preset perIncrement state ≤
      2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        perIncrement * flagWeightTotal fork := by
  by_cases altair : .altair ≤ fork
  · simp only [flagRewardWeight, altair, ↓reduceDIte]
    have previous :=
      flagSumOf_baseAt_le state perIncrement (state.previousEpochParticipation altair)
    have current := flagSumOf_baseAt_le state perIncrement (state.currentEpochParticipation altair)
    have shape : 2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        perIncrement * flagWeightTotal fork =
        effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (perIncrement * flagWeightTotal fork) +
        effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (perIncrement * flagWeightTotal fork) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.two_mul]
    have base : (fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement) = baseAt state perIncrement :=
      rfl
    rw [base]
    omega
  · simp [flagRewardWeight, altair]

/-- From Altair, the attestations keep the registry and raise the flag sums over it.

The weights count the flags and the orbit's flags. -/
private theorem attestation_weights
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The states before the block, at the attestations, after them and after the block.
    {state first attested after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The base reward of one increment.
    {perIncrement : Nat}
    -- From `state` to `first`, the slot, activity, effective balances and registry size stay.
    (steady : Steady state first)
    -- From `state` to `first`, the participation flags stay.
    (flags : ParticipationKept state first)
    -- From `state` to `first`, the attesting sets and the slot stay.
    (sets : SetsKept state first) (slot : first.slot = state.slot)
    -- With the registry, the slot and the sets of `first`, each attester reward is bounded.
    --
    -- The bound is the base reward of its position, plus the orbit's part at the target epoch.
    (based : ∀ (s : BeaconState preset fork) target read index base,
      s.validators = first.validators → s.slot = first.slot → SetsKept first s →
      getBaseRewardTotal config s = .ok read →
      attesterRewardAt s read index target = .ok base →
        base.toNat ≤ fullBase first perIncrement target index.toNat)
    -- The attestations of the block take `first` to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok attested)
    -- The rest of the block grows the registry, and keeps its effective balances and flags.
    (tail : Tail attested after) (tailSets : SetsKept attested after)
    (tailSlot : after.slot = attested.slot) :
    -- The attestations keep the registry.
    attested.validators = first.validators ∧
      -- The flag sums at their start are the weight of the flags before the block.
      flagRewardWeight preset perIncrement state + orbitFlagWeight preset perIncrement state =
        potential altair first perIncrement first ∧
      -- The flag sums do not fall along the attestations.
      potential altair first perIncrement first ≤
        potential altair first perIncrement attested ∧
      -- The flag sums at their end are at most the weight of the flags after the block.
      potential altair first perIncrement attested ≤
        flagRewardWeight preset perIncrement after + orbitFlagWeight preset perIncrement after ∧
      -- A rise of at most their rise over 448: the supply grows by that, beyond the slashing share.
      --
      -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
      --
      -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
      Rise ((potential altair first perIncrement attested -
        potential altair first perIncrement first) / 448) first attested := by
  obtain ⟨validators, attestedSlot, attestedSets, grown, votes⟩ :=
    rise_attestations altair based attestedOk
  refine ⟨validators, ?_, grown, ?_, votes⟩
  · -- The flags, the registry and the sets where the attestations start are those before the block.
    rw [weights_eq altair]
    have epochs : getPreviousEpoch first = getPreviousEpoch state ∧
        getCurrentEpoch first = getCurrentEpoch state := by
      simp only [getPreviousEpoch, getCurrentEpoch, slot, and_self]
    simp only [potential_eq, epochs.1, epochs.2]
    rw [flagSum_congr steady.2 steady.1 sets, flagSum_congr steady.2 steady.1 sets, flags.1,
      flags.2]
  · -- The tail of the block keeps the flags of the registry at the attestations.
    have sameSize : attested.validators.data.size = first.validators.data.size := by
      rw [validators]
    have sameKept : EffectiveKept first attested :=
      effectiveKept_data (congrArg (·.data) validators)
    rw [weights_eq altair]
    have later := potential_le_of_tail altair perIncrement tail tailSets tailSlot
    have epochs : getPreviousEpoch attested = getPreviousEpoch first ∧
        getCurrentEpoch attested = getCurrentEpoch first := by
      simp only [getPreviousEpoch, getCurrentEpoch, attestedSlot, and_self]
    simp only [potential_eq, epochs.1, epochs.2] at later ⊢
    rw [← flagSum_congr sameSize sameKept attestedSets,
      ← flagSum_congr sameSize sameKept attestedSets]
    exact later

/-- An attestation keeps the slashings. -/
private theorem attestation_slashings {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    t.slashings = s.slashings := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    -- Weighing a payment from Gloas changes only the pending payments of builders.
    have last : run.result.slashings = run.raised.slashings := by
      rw [run.result_writes]
    rw [last, (increase_facts run.raisedOk).1]
    -- Writing the flags keeps the slashings.
    rw [setEpochParticipation_eq]
  · obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept
    all_goals
      obtain ⟨_, rest⟩ := kept
      rw [← rest]

/-- The attestations of a block keep the slashings. -/
private theorem attestations_slashings {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestations : List (Attestation preset fork)}
    (ok : attestations.foldlM (processAttestation config checks · parentSlot ·) s = .ok t) :
    t.slashings = s.slashings :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b.slashings = a.slashings)
    (fun _ => rfl) (fun one two => two.trans one) (fun _ _ _ step => attestation_slashings step) ok

/-- The attestations of a block raise the balances and the pending deposits by a bounded amount. -/
theorem attestations_supply_le
    -- An execution engine, the states along the block, and the block.
    {engine : ExecutionEngine preset fork}
    {state after input proposersDone first attested : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The steps before the operations take `state` to `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposersDone`.
    (proposersOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings take `proposersDone` to `first`.
    (slashingsOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- The attestations take `first` to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok attested) :
    -- They raise the supply by at most the rise of the flag weight over the block, over 448.
    --
    -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
    --
    -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
    balanceSum attested + pendingDepositSum attested ≤
      balanceSum first + pendingDepositSum first +
        (flagRewardWeight preset (blockPerIncrement preset config state) after +
            orbitFlagWeight preset (blockPerIncrement preset config state) after -
          (flagRewardWeight preset (blockPerIncrement preset config state) state +
            orbitFlagWeight preset (blockPerIncrement preset config state) state)) / 448 := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  -- The attestations keep the slashed balances.
  have slashed := slashedBalanceSum_eq_of_slashings (attestations_slashings attestedOk)
  cases OperationsInput.unique (.of_run run.input) started
  obtain ⟨proposersDone', first', attested', proposersOk', slashingsOk', attestedOk', -, -,
    tailKept⟩ := rise_operations run.operatedOk
  cases proposersOk'.symm.trans proposersOk
  cases slashingsOk'.symm.trans slashingsOk
  cases attestedOk'.symm.trans attestedOk
  by_cases altair : .altair ≤ fork
  · -- From Altair through Heze the sync aggregate runs, and gives the state after the block.
    have synced : (if during : .altair ≤ fork ∧ fork < .izar then
        processSyncAggregate config checks run.operated during (block.body.syncAggregate during)
        else pure run.operated) = .ok after := processed ▸ run.syncAggregate_ok
    -- The weight reads the effective balances, which the steps before the attestations keep.
    obtain ⟨steady, flags, same, sets, slot⟩ :=
      attestationsStart_same started proposersOk slashingsOk
    obtain ⟨-, attestedSlot, attestedSets, -⟩ := rise_attestations altair
      (based_of_block altair same) attestedOk
    -- The block keeps the slot and the attesting sets, so its tail does too.
    have whole := setsKept_processBlock computed
    have tailSets : SetsKept attested after :=
      ⟨whole.1.trans ((sets.trans attestedSets).1).symm,
        whole.2.trans ((sets.trans attestedSets).2).symm⟩
    have tailSlot : after.slot = attested.slot :=
      (frame_processBlock computed).slot.trans (attestedSlot.trans slot).symm
    -- The tail of the block keeps the flags of the registry at the attestations.
    have ends : Tail run.operated after := by
      split at synced
      · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ⟨Nat.le_refl _, effectiveKept_data rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · cases synced
        exact Tail.refl _
    obtain ⟨-, low, grown, high, votes⟩ := attestation_weights altair steady flags sets slot
      (based_of_block altair same) attestedOk (tailKept.trans ends) tailSets tailSlot
    have bound := votes.2
    unfold supply quotient at bound
    rw [slashed, Nat.sub_self, Nat.zero_div] at bound
    rw [low]
    have share := Nat.div_le_div_right (c := 448) (show
      potential altair first (blockPerIncrement preset config state) attested -
        potential altair first (blockPerIncrement preset config state) first ≤
      flagRewardWeight preset (blockPerIncrement preset config state) after +
          orbitFlagWeight preset (blockPerIncrement preset config state) after -
        potential altair first (blockPerIncrement preset config state) first by omega)
    omega
  · have bound := (rise_attestations_of_lt (Nat.lt_of_not_le altair) attestedOk).2
    unfold supply quotient at bound
    rw [slashed, Nat.sub_self, Nat.zero_div] at bound
    omega

/-- A block raises the supply by its deposits, a share of the slashed balances and its rewards. -/
private theorem processBlock_rise
    -- An execution engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The weight of the flags before, at the base reward of `state`, is at most some `low`.
    --
    -- From PQ it adds the weight of the orbit's flags.
    ∃ low high, flagRewardWeight preset (blockPerIncrement preset config state) state +
        orbitFlagWeight preset (blockPerIncrement preset config state) state ≤ low ∧
      -- The weight does not fall from `low` to `high`.
      low ≤ high ∧
      -- The weight after the block is at least `high`.
      high ≤ flagRewardWeight preset (blockPerIncrement preset config state) after +
        orbitFlagWeight preset (blockPerIncrement preset config state) after ∧
      -- `high` is at most twice 54 base rewards per increment of the registry.
      --
      -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
      --
      -- From PQ the orbits of the two recent epochs add their bound.
      high ≤ 2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        blockPerIncrement preset config state * flagWeightTotal fork +
          orbitFlagBound preset config state ∧
      -- A rise of at most the deposits, `high - low` over 448 and the bound of the sync aggregate.
      --
      -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
      Rise (blockDepositAmount block.body + (high - low) / 448 + syncRewardCap preset state)
        state after := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  -- A slashing moves at most the whistleblower reward into the balances, beyond its penalty.
  obtain ⟨proposersDone, first, attested, proposersOk, slashingsOk, attestedOk, slashed, tail,
    tailKept⟩ := rise_operations run.operatedOk
  -- Every other step of a block moves balances out of the supply, or within it.
  have head := rise_operationsInput started
  -- A block brings in the amounts of its deposits and of its deposit requests.
  rw [blockDepositAmount_eq]
  by_cases altair : .altair ≤ fork
  · -- From Altair through Heze the sync aggregate runs, and gives the state after the block.
    have synced : (if during : .altair ≤ fork ∧ fork < .izar then
        processSyncAggregate config checks run.operated during (block.body.syncAggregate during)
        else pure run.operated) = .ok after := processed ▸ run.syncAggregate_ok
    -- The sync committee members that sign earn a fixed reward, and the proposer a share of it.
    --
    -- From PQ the block has no sync aggregate.
    have syncRise : Tail run.operated after ∧
        Rise (syncRewardCap preset state) run.operated after := by
      split at synced
      · rename_i guard
        obtain ⟨total, perIncrement, totalOk, perIncrementOk, syncRise⟩ :=
          rise_syncAggregate synced
        have totalState := (syncStart_same computed guard synced).symm.trans totalOk
        have sync : syncRewardCap preset state = preset.SYNC_COMMITTEE_SIZE.toNat *
            (participantReward preset total perIncrement +
              participantReward preset total perIncrement * PROPOSER_WEIGHT.toNat /
                (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)) := by
          simp only [syncRewardCap, ite_eq_left guard, totalState, perIncrementOk,
            participantReward]
        rw [sync]
        refine ⟨?_, syncRise⟩
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ⟨Nat.le_refl _, effectiveKept_data rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · cases synced
        exact ⟨Tail.refl _, (Rise.refl _).mono (Nat.zero_le _)⟩
    -- The weight reads the effective balances, which the steps before the attestations keep.
    obtain ⟨steady, flags, same, sets, slot⟩ :=
      attestationsStart_same started proposersOk slashingsOk
    obtain ⟨-, attestedSlot, attestedSets, -⟩ := rise_attestations altair
      (based_of_block altair same) attestedOk
    -- The block keeps the slot and the attesting sets, so its tail does too.
    have whole := setsKept_processBlock computed
    have tailSets : SetsKept attested after :=
      ⟨whole.1.trans ((sets.trans attestedSets).1).symm,
        whole.2.trans ((sets.trans attestedSets).2).symm⟩
    have tailSlot : after.slot = attested.slot :=
      (frame_processBlock computed).slot.trans (attestedSlot.trans slot).symm
    -- From Altair, the proposer earns a share of the base rewards of each flag newly set.
    --
    -- Each flag of each validator is newly set at most once in the previous and the current epoch.
    --
    -- So the proposer earns at most the rise of the weight of the flags, over 448.
    --
    -- The tail of the block keeps the flags of the registry at the attestations.
    obtain ⟨validators, low, grown, high, votes⟩ := attestation_weights altair steady flags
      sets slot (based_of_block altair same) attestedOk (tailKept.trans syncRise.1) tailSets
      tailSlot
    refine ⟨potential altair first (blockPerIncrement preset config state) first,
      potential altair first (blockPerIncrement preset config state) attested, low.le, grown,
      high, ?_, ?_⟩
    · -- The orbits that the cap reads are those where the attestations start.
      have epochs : getPreviousEpoch first = getPreviousEpoch state ∧
          getCurrentEpoch first = getCurrentEpoch state := by
        simp only [getPreviousEpoch, getCurrentEpoch, slot, and_self]
      rw [← steady.effectiveBalanceSum_eq, orbitFlagBound_eq, ← epochs.1, ← epochs.2,
        ← orbitAt_congr steady.2 steady.1 sets, ← orbitAt_congr steady.2 steady.1 sets]
      exact potential_le altair first (blockPerIncrement preset config state) attested
    · have whole := head.trans (slashed.trans ((votes.trans tail).trans syncRise.2))
      refine whole.mono (Nat.le_of_eq ?_)
      omega
  · -- Before Altair no sync aggregate runs, so the block ends with the operations.
    have same : after = run.operated :=
      processed.trans (run.result_of_lt_altair (Nat.lt_of_not_le altair))
    subst same
    have votes := rise_attestations_of_lt (Nat.lt_of_not_le altair) attestedOk
    have notPq : ¬Fork.pq ≤ fork := fun pq => altair (Nat.le_trans (by decide) pq)
    refine ⟨0, 0, ?_, Nat.le_refl _, ?_, Nat.zero_le _, ?_⟩
    · simp [flagRewardWeight, orbitFlagWeight, altair, notPq]
    · exact Nat.zero_le _
    · have whole := head.trans (slashed.trans (votes.trans tail))
      refine whole.mono (Nat.le_of_eq ?_)
      simp [syncRewardCap, altair]

/-- A block does not lower the slashed balances. -/
theorem processBlock_slashedBalanceSum_mono {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    slashedBalanceSum state ≤ slashedBalanceSum after := by
  obtain ⟨_, _, _, _, _, _, rise⟩ := processBlock_rise computed
  exact rise.1

/-- A block raises the balances plus the pending deposits by a bounded amount. -/
theorem processBlock_supply_le
    -- An execution engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The balances plus the pending deposits after the block are at most a sum of four terms.
    balanceSum after + pendingDepositSum after ≤
      -- The supply before, and the Gwei of the deposits and deposit requests of the block.
      balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        -- What the slashings pay: the rise of the slashed balances over the whistleblower quotient.
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- From Altair, the rise of the flag weight at the base reward of `state`, over 448.
        --
        -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
        --
        -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
        --
        -- From PQ an orbit attester's flags read its base reward times `C / K`.
        --
        -- The weight of the orbit's flags adds that part, and it is zero before PQ.
        (flagRewardWeight preset (blockPerIncrement preset config state) after +
            orbitFlagWeight preset (blockPerIncrement preset config state) after -
          (flagRewardWeight preset (blockPerIncrement preset config state) state +
            orbitFlagWeight preset (blockPerIncrement preset config state) state)) / 448 +
        -- The bound on what the sync aggregate pays.
        syncRewardCap preset state := by
  obtain ⟨low, high, lowLe, -, highLe, -, rise⟩ := processBlock_rise computed
  have share := Nat.div_le_div_right (c := 448) (show high - low ≤
    flagRewardWeight preset (blockPerIncrement preset config state) after +
        orbitFlagWeight preset (blockPerIncrement preset config state) after -
      (flagRewardWeight preset (blockPerIncrement preset config state) state +
        orbitFlagWeight preset (blockPerIncrement preset config state) state) by omega)
  have bound := rise.2
  unfold supply quotient at bound
  omega

/-- A block does not lower the weight of the flags with the orbit's.

The weight is read at the base reward of the state before it. -/
theorem processBlock_weights_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    flagRewardWeight preset (blockPerIncrement preset config state) state +
        orbitFlagWeight preset (blockPerIncrement preset config state) state ≤
      flagRewardWeight preset (blockPerIncrement preset config state) after +
        orbitFlagWeight preset (blockPerIncrement preset config state) after := by
  obtain ⟨low, high, lowLe, rises, highLe, -, -⟩ := processBlock_rise computed
  omega

/-- The weight of the orbit's flags is zero before PQ. -/
theorem orbitFlagWeight_of_lt_pq (early : fork < .pq) (perIncrement : Nat)
    (state : BeaconState preset fork) : orbitFlagWeight preset perIncrement state = 0 := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [orbitFlagWeight, notPq, ↓reduceDIte]

/-- Before PQ, a block raises the balances plus the pending deposits by a bounded amount.

The attestations pay at most the rise of the weight of the flags, over 448. -/
theorem processBlock_supply_le_of_lt {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (early : fork < .pq) (computed : processBlock config checks engine state block = .ok after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        (flagRewardWeight preset (blockPerIncrement preset config state) after -
          flagRewardWeight preset (blockPerIncrement preset config state) state) / 448 +
        syncRewardCap preset state := by
  have bound := processBlock_supply_le computed
  simp only [orbitFlagWeight_of_lt_pq early, Nat.add_zero] at bound
  exact bound

/-- A block raises the balances plus the pending deposits by at most a cap. -/
theorem processBlock_supply_le_cap
    -- An execution engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The balances plus the pending deposits after the block are at most a sum of four terms.
    balanceSum after + pendingDepositSum after ≤
      -- The supply before, and the Gwei of the deposits and deposit requests of the block.
      balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        -- The rise of the slashed balances over the whistleblower quotient.
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- A bound on the rewards of the block.
        blockRewardCap preset config state := by
  obtain ⟨low, high, -, -, -, highCap, rise⟩ := processBlock_rise computed
  have share := Nat.div_le_div_right (c := 448) (Nat.le_trans (Nat.sub_le high low) highCap)
  have bound := rise.2
  unfold supply quotient at bound
  unfold blockRewardCap
  omega

/-- At the turn of an attester slashing of a block, the supply is bounded. -/
theorem slashingTurn_supply_le
    -- An execution engine, the state before the block, the turn, the block and a position `j`.
    {engine : ExecutionEngine preset fork}
    {state turn : BeaconState preset fork} {block : BeaconBlock preset fork} {j : Nat}
    -- The turn is the state that the steps before the attester slashing at position `j` reach.
    (turned : SlashingTurn config checks engine state block j turn) :
    -- The balances plus the pending deposits at the turn are at most a sum of three terms.
    balanceSum turn + pendingDepositSum turn ≤
      -- They are the supply before the block, the Gwei of the deposits of the block, and a reward.
      balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        -- The reward is the rise of the slashed balances over the whistleblower quotient.
        (slashedBalanceSum turn - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  obtain ⟨input, proposed, started, proposersOk, attestersOk⟩ := turned
  rw [← Array.foldlM_toList] at proposersOk
  have rise := ((rise_operationsInput started).trans (rise_slashings proposersOk attestersOk)).2
  have split := blockDepositAmount_eq block.body
  unfold supply quotient at rise
  omega

/-- A block does not lower the weight of the flags, at the base reward of the state before it. -/
theorem processBlock_flagRewardWeight_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    flagRewardWeight preset (blockPerIncrement preset config state) state ≤
      flagRewardWeight preset (blockPerIncrement preset config state) after := by
  by_cases altair : .altair ≤ fork
  · obtain ⟨run, processed⟩ := processBlock_ok computed
    have started := OperationsInput.of_run run.input
    have synced : (if during : .altair ≤ fork ∧ fork < .izar then
        processSyncAggregate config checks run.operated during (block.body.syncAggregate during)
        else pure run.operated) = .ok after := processed ▸ run.syncAggregate_ok
    obtain ⟨proposersDone, first, attested, proposersOk, slashingsOk, attestedOk, -, -,
      tailKept⟩ := rise_operations run.operatedOk
    obtain ⟨steady, flags, -⟩ := attestationsStart_same started proposersOk slashingsOk
    have ends : Tail run.operated after := by
      split at synced
      · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ⟨Nat.le_refl _, effectiveKept_data rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · cases synced
        exact Tail.refl _
    have tail := tailKept.trans ends
    generalize blockPerIncrement preset config state = per
    -- The attestations keep the registry and only set flags, at any base rewards.
    have grows (base : Nat → Nat) (count : Nat) := foldlM_ok_invariant
      (fun b : BeaconState preset fork => b.validators = first.validators ∧
        flagSumOf base count (first.previousEpochParticipation altair) ≤
          flagSumOf base count (b.previousEpochParticipation altair) ∧
        flagSumOf base count (first.currentEpochParticipation altair) ≤
          flagSumOf base count (b.currentEpochParticipation altair))
      (fun b attestation c ⟨validators, previous, current⟩ ok => by
        have step := attestation_flagSumOf_le altair base count ok
        exact ⟨(processAttestation_registry ok).1.trans validators, previous.trans step.1,
          current.trans step.2⟩)
      ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩ attestedOk
    obtain ⟨validators, previous, current⟩ :=
      grows (baseAt first per) first.validators.data.size
    -- The registry and the flags where the attestations start are those before the block.
    have start (select : BeaconState preset fork → EpochParticipation preset fork)
        (same : select first = select state) :
        flagSumOf (baseAt first per) first.validators.data.size (select first) =
          flagSumOf (baseAt state per) state.validators.data.size (select state) := by
      rw [same]
      unfold flagSumOf
      rw [steady.2]
      refine congrArg List.sum (List.map_congr_left fun j member => ?_)
      simp only [baseAt, steady.1 j (List.mem_range.mp member)]
    -- The tail keeps the flags and the effective balances of the registry at the attestations.
    have ending (select : BeaconState preset fork → EpochParticipation preset fork)
        (same : ∀ j, j < attested.validators.data.size →
          (select after).data[j]? = (select attested).data[j]?) :
        flagSumOf (baseAt first per) first.validators.data.size (select attested) ≤
          flagSumOf (baseAt after per) after.validators.data.size (select after) := by
      have size : attested.validators.data.size = first.validators.data.size := by
        rw [validators]
      unfold flagSumOf
      rw [← size]
      refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left
        fun j member => ?_))) (sum_range_le_of_le _ tail.1)
      have inside := List.mem_range.mp member
      have kept : effectiveAt ⟨fork, first⟩ j = effectiveAt ⟨fork, attested⟩ j := by
        simp only [effectiveAt, validators]
      simp only [baseAt, same j inside, tail.2.1 j inside, kept]
    have one := start (fun s => s.previousEpochParticipation altair)
      (congrFun flags.1 altair)
    have two := start (fun s => s.currentEpochParticipation altair)
      (congrFun flags.2 altair)
    have three := ending (fun s => s.previousEpochParticipation altair)
      fun j inside => (tail.2.2 altair j inside).1
    have four := ending (fun s => s.currentEpochParticipation altair)
      fun j inside => (tail.2.2 altair j inside).2
    have base (s : BeaconState preset fork) :
        (fun j => ((s.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per) = baseAt s per := rfl
    simp only [flagRewardWeight, altair, ↓reduceDIte, base]
    omega
  · simp [flagRewardWeight, altair]

/-- A block keeps the total active balance, with its errors.

It keeps the slot, the activity in the current epoch and the earlier effective balances.

From PQ the active indices are the members of the attesting set, which the block keeps.

From PQ the block also keeps the size of the registry (`processBlock_validators_size`).

So from PQ each member reads the same effective balance, or lies outside both registries. -/
theorem processBlock_getTotalActiveBalance {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    getTotalActiveBalance after = getTotalActiveBalance state := by
  by_cases pq : Fork.pq ≤ fork
  · have size := processBlock_validators_size pq computed
    have kept := effectiveKept_processBlock computed
    have epoch : getCurrentEpoch after = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (frame_processBlock computed).slot]
    -- Each position reads the same effective balance in both registries.
    have effective : ∀ p, balanceAt after p = balanceAt state p := by
      intro p
      by_cases inside : p < state.validators.data.size
      · exact kept p inside
      · simp [balanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside),
          Array.getElem?_eq_none (by omega : after.validators.data.size ≤ p)]
    unfold getTotalActiveBalance getActiveValidatorIndicesChecked
    simp only [pq, ↓reduceDIte, epoch, (setsKept_processBlock computed).getAttestingSet_eq pq]
    cases getAttestingSet state pq (getCurrentEpoch state) with
    | error => rfl
    | ok attestingSet =>
      simp only [bind, Except.bind, pure, Except.pure]
      exact getTotalBalance_eq_of_size size effective
  · -- Before PQ no attesting set is read.
    have early := Nat.lt_of_not_le pq
    exact DirectSafety.total_active_congr_atFork
      ((forkActiveKept_processBlock computed).mono (getCurrentEpoch_le_activityFixedEpoch state))
      (by simp only [getCurrentEpoch, (frame_processBlock computed).slot])
      (effectiveKept_processBlock computed)
      (fun pq _ => (setsKept_processBlock computed).getAttestingSet_eq pq _)
      (AttestingSetsInRange.of_lt early state) (AttestingSetsInRange.of_lt early after)

/-- A block keeps the reward curve, including the all-active stake read at PQ. -/
theorem processBlock_baseRewardTotal {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    getBaseRewardTotal config after = getBaseRewardTotal config state := by
  have active := stepKeeps_processBlock computed
  exact baseTotal_congr active.2.1 active.2.2 (effectiveKept_processBlock computed)

/-- A block keeps the base reward of one increment. -/
theorem processBlock_blockPerIncrement {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    blockPerIncrement preset config after = blockPerIncrement preset config state := by
  simp only [blockPerIncrement, processBlock_baseRewardTotal computed]

/-- A block keeps the participation flags, except through its attestations. -/
theorem processBlock_participationKept
    -- An execution engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Up to the attestations, at `first`, the size of the registry stays.
    ∃ first attested, first.validators.data.size = state.validators.data.size ∧
      -- Up to the attestations, both lists of flags stay.
      ParticipationKept state first ∧
      -- The attestations of the block take `first` to `attested`.
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) first =
          .ok attested ∧
      -- After them, the registry does not shrink.
      attested.validators.data.size ≤ after.validators.data.size ∧
      -- After them, the flags below the earlier size of the registry stay.
      ParticipationKeptBelow attested after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  obtain ⟨_, first, attested, proposersOk, slashingsOk, attestedOk, -, -, tail⟩ :=
    rise_operations run.operatedOk
  obtain ⟨steady, kept, -⟩ := attestationsStart_same (.of_run run.input) proposersOk slashingsOk
  have synced : ParticipationKept run.operated run.result :=
    run.syncedStep_of ParticipationKept ParticipationKept.refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl⟩
  exact ⟨first, attested, steady.2, kept, attestedOk,
    Nat.le_trans tail.1 run.frame_syncAggregate.registryGrows, tail.2.2.trans synced.below tail.1⟩

/-- From Gloas, a block keeps the flags of every position, with no bound by the registry.

The registry of a block grows only by deposits of the block, and a block from Gloas has none.

So the attestations only set flags, and the steps after them keep both lists. -/
theorem processBlock_participationKept_of_gloas {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork)
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ first attested, ParticipationKept state first ∧
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) first =
          .ok attested ∧
      ParticipationKept attested after := by
  obtain ⟨blockRun, processed⟩ := processBlock_ok computed
  have started := OperationsInput.of_run blockRun.input
  have operated := blockRun.operatedOk
  have synced : (if during : .altair ≤ fork ∧ fork < .izar then
      processSyncAggregate config checks blockRun.operated during
        (block.body.syncAggregate during)
      else pure blockRun.operated) = .ok after := processed ▸ blockRun.syncAggregate_ok
  replace synced : ParticipationKept blockRun.operated after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl⟩
    · cases synced
      exact ParticipationKept.refl _
  unfold processOperations at operated
  split at operated
  · obtain ⟨run, result⟩ := processOperationsGloas_steps operated
    rw [result, run.result_eq_changed] at synced
    obtain ⟨-, kept, -⟩ :=
      attestationsStart_same started run.proposerSlashedOk run.attesterSlashedOk
    exact ⟨_, _, kept, run.attestedOk,
      ((ParticipationKept.foldlM (fun _ _ _ ok => (fixed_voluntaryExit ok).flags)
          run.exitedOk).trans
        (ParticipationKept.foldlM (fun _ _ _ ok => (fixed_blsChange ok).flags)
          run.changedOk)).trans synced⟩
  · rename_i notGloas
    exact absurd gloas notGloas

/-- A withdrawal request keeps the balances. -/
theorem processWithdrawalRequest_balances {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    t.balances = s.balances :=
  (fixed_withdrawalRequest computed).1

/-- Before Heze, the operations of a block take its input to the state where its requests start.

They run the slashings, the attestations, the deposits, the exits and the credential changes.

The requests of the block run there from Electra to Fulu only.

From Gloas they run with the parent payload instead, before the operations. -/
def RequestsStart (config : Config) (checks : SignatureChecks) (body : BeaconBlockBody preset fork)
    (parentSlot : Slot) (before : fork < .hegota) (input changed : BeaconState preset fork) :
    Prop :=
  ∃ proposersDone slashingsDone attested deposited exited : BeaconState preset fork,
    body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) input =
      .ok proposersDone ∧
    body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
      proposersDone = .ok slashingsDone ∧
    body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
      slashingsDone = .ok attested ∧
    (body.deposits before).data.toList.foldlM (processDeposit config checks before) attested =
      .ok deposited ∧
    (body.voluntaryExits (Nat.lt_trans before (by decide))).data.toList.foldlM
      (processVoluntaryExit config checks) deposited =
      .ok exited ∧
    processBlsToExecutionChanges config checks exited body = .ok changed

/-- From Electra to Fulu, the operations of a block reach the start of its requests and run them. -/
theorem processOperations_requestsStart
    -- The states before and after, a block body and the slot of the parent.
    {input last : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (gloas : ¬ .glamsterdam ≤ fork)
    -- The operations of the body take `input` to `last`.
    (computed : processOperations config checks input body parentSlot = .ok last) :
    -- The operations before the requests take `input` to some `changed`.
    ∃ changed, RequestsStart config checks body parentSlot
        (Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide)) input changed ∧
      -- The execution requests of the body take `changed` to `last`.
      processExecutionRequests config changed body ⟨electra, Nat.lt_of_not_le gloas⟩ =
        .ok last := by
  unfold processOperations at computed
  simp only [gloas, electra, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList]
    at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, _,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  exact ⟨changed, ⟨_, _, _, _, _, proposersOk, attestersOk, attestedOk, depositedOk, exitsOk,
    changesOk⟩, requestsOk⟩

/-- The operations of a block reach one start of its requests. -/
private theorem requestsStart_unique {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {before : fork < .hegota} {input one two : BeaconState preset fork}
    (first : RequestsStart config checks body parentSlot before input one)
    (second : RequestsStart config checks body parentSlot before input two) : one = two := by
  obtain ⟨_, _, _, _, _, proposers, attesters, attested, deposited, exited, changed⟩ := first
  obtain ⟨_, _, _, _, _, proposers', attesters', attested', deposited', exited', changed'⟩ :=
    second
  cases proposers.symm.trans proposers'
  cases attesters.symm.trans attesters'
  cases attested.symm.trans attested'
  cases deposited.symm.trans deposited'
  cases exited.symm.trans exited'
  cases changed.symm.trans changed'
  rfl

/-- The slashed balances where the requests start are at most those after the operations. -/
private theorem slashed_requestsStart {input last changed : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot} {before : fork < .hegota}
    (computed : processOperations config checks input body parentSlot = .ok last)
    (reached : RequestsStart config checks body parentSlot before input changed) :
    slashedBalanceSum changed ≤ slashedBalanceSum last := by
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨_, _, _, _, _, proposersOk, attestersOk, attestedOk, depositedOk, exitsOk,
      changesOk⟩ := reached
    obtain ⟨run, rfl⟩ := processOperations_steps_of_gloas gloas computed
    -- From Gloas the block holds no deposit, so the requests start after the changes.
    rw [Array.toList_eq_nil_iff.mpr
      (Array.size_eq_zero_iff.mp (Deposits.size_of_gloas gloas (body.deposits before)))]
      at depositedOk
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at depositedOk
    subst depositedOk
    unfold processBlsToExecutionChanges at changesOk
    have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
    have early : fork < .izar := Nat.lt_trans before (by decide)
    -- Before Izar the exits and the changes are those that the body holds.
    have runExits := run.exitedOk
    have runChanges := run.changedOk
    simp only [BeaconBlockBody.exits, early, ↓reduceDIte] at runExits
    simp only [BeaconBlockBody.credentialChanges, capella, early, and_self, ↓reduceDIte]
      at runChanges
    simp only [capella, early, and_self, ↓reduceDIte, ← Array.foldlM_toList] at changesOk
    cases run.proposerSlashedOk.symm.trans proposersOk
    cases run.attesterSlashedOk.symm.trans attestersOk
    cases run.attestedOk.symm.trans attestedOk
    cases runExits.symm.trans exitsOk
    cases runChanges.symm.trans changesOk
    -- The operations end in the state after the changes, where the requests start.
    exact (congrArg slashedBalanceSum run.result_eq_changed).ge
  by_cases electra : .pectra ≤ fork
  · obtain ⟨_, reached', requested⟩ := processOperations_requestsStart electra gloas computed
    cases requestsStart_unique reached' reached
    exact (rise_executionRequests requested).1
  unfold processOperations at computed
  simp only [gloas, electra, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, _,
    exitsOk, _, changesOk, rfl⟩ := computed
  cases requestsStart_unique ⟨_, _, _, _, _, proposersOk, attestersOk, attestedOk, depositedOk,
    exitsOk, changesOk⟩ reached
  exact Nat.le_refl _

/-- Before Heze, the supply where the requests of a block start is within the cap of the block. -/
theorem processBlock_supply_le_cap_of_requestsStart
    -- An execution engine, the states along the block, and the block.
    {engine : ExecutionEngine preset fork}
    {state after input changed : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The steps before the operations take `state` to `input`.
    (started : OperationsInput config checks engine state block input)
    -- The fork is before Heze.
    {before : fork < .hegota}
    -- The operations before the requests take `input` to `changed`.
    (reached : RequestsStart config checks block.body state.latestBlockHeader.slot before input
      changed) :
    -- The supply at `changed` is at most the cap that bounds the supply after the whole block.
    balanceSum changed + pendingDepositSum changed ≤
      -- The supply before, and the Gwei of the deposits and deposit requests of the block.
      balanceSum state + pendingDepositSum state + blockDepositAmount block.body +
        -- The rise of the slashed balances over the whole block, over the whistleblower quotient.
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- A bound on the rewards of the block.
        blockRewardCap preset config state := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  cases OperationsInput.unique (.of_run run.input) started
  obtain ⟨proposersDone, first, attested, proposersOk, slashingsOk, attestedOk, slashed, -,
    -⟩ := rise_operations run.operatedOk
  have changedLe := slashed_requestsStart run.operatedOk reached
  obtain ⟨proposersDone', first', attested', deposited, exited, proposersOk', slashingsOk',
    attestedOk', depositedOk, exitsOk, changesOk⟩ := reached
  cases proposersOk.symm.trans proposersOk'
  cases slashingsOk.symm.trans slashingsOk'
  cases attestedOk.symm.trans attestedOk'
  have head := rise_operationsInput started
  have deposits := Rise.foldlM (amount := fun deposit : Deposit => deposit.data.amount.toNat)
    (fun _ _ _ ok => rise_deposit ok) depositedOk
  have exits := Rise.foldlM_zero (fun _ _ _ ok => (fixed_voluntaryExit ok).rise) exitsOk
  have changes := rise_blsToExecutionChanges changesOk
  -- The attestations pay at most the cap on the flags, and the slashed balances grow after.
  obtain ⟨votes, ends⟩ : Rise ((2 * (effectiveBalanceSum state /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * blockPerIncrement preset config state *
        flagWeightTotal fork +
        orbitFlagBound preset config state) / 448)
      first attested ∧ slashedBalanceSum run.operated ≤ slashedBalanceSum after := by
    by_cases altair : .altair ≤ fork
    · -- The sync aggregate, when the block has one, only raises the slashed balances.
      have synced : (if during : .altair ≤ fork ∧ fork < .izar then
          processSyncAggregate config checks run.operated during (block.body.syncAggregate during)
          else pure run.operated) = .ok after := processed ▸ run.syncAggregate_ok
      have syncSlashed : slashedBalanceSum run.operated ≤ slashedBalanceSum after := by
        split at synced
        · exact (rise_syncAggregate synced).choose_spec.choose_spec.2.2.1
        · cases synced
          exact Nat.le_refl _
      obtain ⟨steady, -, same, sets, slot⟩ :=
        attestationsStart_same started proposersOk slashingsOk
      obtain ⟨-, -, -, -, votes⟩ :=
        rise_attestations altair (based_of_block altair same) attestedOk
      refine ⟨votes.mono ?_, syncSlashed⟩
      -- The orbits that the cap reads are those where the attestations start.
      have epochs : getPreviousEpoch first = getPreviousEpoch state ∧
          getCurrentEpoch first = getCurrentEpoch state := by
        simp only [getPreviousEpoch, getCurrentEpoch, slot, and_self]
      rw [← steady.effectiveBalanceSum_eq, orbitFlagBound_eq, ← epochs.1, ← epochs.2,
        ← orbitAt_congr steady.2 steady.1 sets, ← orbitAt_congr steady.2 steady.1 sets]
      exact Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _)
        (potential_le altair first (blockPerIncrement preset config state) attested))
    · -- Before Altair no sync aggregate runs, so the block ends with the operations.
      have same : after = run.operated :=
        processed.trans (run.result_of_lt_altair (Nat.lt_of_not_le altair))
      subst same
      exact ⟨(rise_attestations_of_lt (Nat.lt_of_not_le altair) attestedOk).mono
        (Nat.zero_le _), Nat.le_refl _⟩
  have whole := head.trans (slashed.trans (votes.trans (deposits.trans (exits.trans changes))))
  have bound := whole.2
  have amount : parentAmount block.body +
      ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum ≤
        blockDepositAmount block.body := by
    rw [blockDepositAmount_eq]
    unfold ownAmount
    simp only [before, ↓reduceDIte]
    omega
  have share := Nat.div_le_div_right (c := quotient preset fork)
    (Nat.sub_le_sub_right (Nat.le_trans changedLe ends) (slashedBalanceSum state))
  unfold supply quotient at bound share
  unfold blockRewardCap
  omega

/-- The base reward of one increment at a total active balance of one increment, its largest. -/
def Preset.largestPerIncrement (preset : Preset) : Nat :=
  preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt

/-- A bound on the weight of the flags, for a sum of effective balances within a budget.

It takes the largest base reward of one increment.

The factor 2 counts the previous and the current epoch.

The three flags weigh 54 before PQ and 56 from PQ.

The weights before PQ: Altair beacon chain specification, §Constants, Incentivization weights. -/
def flagWeightBound (preset : Preset) (fork : Fork) (budget : Nat) : Nat :=
  2 * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * preset.largestPerIncrement *
    flagWeightTotal fork

/-- From PQ, a bound on the weight of the orbit's flags.

The registry has at most `size` validators, and the effective balances are within a budget.

Each epoch's orbit pays at most its candidate count times the largest base reward.

The count is at most the registry (`AttestingSetsCounted`).

A base reward is at most the budget's increments times the largest base reward of one increment.

The factor 2 counts the previous and the current epoch, and 56 the weights of the three flags.

It is zero before PQ. -/
def orbitWeightBound (preset : Preset) (fork : Fork) (size budget : Nat) : Nat :=
  if .pq ≤ fork then
    2 * size * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement) * 56
  else 0

/-- A bound on what the sync aggregate of one block pays, for effective balances within a budget.

The increments of the active balance, times the base reward of one, are at most `F * (√A + 2)`.

Here `F` is the base reward factor and `A` the total active balance.

The bound puts the budget in place of that total. -/
def syncRewardBound (preset : Preset) (budget : Nat) : Nat :=
  let participant := preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2) *
    SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat /
      preset.SLOTS_PER_EPOCH.toNat / preset.SYNC_COMMITTEE_SIZE.toNat
  preset.SYNC_COMMITTEE_SIZE.toNat * (participant + participant * PROPOSER_WEIGHT.toNat /
    (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat))

/-- A base reward of one increment at a total of at least one increment is at most its largest.

That largest value is the one at a total of exactly one increment. -/
private theorem baseRewardPerIncrement_bound {total per : Gwei}
    (computed : getBaseRewardPerIncrement preset total = .ok per)
    (low : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat) :
    per.toNat ≤ preset.largestPerIncrement := by
  unfold getBaseRewardPerIncrement liftArith at computed
  cases product : Uint64.mulChecked preset.EFFECTIVE_BALANCE_INCREMENT
      preset.BASE_REWARD_FACTOR with
  | error => simp [product, bind, Except.bind, Except.mapError] at computed
  | ok product' =>
  cases divided : Uint64.divChecked product' (Uint64.integerSquareroot total) with
  | error => simp [product, divided, bind, Except.bind, Except.mapError] at computed
  | ok quotient =>
  simp only [product, divided, bind, Except.bind, Except.mapError, Except.ok.injEq] at computed
  subst computed
  obtain ⟨-, productNat⟩ := Uint64.mulChecked_ok_iff.mp product
  obtain ⟨-, perNat⟩ := Uint64.divChecked_ok_iff.mp divided
  rw [perNat, productNat, Uint64.toNat_integerSquareroot, Preset.largestPerIncrement]
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0
  · simp [zero]
  · exact Nat.div_le_div_left (Nat.sqrt_le_sqrt low) (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero zero))

/-- The base reward of one increment that a block reads is at most its largest value. -/
theorem blockPerIncrement_le (state : BeaconState preset fork) :
    blockPerIncrement preset config state ≤ preset.largestPerIncrement := by
  unfold blockPerIncrement
  split
  · cases readState : getBaseRewardTotal config state with
    | error => simp
    | ok read =>
      cases perState : getBaseRewardPerIncrement preset read with
      | error => simp only [perState]; exact Nat.zero_le _
      | ok per =>
        -- The total of the curve is at least an increment.
        --
        -- Before PQ it is the total active balance, and from PQ the active stake.
        --
        -- Each is a total balance.
        have low : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ read.toNat := by
          unfold getBaseRewardTotal at readState
          split at readState
          · unfold getTotalActiveStake at readState
            obtain ⟨_, -, summed⟩ := bind_ok_iff.mp readState
            exact le_getTotalBalance summed
          · exact (getTotalActiveBalance_bounds readState).1
        simpa [perState] using baseRewardPerIncrement_bound perState low
  · exact Nat.zero_le _

/-- The weight of the flags is within its bound, for a sum of effective balances within the budget.

It reads the base reward of one increment of the state. -/
theorem flagRewardWeight_le_flagWeightBound {state : BeaconState preset fork} {budget : Nat}
    (budgeted : effectiveBalanceSum state ≤ budget) :
    flagRewardWeight preset (blockPerIncrement preset config state) state ≤
      flagWeightBound preset fork budget := by
  refine (flagRewardWeight_le _ state).trans ?_
  unfold flagWeightBound
  exact Nat.mul_le_mul_right (flagWeightTotal fork) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 (Nat.div_le_div_right budgeted)) (blockPerIncrement_le state))

/-- The sync bound covers the cap of the sync aggregate, for effective balances within the budget.

The budget must cover one increment. -/
theorem syncRewardCap_le {state : BeaconState preset fork} {budget : Nat}
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget) :
    syncRewardCap preset state ≤ syncRewardBound preset budget := by
  have sumLe : effectiveBalanceSum state ≤ budget := le_trans (le_max_right _ _) budgeted
  have incLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget :=
    le_trans (le_max_left _ _) budgeted
  unfold syncRewardCap syncRewardBound
  by_cases altair : .altair ≤ fork ∧ fork < .izar
  · simp only [ite_eq_left altair]
    cases totalState : getTotalActiveBalance state with
    | error => simp
    | ok total =>
      obtain ⟨-, high⟩ := getTotalActiveBalance_bounds totalState
      have totalLe : total.toNat ≤ budget := le_trans high (max_le incLe sumLe)
      cases perState : getBaseRewardPerIncrement preset total with
      | error => simp only [perState]; exact Nat.zero_le _
      | ok per =>
        -- The increments of the total times the base reward of one grow as the root of the total.
        have rewards : total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat ≤
            preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2) := by
          rw [toNat_getBaseRewardPerIncrement perState]
          rcases Nat.eq_zero_or_pos total.toNat with zero | positive
          · simp [zero]
          · exact (div_mul_div_sqrt_le positive _).trans
              (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt totalLe) 2))
        simp only [perState]
        gcongr
  · simp [altair]

/-- From PQ, the orbit of an epoch with all three flags weighs at most this bound.

The bound is its candidates times the largest base reward, times 56.

`budget` bounds each effective balance: the sum of them, or an individual cap. -/
private theorem orbitAt_le {state : BeaconState preset fork} {budget size : Nat}
    (ceiling : ∀ i, effectiveAt ⟨fork, state⟩ i ≤ budget) (counted : AttestingSetsCounted state)
    (sized : state.validators.data.size ≤ size) (epoch : Epoch) :
    orbitAt state (blockPerIncrement preset config state) epoch ≤
      size * (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement) *
        56 := by
  unfold orbitAt
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    cases read : getAttestingSet state pq epoch with
    | error => simp
    | ok attestingSet =>
      simp only
      refine Nat.mul_le_mul_right 56 ?_
      set top := budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement
      set count := attestingSet.orbitCandidateCount.toNat
      set width := attestingSet.orbit.data.size
      -- Each member's base reward is at most the largest one.
      have each : ∀ i : ValidatorIndex,
          baseAt state (blockPerIncrement preset config state) i.toNat ≤ top := by
        intro i
        unfold baseAt
        exact Nat.mul_le_mul (Nat.div_le_div_right (ceiling _)) (blockPerIncrement_le state)
      have terms := sum_map_le_sum_map (xs := attestingSet.orbit.data.toList)
        (f := fun i => baseAt state (blockPerIncrement preset config state) i.toNat * count / width -
          baseAt state (blockPerIncrement preset config state) i.toNat)
        (g := fun _ => top * count / width)
        fun i _ => (Nat.sub_le _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (each i)))
      have constant : ((attestingSet.orbit.data.toList.map fun _ => top * count / width).sum) =
          width * (top * count / width) := by
        simp [List.sum_replicate, width]
      have scaled : width * (top * count / width) ≤ top * count := Nat.mul_div_le _ _
      have bounded : top * count ≤ size * top := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ ((counted pq epoch attestingSet read).trans sized)
      omega
  · simp only [pq, ↓reduceDIte]
    exact Nat.zero_le _

/-- Each effective balance is at most their sum. -/
private theorem effectiveAt_le_sum (state : BeaconState preset fork) (i : Nat) :
    effectiveAt ⟨fork, state⟩ i ≤ effectiveBalanceSum state := by
  rw [effectiveBalanceSum_eq_sum_range]
  by_cases inside : i < state.validators.data.size
  · exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr inside, rfl⟩)
  · simp [effectiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- From PQ, the uplift bound on the orbit's flags is within `orbitWeightBound`.

This holds for any `c` that bounds each effective balance. -/
private theorem orbitFlagBound_le_weight {state : BeaconState preset fork} {c size : Nat}
    (ceiling : ∀ i, effectiveAt ⟨fork, state⟩ i ≤ c) (counted : AttestingSetsCounted state)
    (sized : state.validators.data.size ≤ size) :
    orbitFlagBound preset config state ≤ orbitWeightBound preset fork size c := by
  rw [orbitFlagBound_eq]
  unfold orbitWeightBound
  by_cases pq : Fork.pq ≤ fork
  · have previous := orbitAt_le (config := config) ceiling counted sized (getPreviousEpoch state)
    have current := orbitAt_le (config := config) ceiling counted sized (getCurrentEpoch state)
    simp only [pq, ↓reduceIte]
    have shape : 2 * size * (c / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        preset.largestPerIncrement) * 56 =
        size * (c / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement) * 56 +
        size * (c / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement) *
          56 := by
      simp only [Nat.mul_assoc]
      omega
    omega
  · simp [orbitAt, pq]

/-- The cap on the rewards of a block is within the bounds on the flags and on the sync aggregate.

The flags count over 448, the proposer share.

The sum of the effective balances must be within the budget, which must cover one increment.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights.

From PQ the orbits add their bound, for a registry of at most `size` validators.

The candidates of each set must be within the registry, as along a run (`Run.attestingSetsCounted`).
-/
theorem blockRewardCap_le {state : BeaconState preset fork} {budget size : Nat}
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (counted : AttestingSetsCounted state) (sized : state.validators.data.size ≤ size) :
    blockRewardCap preset config state ≤
      (flagWeightBound preset fork budget + orbitWeightBound preset fork size budget) / 448 +
        syncRewardBound preset budget := by
  have sumLe : effectiveBalanceSum state ≤ budget := le_trans (le_max_right _ _) budgeted
  have flags : 2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      blockPerIncrement preset config state * flagWeightTotal fork ≤
        flagWeightBound preset fork budget := by
    unfold flagWeightBound
    exact Nat.mul_le_mul_right (flagWeightTotal fork) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.div_le_div_right sumLe)) (blockPerIncrement_le state))
  have orbit : orbitFlagBound preset config state ≤ orbitWeightBound preset fork size budget :=
    orbitFlagBound_le_weight (fun i => (effectiveAt_le_sum state i).trans sumLe) counted sized
  unfold blockRewardCap
  exact Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add flags orbit))
    (syncRewardCap_le budgeted)

/-- The run-facing form of `blockRewardCap_le`.

For each index, the orbit's bound reads the smaller of the whole budget and an individual cap.

That cap is on the index's effective balance.

On a run `capMaxAt` bounds each effective balance more tightly than the whole budget. -/
theorem blockRewardCap_le_of_cap {state : BeaconState preset fork} {budget size cap : Nat}
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    (counted : AttestingSetsCounted state) (sized : state.validators.data.size ≤ size) :
    blockRewardCap preset config state ≤
      (flagWeightBound preset fork budget + orbitWeightBound preset fork size (min budget cap)) /
          448 +
        syncRewardBound preset budget := by
  have sumLe : effectiveBalanceSum state ≤ budget := le_trans (le_max_right _ _) budgeted
  have flags : 2 * (effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      blockPerIncrement preset config state * flagWeightTotal fork ≤
        flagWeightBound preset fork budget := by
    unfold flagWeightBound
    exact Nat.mul_le_mul_right (flagWeightTotal fork) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (Nat.div_le_div_right sumLe)) (blockPerIncrement_le state))
  -- Each effective balance is at most the budget, and at most its own cap.
  have ceiling : ∀ i, effectiveAt ⟨fork, state⟩ i ≤ min budget cap := by
    intro i
    refine le_min ((effectiveAt_le_sum state i).trans sumLe) ?_
    by_cases inside : i < state.validators.data.size
    · simpa [effectiveAt, Array.getElem?_eq_getElem inside] using
        capped _ (Array.getElem_mem inside)
    · simp [effectiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  unfold blockRewardCap
  exact Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add flags
    (orbitFlagBound_le_weight ceiling counted sized))) (syncRewardCap_le budgeted)

/-- From PQ, the weight of the orbit's flags is within the state's bound on them. -/
theorem orbitFlagWeight_le_bound (state : BeaconState preset fork) :
    orbitFlagWeight preset (blockPerIncrement preset config state) state ≤
      orbitFlagBound preset config state := by
  rw [orbitFlagBound_eq]
  unfold orbitFlagWeight
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    exact Nat.add_le_add (flagSumOf_orbitBase_le _ _ _ _ _) (flagSumOf_orbitBase_le _ _ _ _ _)
  · simp only [pq, ↓reduceDIte]
    exact Nat.zero_le _

/-- From PQ, the weight of the orbit's flags is within `orbitWeightBound`.

It reads the base reward of one increment of the state.

`c` bounds each effective balance, and the counts of the sets are within the registry.

The registry has at most `size` validators. -/
theorem orbitFlagWeight_le_weight {state : BeaconState preset fork} {c size : Nat}
    (ceiling : ∀ i, effectiveAt ⟨fork, state⟩ i ≤ c) (counted : AttestingSetsCounted state)
    (sized : state.validators.data.size ≤ size) :
    orbitFlagWeight preset (blockPerIncrement preset config state) state ≤
      orbitWeightBound preset fork size c := by
  exact (orbitFlagWeight_le_bound state).trans
    (orbitFlagBound_le_weight (config := config) ceiling counted sized)

/-- From PQ, take the orbit candidates of the sets of the previous and the current epoch.

From PQ they stand on at least the ejection balance each, against the base-reward total:

`C · EJECTION_BALANCE ≤ total`.

These are the two reads of the orbit's flag charge (`orbitFlagBound`).

This is a scenario assumption, not a run fact.

Nothing in the transition keeps the candidates' effective balances high enough, on average.

High enough means at or above the ejection balance.

An ejected validator stays an active, unslashed candidate until its exit epoch.

PQ-FORK.md records the scenario rulings it follows. -/
def TotalActiveFloor (config : Config) (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (epoch : Epoch), epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state →
    ∀ (attestingSet : AttestingSet preset) (total : Gwei),
      getAttestingSet state pq epoch = .ok attestingSet →
      getBaseRewardTotal config state = .ok total →
        attestingSet.orbitCandidateCount.toNat * config.EJECTION_BALANCE.toNat ≤ total.toNat

/-- From PQ, a bound on the weight of the orbit's flags under the floor.

Each epoch's orbit adds at most 56 times its candidate count times the largest base reward.

The floor bounds the candidate count times the reward per increment by `(√T + 3) · INC · F / E`.

`c` bounds each effective balance, and the total is at most the budget. -/
def orbitFloorBound (preset : Preset) (config : Config) (c budget : Nat) : Nat :=
  2 * 56 * (c / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
    ((budget.sqrt + 3) *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat) /
      config.EJECTION_BALANCE.toNat)

/-- Let the count times `E` be at most the total `T` that the base reward reads.

Then the count times the base reward of one increment is at most `(√T + 3) · INC · F / E`. -/
theorem count_mul_perIncrement_le {count total ejection key : Nat} (positive : 0 < ejection)
    (floor : count * ejection ≤ total) :
    count * (key / total.sqrt) ≤ (total.sqrt + 3) * key / ejection := by
  rcases Nat.eq_zero_or_pos total.sqrt with root | root
  · simp [root]
  set r := total.sqrt
  -- The total is below `(r + 1)^2`, so at most `r * (r + 3)`.
  have below : total < (r + 1) * (r + 1) := by
    have := Nat.lt_succ_sqrt' total
    simpa [Nat.pow_two] using this
  have within : total ≤ r * (r + 3) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at below ⊢
    omega
  apply (Nat.le_div_iff_mul_le positive).mpr
  calc count * (key / r) * ejection = count * ejection * (key / r) := Nat.mul_right_comm _ _ _
    _ ≤ total * (key / r) := Nat.mul_le_mul_right _ floor
    _ ≤ r * (r + 3) * (key / r) := Nat.mul_le_mul_right _ within
    _ = (r + 3) * (r * (key / r)) := by rw [Nat.mul_comm r, Nat.mul_assoc]
    _ ≤ (r + 3) * key := Nat.mul_le_mul_left _ (Nat.mul_div_le key r)

/-- From PQ, the bound on the orbit's flags is within `orbitFloorBound` under `TotalActiveFloor`.

`c` bounds each effective balance, and the base-reward total is at most the budget. -/
theorem orbitFlagBound_le_floor {state : BeaconState preset fork} {c budget : Nat}
    (ejection : 0 < config.EJECTION_BALANCE.toNat)
    (ceiling : ∀ i, effectiveAt ⟨fork, state⟩ i ≤ c) (floor : TotalActiveFloor config state)
    (totalLe : ∀ total, getBaseRewardTotal config state = .ok total → total.toNat ≤ budget) :
    orbitFlagBound preset config state ≤ orbitFloorBound preset config c budget := by
  set per := blockPerIncrement preset config state
  set key := preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set cap := (budget.sqrt + 3) * key / config.EJECTION_BALANCE.toNat
  -- Each candidate counts at most 56 times the largest base reward.
  --
  -- The floor bounds the candidate count times the reward per increment by `cap`.
  have each : ∀ epoch, (epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state) →
      orbitAt state per epoch ≤ 56 * (c / inc) * cap := by
    intro epoch recent
    unfold orbitAt
    by_cases pq : Fork.pq ≤ fork
    · simp only [pq, ↓reduceDIte]
      cases read : getAttestingSet state pq epoch with
      | error => simp
      | ok attestingSet =>
        simp only
        set count := attestingSet.orbitCandidateCount.toNat
        set width := attestingSet.orbit.data.size
        -- Each member's base reward is at most the largest one.
        have baseLe : ∀ i : ValidatorIndex, baseAt state per i.toNat ≤ c / inc * per := by
          intro i
          unfold baseAt
          exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (ceiling _))
        have terms := sum_map_le_sum_map (xs := attestingSet.orbit.data.toList)
          (f := fun i => baseAt state per i.toNat * count / width - baseAt state per i.toNat)
          (g := fun _ => c / inc * per * count / width)
          fun i _ => (Nat.sub_le _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (baseLe i)))
        have constant : ((attestingSet.orbit.data.toList.map
            fun _ => c / inc * per * count / width).sum) = width * (c / inc * per * count / width) := by
          simp [List.sum_replicate, width]
        have scaled : width * (c / inc * per * count / width) ≤ c / inc * per * count :=
          Nat.mul_div_le _ _
        -- The floor bounds the count times the base reward of one increment.
        have product : count * per ≤ cap := by
          unfold per blockPerIncrement
          have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) pq
          simp only [altair, ↓reduceIte]
          split
          case h_2 => simp
          rename_i total totalOk
          split
          case h_2 => simp
          rename_i perIncrement perOk
          · rw [toNat_getBaseRewardPerIncrement perOk]
            refine (count_mul_perIncrement_le ejection
                (floor pq epoch recent attestingSet total read totalOk)).trans
                (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
                  (Nat.sqrt_le_sqrt (totalLe total totalOk)) 3)))
        have rearranged : c / inc * per * count = c / inc * (count * per) := by
          rw [Nat.mul_assoc, Nat.mul_comm per]
        have capped : c / inc * per * count ≤ c / inc * cap := by
          rw [rearranged]
          exact Nat.mul_le_mul_left _ product
        have : (attestingSet.orbit.data.toList.map fun i =>
            baseAt state per i.toNat * count / width - baseAt state per i.toNat).sum ≤
            c / inc * cap := by omega
        calc _ ≤ c / inc * cap * 56 := Nat.mul_le_mul_right 56 this
          _ = 56 * (c / inc) * cap := by rw [Nat.mul_comm _ 56, ← Nat.mul_assoc]
    · simp only [pq, ↓reduceDIte]
      exact Nat.zero_le _
  have previous := each (getPreviousEpoch state) (.inl rfl)
  have current := each (getCurrentEpoch state) (.inr rfl)
  rw [orbitFlagBound_eq]
  unfold orbitFloorBound
  have shape : 2 * 56 * (c / inc) * cap = 56 * (c / inc) * cap + 56 * (c / inc) * cap := by
    rw [show 2 * 56 = 56 + 56 from rfl, Nat.add_mul, Nat.add_mul]
  exact (Nat.add_le_add previous current).trans shape.ge

/-- The mainnet orbit weight at Izar's cap, 8192 ETH, and budget `2^57` Gwei. -/
theorem orbitFloorBound_mainnet :
    orbitFloorBound Preset.mainnet Config.mainnet Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
      (2 ^ 57) = 1393230062551040 := by
  have root : (2 ^ 57 : Nat).sqrt = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  unfold orbitFloorBound
  rw [root]
  decide

/-- Before PQ, the cap on the rewards of a block is within the bounds on the flags and the sync.

The flags count over 448, the proposer share.

The sum of the effective balances must be within the budget, which must cover one increment. -/
theorem blockRewardCap_le_of_lt {state : BeaconState preset fork} {budget : Nat}
    (early : fork < .pq)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget) :
    blockRewardCap preset config state ≤
      flagWeightBound preset fork budget / 448 + syncRewardBound preset budget := by
  have bound := blockRewardCap_le (config := config) budgeted (.of_lt early state)
    (Nat.le_refl state.validators.data.size)
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simpa only [orbitWeightBound, notPq, ↓reduceIte, Nat.add_zero] using bound

end EthLib.Consensus
