module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationInflow
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Churn
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Transition.EpochRewards
public import EthLib.Consensus.Transition.SyncAggregate

/-!
# The reserves of the quorum of a fast-confirmation call

A call of the fast confirmation rule counts the stake of honest voters in its pulled-up head state.

A later state that counts the same voters can hold a different total and different balances.

The reserves use only the call's states to account for changes in the quorum.

The quorum reserve covers a later state on the call's own chain, from Altair.

The pin reserve also covers a counting state on another branch, from Electra to before Gloas.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- The effective balance of validators that join the active set at the next epoch. -/
def joiningStake (state : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range state.validators.data.size with
      isActiveAt state (getCurrentEpoch state) i = false ∧
        isActiveAt state (getCurrentEpoch state + 1) i = true,
    balanceAt state i

/-- The stake that the next epoch's core adds to the quorum total of a state, from PQ.

Both cores are read at the state: the epoch transition fixes each core two epochs ahead.

It is the next core's balance less the current core's balance, and `0` before PQ. -/
def coreJoining (state : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    let next := (getAttestingSet state pq (getCurrentEpoch state + 1)).toOption.bind fun set =>
      (getTotalBalance state set.core.data.toList).toOption
    (next.map (·.toNat)).getD 0 - ((getTotalCoreBalance state pq).toOption.map (·.toNat)).getD 0
  else 0

/-- Before PQ no core joins. -/
theorem coreJoining_of_lt_pq (early : fork < .pq) (state : BeaconState preset fork) :
    coreJoining state = 0 :=
  dite_eq_right (Nat.not_le_of_lt early)

/-- The factor by which the epoch transition can scale a validator's flag deltas, from PQ.

It is `max 1 ⌈C / K⌉` for a member of the previous orbit in the current or next core, else `1`. -/
def orbitScaleAt (state : BeaconState preset fork) (i : ℕ) : ℕ :=
  -- The transition scales the previous orbit's deltas by `C / K`, rounded down.
  --
  -- `C` is that orbit's candidate count and `K` its size.
  --
  -- The quorum reads only the cores of the state's epoch and the next, so only their members count.
  if pq : .pq ≤ fork then
    match getAttestingSet state pq (getPreviousEpoch state),
      getAttestingSet state pq (getCurrentEpoch state),
      getAttestingSet state pq (getCurrentEpoch state + 1) with
    | .ok previous, .ok current, .ok next =>
      if previous.orbit.data.contains (UInt64.ofNat i) &&
          (current.core.data.contains (UInt64.ofNat i) ||
            next.core.data.contains (UInt64.ofNat i)) then
        max 1 ((previous.orbitCandidateCount.toNat + previous.orbit.data.size - 1) /
          previous.orbit.data.size)
      else 1
    | _, _, _ => 1
  else 1

/-- Before PQ no flag delta is scaled. -/
theorem orbitScaleAt_of_lt_pq (early : fork < .pq) (state : BeaconState preset fork) (i : ℕ) :
    orbitScaleAt state i = 1 :=
  dite_eq_right (Nat.not_le_of_lt early)

/-- The factor by which a block can scale an attester's base reward in its proposer's reward.

From PQ it is the larger `max 1 ⌈C / K⌉` of the previous and current orbits that hold the attester.

It is `1` for every other validator and before PQ. -/
def attesterScaleAt (state : BeaconState preset fork) (i : ℕ) : ℕ :=
  -- A block in the state's epoch carries attestations whose target is that epoch or the previous.
  --
  -- The attester's base reward is scaled by `C / K` of the target epoch's orbit, rounded down.
  if pq : .pq ≤ fork then
    let factor (epoch : Epoch) : ℕ :=
      match getAttestingSet state pq epoch with
      | .ok set =>
        if set.orbit.data.contains (UInt64.ofNat i) then
          max 1 ((set.orbitCandidateCount.toNat + set.orbit.data.size - 1) / set.orbit.data.size)
        else 1
      | .error _ => 1
    max (factor (getPreviousEpoch state)) (factor (getCurrentEpoch state))
  else 1

/-- Before PQ no attester's base reward is scaled. -/
theorem attesterScaleAt_of_lt_pq (early : fork < .pq) (state : BeaconState preset fork) (i : ℕ) :
    attesterScaleAt state i = 1 :=
  dite_eq_right (Nat.not_le_of_lt early)

/-- The stake by which the quorum of a call can drift from its state to a later state of its chain.

It bounds the drift from Altair. -/
def quorumReserve (config : Config) (state ancestor : BeaconState preset fork) : ℕ :=
  -- From PQ the quorum total is the core's balance.
  --
  -- So the headroom reads the PQ cap, and the gain adds the stake that joins the core.
  --
  -- The orbit's scaled deltas scale its members' base rewards.
  --
  -- The state is the call's pulled-up head state.
  --
  -- The ancestor is the state of the call's target block.
  --
  -- Every term reads the state, except the queue of partial withdrawals, which the ancestor holds.
  --
  -- The total, the base and sync rewards, the churn and the finality delay come from their reads.
  let epoch := getCurrentEpoch state
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let slots := preset.SLOTS_PER_EPOCH.toNat
  let p := parameters preset fork
  let positions := Finset.range state.validators.data.size
  let validator (i : ℕ) := state.validators.data[i]?
  let effective (i : ℕ) := balanceAt state i
  let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
  let cap (i : ℕ) :=
    ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset fork v).toNat).getD 0
  -- Each fork's largest effective balance: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  let capMax := if .pectra ≤ fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    else preset.MAX_EFFECTIVE_BALANCE.toNat
  let current (i : ℕ) := isActiveAt state epoch i
  let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
  let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
  let recent (i : ℕ) := before i || current i
  let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
  let totalGwei := (getTotalActiveBalance state).toOption.getD 0
  let total := totalGwei.toNat
  -- The base reward reads the total that the epoch's rewards read: from PQ, all active stake.
  let baseTotal := (getBaseRewardTotal config state).toOption.getD 0
  let base (i : ℕ) := ((getBaseReward state baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat
  let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
  let den := max 1 (total / inc)
  -- The weights of the fork's flags: from PQ they sum to 56, not 54.
  let flagWeight := if .pq ≤ fork then
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
        (participationFlagWeight fork flag).toNat).sum
    else (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
  let seatReward := if .altair ≤ fork then ((syncParticipantReward state).toOption.getD 0).toNat
    else 0
  -- PQ has no sync committee, so no seats.
  let seats (i : ℕ) := if during : .altair ≤ fork ∧ fork < .pq then
      ((state.currentSyncCommittee during).value.pubkeys.toList.filter fun key =>
        (validator i).any (·.pubkey == key)).length
    else 0
  let sync (i : ℕ) := seats i * seatReward
  let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
  let score (i : ℕ) := if altair : .altair ≤ fork then
      (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
  let delay := ((getFinalityDelay state).toOption.getD 0).toNat
  let inactivity (i : ℕ) := if .altair ≤ fork then
      effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
        (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
    else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
      4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
    else 0
  -- The rewards and penalties of an epoch enter as upper bounds on those of its end.
  --
  -- From PQ a flag pays `b * w * P / (N * 64)`, with `N` the previous attesting set's balance.
  --
  -- That set holds every participant, so `P / N` is at most one.
  --
  -- The orbit's flag deltas are scaled, so its members' base rewards are too.
  let credit (i : ℕ) :=
    (if .altair ≤ fork then
       (if .pq ≤ fork then base i * orbitScaleAt state i * flagWeight / WEIGHT_DENOMINATOR.toNat
        else base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den))
     else 3 * (base i * max num den / den) + base i) + slots * sync i
  let penalty (i : ℕ) :=
    (if .altair ≤ fork then base i * orbitScaleAt state i else 3 * base i) + inactivity i +
      slots * sync i
  -- The proposer share of the sync rewards of a full epoch, paid per seat as in the sync step.
  let syncProposer := if .altair ≤ fork then
      slots * preset.SYNC_COMMITTEE_SIZE.toNat *
        ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
    else 0
  -- From PQ a proposer's reward reads each orbit attester's scaled base reward.
  let proposerCredit := (∑ i ∈ positions with recent i, base i * attesterScaleAt state i) +
    syncProposer
  let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
      v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
    p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let depositCredit := if electra : .pectra ≤ fork then
      (state.depositBalanceToConsume electra).toNat + depositChurn else 0
  let due := if electra : .pectra ≤ fork then
      (state.pendingConsolidations electra).data.toList.filter fun c =>
        ((validator c.sourceIndex.toNat).map fun v =>
          v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
    else []
  let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
  let proposers := if .altair ≤ fork then slots else 2 * slots
  let depositRecipients := if .pectra ≤ fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    else slots * preset.MAX_DEPOSITS.toNat
  let recipients := (if .pectra ≤ fork then depositRecipients else 0) + due.length + proposers
  let nP := state.slot.toNat - epoch.toNat * slots + 1
  let debited := ((if .shapella ≤ fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
    (if .pectra ≤ fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * nP
  let transfers := depositCredit + dueStake + proposerCredit + whistleblower
  let depositGain := if .pectra ≤ fork then 0 else depositRecipients * capMax
  let slashBack (i : ℕ) :=
    if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
  let syncP (i : ℕ) := nP * sync i
  let blockDeposits := if h : fork < .hegota then
      (if .pectra ≤ fork then 0
       else min (preset.MAX_DEPOSITS.toNat * nP) (state.eth1DepositIndex h).toNat)
    else 0
  let creditedP :=
    (if proposerCredit = 0 ∧ seatReward = 0 ∧ positions.filter (slashed ·) = ∅ then 0 else nP) +
      blockDeposits
  let creditMax := positions.sup fun i => if upcoming i then credit i else 0
  let joining := joiningStake state
  let crossing := ∑ i ∈ positions with upcoming i,
    if effective i < cap i then
      (let top := actual i + slashBack i + syncP i + credit i
       if effective i + preset.upwardBand < top then top - effective i else 0)
    else (if preset.upwardBand < credit i then credit i else 0)
  let headroom := ∑ i ∈ positions with upcoming i, (capMax - effective i)
  -- The gain counts validators that join the active set, and the band-crossing rises of the others.
  --
  -- From PQ it also counts the validators that join the core.
  let gain := joining + (coreJoining state + min headroom (crossing +
    (recipients + debited) * preset.upwardBand + debited * creditMax + transfers + depositGain))
  let partials (i : ℕ) := if electra : .pectra ≤ fork then
      (((ancestor.pendingPartialWithdrawals electra).data.toList.filter fun w =>
        w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
    else 0
  let fall (i : ℕ) :=
    let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
    if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
  let syncPMax := positions.sup fun i => if current i then syncP i else 0
  let whistleblowerP :=
    (∑ i ∈ positions with slashed i, effective i) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let maskBudget := if .pectra ≤ fork then
      min (proposerCredit + whistleblowerP)
        (preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (capMax - preset.MIN_ACTIVATION_BALANCE.toNat))
    else 0
  -- The loss counts each active validator's penalties and due partial withdrawals.
  --
  -- It rounds them to bands.
  let loss := (∑ i ∈ positions with current i, fall i) +
    creditedP * (inc + 2 * preset.downwardBand + syncPMax) + maskBudget
  -- The reserve is twice the gain of the total plus three times the loss of the voters' stake.
  2 * gain + 3 * loss

/-- A key's cap at a state, `0` past the registry. -/
def PinTerms.capAt (z : ForkedBeaconState preset) (i : ℕ) : ℕ :=
  ((z.state.validators.data[i]?).map fun v =>
    (withdrawalMaxEffectiveBalance preset z.fork v).toNat).getD 0

/-- The amounts of the queued partial withdrawals of a key that are due by a cutoff epoch. -/
def PinTerms.dueAmount (state : BeaconState preset fork) (electra : .pectra ≤ fork) (i : ℕ)
    (cutoff : ℕ) : ℕ :=
  (((state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
    w.validatorIndex.toNat = i ∧ w.withdrawableEpoch.toNat ≤ cutoff).map (·.amount.toNat)).sum

/-- The envelope of one sync seat's reward per slot, at three halves of a total.

The reward is the base rewards of a total, times the sync weight, per slot and per member.

The base rewards of a total are at most the base reward factor times its root plus 2. -/
def PinTerms.syncEnvelope (preset : Preset) (total : ℕ) : ℕ :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt (3 * total / 2) + 2) *
    SYNC_REWARD_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.SYNC_COMMITTEE_SIZE.toNat

/-- The pin's bound on another branch's total: three halves of the call's total. -/
def PinTerms.wide (state : BeaconState preset fork) : ℕ :=
  3 * ((getTotalActiveBalance state).toOption.getD 0).toNat / 2

/-- Whether a key of the call's state is unslashed and exits by the next epoch.

It must also not be withdrawable by the finalized epoch of the call's ancestor. -/
def PinTerms.exitedSlashable (anc pulled : BeaconState preset fork) (i : ℕ) : Bool :=
  decide ((pulled.validators.data[i]?.map (·.slashed)).getD false = false ∧
    ((pulled.validators.data[i]?).map fun v =>
      decide (v.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1)).getD false = true ∧
    ((pulled.validators.data[i]?).any fun v =>
      decide (anc.finalizedCheckpoint.epoch.toNat < v.withdrawableEpoch.toNat)) = true)

/-- The largest initial slashing penalty at a fork.

It is the largest effective balance of the fork over its slashing quotient. -/
def PinTerms.slashPenaltyAt (preset : Preset) (fork : Fork) : ℕ :=
  (if .pectra ≤ fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    else preset.MAX_EFFECTIVE_BALANCE.toNat) /
    (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat

/-- The increments of effective balance that one slashing can drop at a fork, at least one.

The penalty and the downward band of the rounding are rounded up to whole increments. -/
def PinTerms.slashUnitsAt (preset : Preset) (fork : Fork) : ℕ :=
  max 1 ((PinTerms.slashPenaltyAt preset fork + preset.downwardBand +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The charges in the pin reserve and the quantities used to compute them. -/
structure PinTerms (preset : Preset) where
  quorum : ℕ
  exiting : ℕ
  queues : ℕ
  queueDep : ℕ
  queueExit : ℕ
  exitingRise : ℕ
  exitingCredits : ℕ
  queueRise : ℕ
  reserveW : ℕ
  flagged : ℕ
  seatShortfall : ℕ
  consolidationsX : ℕ
  exitedR : ℕ
  depth : ℕ
  syncProposer : ℕ
  proposerCredit : ℕ
  exitingBands : ℕ
  pendingR : ℕ
  creditGain : ℕ
  creditLow : ℕ
  creditCap : ℕ
  creditUnits : ℕ
  syncLeak : ℕ
  unitGain : ℕ
  consolidationsXCount : ℕ
  exitBeforeFin : ℕ → Bool
  bF : ℕ → ℕ
  perIncrement : ℕ
  depthFin : ℕ
  scoreMaxFin : ℕ
  otherGain : ℕ
  flagRate : ℕ
  slashLeak : ℕ
  high : ℕ → ℕ
  capFor : ℕ → ℕ
  keptArm : ℕ → Bool
  gainHigh : Bool
  pendingRB : ℕ → Bool
  credits : ℕ
  branchR : ℕ
  late : ℕ
  syncSeats : ℕ
  rise : ℕ → ℕ
  fall : ℕ → ℕ
  positions : Finset ℕ
  current : ℕ → Bool
  joining : ℕ
  joinRise : ℕ
  exitingB : ℕ → Bool
  lateB : ℕ → Bool
  exitedRB : ℕ → Bool
  slashedR : ℕ
  slashedRB : ℕ → Bool
  slashPenalty : ℕ
  slashUnits : ℕ
  tight : Bool
  queueKeys : ℕ
  queueWindow : ℕ
  gainRateMax : ℕ
  exitFloor : ℕ
  lowKeys : ℕ
  lowB : ℕ → Bool
  lowEB : ℕ → ℕ
  newKeySeats : ℕ
  newKeySlack : ℕ
  newKeyFloor : ℕ
  leakAt : ℕ → ℕ → ℕ
  ebUp : ℕ → ℕ
  leak : ℕ → ℕ
  partialsDue : ℕ → ℕ
  base0 : ℕ → ℕ
  gainRate : ℕ → ℕ
  floorC : ℕ → ℕ
  drop : ℕ → ℕ
  withdrawnRB : ℕ → Bool
  depositRecipients : ℕ

/-- The pin reserve as the sum of its named terms, with their weights. -/
def PinTerms.total (t : PinTerms preset) : ℕ :=
  t.quorum + (3 * t.exiting + t.queues + t.credits + t.branchR + t.late +
    t.syncSeats + (∑ i ∈ t.positions with t.current i = true, t.rise i) + t.joinRise +
    3 * (∑ i ∈ t.positions with t.current i = true, t.fall i) +
    3 * t.exitingRise + t.exitingCredits + t.exitingBands + t.queueRise + t.reserveW + t.flagged +
    t.seatShortfall + (33 * t.consolidationsX + 9) / 10 + t.exitedR + t.pendingR + t.creditGain +
    t.creditUnits + t.syncLeak + 3 * t.unitGain * t.consolidationsXCount)

/-- The charges for changes to a call's quorum on either branch.

The inputs include the pulled-up head state and the state of its target block.

The target block's finalized state gives both branches a common starting point. -/
def pinTerms (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    PinTerms preset :=
  let epoch := getCurrentEpoch state
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let slots := preset.SLOTS_PER_EPOCH.toNat
  let p := parameters preset fork
  let positions := Finset.range state.validators.data.size
  let validator (i : ℕ) := state.validators.data[i]?
  let effective (i : ℕ) := balanceAt state i
  let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
  let current (i : ℕ) := isActiveAt state epoch i
  let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
  let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
  let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
  let cap (i : ℕ) := PinTerms.capAt ⟨fork, state⟩ i
  let capMax := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  let finalized := ancestor.finalizedCheckpoint.epoch.toNat
  let depth := epoch.toNat + 2 - finalized
  let tight := decide (depth ≤ 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
  let recentSlashing (i : ℕ) := (validator i).any fun v =>
    decide (finalized + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤ v.withdrawableEpoch.toNat)
  -- A key whose exit the call reads is active at the previous or the current epoch.
  --
  -- It is unslashed or recently slashed, and it exits by the next epoch.
  let exitingB (i : ℕ) := decide ((before i || current i) = true ∧
    (slashed i = false ∨ recentSlashing i = true) ∧
    ((validator i).map fun v => decide (v.exitEpoch.toNat ≤ epoch.toNat + 1)).getD false = true)
  -- Before Electra, a block deposit can top up an exiting key on another branch, up to its cap.
  --
  -- So each such key is charged at least its cap.
  let exiting := if .pectra ≤ fork then ∑ i ∈ positions with exitingB i = true, effective i
    else ∑ i ∈ positions with exitingB i = true, max (effective i) (cap i)
  let totalGwei := (getTotalActiveBalance state).toOption.getD 0
  let total := totalGwei.toNat
  -- The rates are read at a quarter of the call's total.
  --
  -- A counting state that keeps that much has a base reward per increment at most twice this one.
  --
  -- Below eighteen increments the rates are read at a fifth of an increment, below any total.
  let quarter := if 18 * inc ≤ total then totalGwei / 4
    else preset.EFFECTIVE_BALANCE_INCREMENT / 5
  let perIncrement := ((getBaseRewardPerIncrement preset quarter).toOption.getD 0).toNat
  -- The flag reward of an amount over one epoch, at the pin's rate, in whole increments.
  let gainOf (amount : ℕ) := amount / inc * perIncrement *
    (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat
  let depositChurn := config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
  -- The exit and consolidation churns are bounded at three halves of the call's total.
  --
  -- A counting state on another branch can spend churn at a total up to that much.
  --
  -- From Electra, before Gloas, the upper envelopes bound the exit and consolidation churn limits.
  --
  -- They round the stake-based churn before applying the minimum, not after.
  --
  -- `wide` is a natural-number bound on another branch's total, not a copy of a read.
  --
  -- It holds within the band of totals that the guard at the finalized state gives.
  --
  -- The pin derives that band from the guard, and does not assume it.
  let wide := PinTerms.wide state
  let round (amount : ℕ) := amount - amount % inc
  let depthFin := epoch.toNat + 2 - (getCurrentEpoch finalizedState).toNat
  -- Before Electra, the exit churn is a count of keys.
  --
  -- Each leaves with at most the pre-Electra maximum effective balance.
  --
  -- The count starts at the keys active or scheduled at the finalized block's state.
  --
  -- Each epoch up to two past the call's adds at most the churn of the count so far.
  let countBound := DirectSafety.Apriori.activeCountPath config
    (DirectSafety.activeCount finalizedState +
      DirectSafety.Apriori.scheduledActivationCount ⟨fork, finalizedState⟩) depthFin
  let exitChurn := if .glamsterdam ≤ fork then
      round (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat))
    else if .pectra ≤ fork then DirectSafety.Apriori.activationExitChurn preset config wide
    else max 1 (DirectSafety.cohortCap config countBound) * preset.MAX_EFFECTIVE_BALANCE.toNat
  -- Before Electra, there are no consolidations.
  let consolidationChurn := if .glamsterdam ≤ fork then
      round (wide / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)
    else if .pectra ≤ fork then DirectSafety.Apriori.consolidationChurn preset config wide
    else 0
  -- Another branch's consolidation carry was set from one epoch's churn, possibly before finality.
  --
  -- So it is charged at the larger of the finalized block's carry and the churn here.
  let consolidationCarry := max (if electra : .pectra ≤ fork then
      (finalizedState.consolidationBalanceToConsume electra).toNat else 0) consolidationChurn
  -- From Electra, the exit carry is charged at the larger of the cap and `depositChurn`.
  --
  -- Before Gloas, the carry is at most one epoch's exit churn, at most `depositChurn`.
  --
  -- Before Electra, there is no exit carry.
  let exitCarry := if .pectra ≤ fork then max capMax depositChurn else 0
  -- A deposit postponed at the head of the queue lets the deposits behind it spend the carry.
  --
  -- So the deposits applied from the finalized block's state are at most its carry and the churn.
  let depositCarry := if electra : .pectra ≤ fork then
      (finalizedState.depositBalanceToConsume electra).toNat else 0
  -- Before Electra, there is no deposit queue.
  --
  -- A block deposit credits its key at once, and at most `MAX_DEPOSITS` are in a block.
  --
  -- Its amount has no bound, but it raises an effective balance by at most the cap of every key.
  --
  -- So the deposits up to the epoch after the call's raise effective balances by at most this.
  let depositBudget := depthFin * slots * preset.MAX_DEPOSITS.toNat *
    preset.MAX_EFFECTIVE_BALANCE.toNat
  -- The deposits of the window that credit existing keys, before the new-key terms.
  --
  -- Before Electra, the budget holds every deposit, so the new-key terms are zero.
  let depositFlow := if .pectra ≤ fork then depositCarry + depthFin * depositChurn
    else depositBudget
  -- The deposits of the window charged at the cap, for the gains they can compound.
  --
  -- From Electra, those are the deposits to new keys; before, the whole budget.
  let depositCap := if .pectra ≤ fork then
      depthFin * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * capMax
    else depositBudget
  let newKeyUnits := if .pectra ≤ fork then
      depthFin * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * (capMax / inc)
    else 0
  let queueDep := if .pectra ≤ fork then 3 * (depthFin * depositChurn + depositCarry) else 0
  -- The exit and consolidation churn of the window, and the two carries.
  let queueWindow := depth * (exitChurn + consolidationChurn) + exitCarry + consolidationCarry
  let queueExit := if tight then 0 else 3 * queueWindow
  let queues := queueDep + queueExit
  -- A sync seat's reward is bounded by its envelope at three halves of the call's total.
  --
  -- The integer reward is not monotone in the total, and the envelope is.
  --
  -- `div_mul_div_sqrt_le` bounds the reward of any total up to that much by it.
  let syncEnvelope := PinTerms.syncEnvelope preset total
  -- The inactivity score is read at the finalized block's state, with depth from its epoch.
  --
  -- That state lies on every branch, and a score rises by at most the bias per epoch on any.
  --
  -- So this bounds the score of a counting state, whose score can rise while the call's falls.
  let scoreFin (i : ℕ) := if altair : .altair ≤ fork then
      (((finalizedState.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
  -- Sync-seat penalties are charged in aggregate, by the sync-seat terms, not per key.
  let leakAt (eb : ℕ) (i : ℕ) := 2 * (eb / inc * perIncrement) +
    eb * (scoreFin i + depthFin * config.INACTIVITY_SCORE_BIAS.toNat) /
      (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
  -- The largest inactivity score at the finalized block's state.
  let scoreMaxFin := if altair : .altair ≤ fork then
      ((finalizedState.inactivityScores altair).data.toList.map (·.toNat)).foldl max 0 else 0
  -- The inactivity leak of an amount at that score, after the depth from the finalized state.
  let leakMax (amount : ℕ) :=
    amount * (scoreMaxFin + depthFin * config.INACTIVITY_SCORE_BIAS.toNat) /
      (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
  -- A key's effective balance before its sync debits on this branch can sit above `ebUp`.
  --
  -- `ebUp` reads its balance after them.
  --
  -- Its inactivity and flag penalties then run at the raised balance, which `rise` does not read.
  --
  -- The seats of the window debit at most `syncDebitMax` in all, so this charges the extra leak.
  let syncDebitMax := depthFin * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope
  let syncLeak := 3 * depthFin * (2 * perIncrement * (2 * syncDebitMax / (inc - 1) + 1) +
    leakMax (2 * syncDebitMax) + 1)
  let partialsR (i : ℕ) := if electra : .pectra ≤ fork then
      PinTerms.dueAmount state electra i (epoch.toNat + 1) else 0
  let partialsX (i : ℕ) := if electra : .pectra ≤ fork then
      PinTerms.dueAmount finalizedState electra i (epoch.toNat + 1) else 0
  -- The rates are read at a computed envelope of the key's effective balance on any branch.
  --
  -- That is at least its effective balance here and at the finalized block's state.
  --
  -- A key can rise by its leak at the cap and its partials, then by a band, up to its cap.
  --
  -- The leak counts from the finalized block's state: both branches keep an update made since.
  let finEB (i : ℕ) := balanceAt finalizedState i
  let ebUp (i : ℕ) :=
    let top := actual i + depthFin * leakAt (cap i) i + (partialsX i - partialsR i) +
      preset.downwardBand + inc - 1
    max (max (effective i) (finEB i)) (min (cap i) (top - top % inc))
  let leak (i : ℕ) := leakAt (ebUp i) i
  -- The flag reward of one increment over one epoch, at the pin's rate.
  let flagRate := perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum /
    WEIGHT_DENOMINATOR.toNat
  let gainRate (i : ℕ) := gainOf (ebUp i)
  -- Exit churn starts at the request epoch plus one plus the seed lookahead.
  --
  -- A partial becomes due no earlier than that epoch plus the minimum withdrawability delay.
  --
  -- Using only that delay is conservative by five epochs on mainnet.
  --
  -- Within this shorter window, every partial that falls due was already queued at the start.
  let partialDelay := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  let partialsDue (i : ℕ) := max (partialsX i) (partialsR i)
  -- Outside that window, the queue reads alone do not cover partials requested on another branch.
  --
  -- The reserve falls back to charging the key's full effective balance at the call.
  --
  -- The floor reads the finalized block's balance.
  --
  -- The call reads no state between the finalized block and the split.
  --
  -- Both branches can share a dip there that this branch's later credits would hide.
  let actualFin (i : ℕ) := ((finalizedState.balances.data[i]?).map (·.toNat)).getD 0
  -- A key whose exit was set by the finalized block's state can be swept here and slashed there.
  --
  -- There it keeps at least its finalized effective balance or its rounded finalized balance.
  let exitBeforeFin (i : ℕ) := (validator i).any fun v =>
    decide (v.exitEpoch.toNat ≤ (getCurrentEpoch finalizedState).toNat)
  let bF (i : ℕ) := if exitBeforeFin i then max (finEB i) (actualFin i - actualFin i % inc) else 0
  -- The floor starts at the finalized block's balance, at most the key's cap there.
  let capFin (i : ℕ) := PinTerms.capAt ⟨fork, finalizedState⟩ i
  let base0 (i : ℕ) := min (actualFin i) (capFin i)
  -- The first pass after the finalized block's state charges its stored effective balance.
  --
  -- That can exceed the state's balance, and later debits are charged against the floor's start.
  let carry (i : ℕ) := leakAt (finEB i - actualFin i + inc) i + 1
  let floorC (i : ℕ) :=
    -- The leak is read at the floor's start plus the band and one increment.
    --
    -- Each epoch also loses at most one unit to the rounding of the rates.
    let low := base0 i - (carry i +
      depthFin * (leakAt (base0 i + preset.downwardBand + inc) i + gainRate i + 1) +
      partialsDue i)
    -- On another branch the key can keep an effective balance that this branch's update raised.
    --
    -- Away from the downward band of its start, it keeps its finalized effective balance.
    --
    -- Near that band, it keeps at least its rounded balance.
    if max (finEB i) (base0 i) ≤ low + preset.downwardBand then finEB i
      else min (finEB i) (low - low % inc)
  let fall (i : ℕ) := if depthFin ≤ partialDelay then effective i - floorC i else effective i
  -- Gains compound across the window, so the rise reads the gain at eleven tenths, rounded up.
  --
  -- Three more units per epoch pay the floors of the rates.
  --
  -- At eleven tenths they still cover the two floor units of every epoch.
  let gainScaled (i : ℕ) := (11 * gainRate i + 9) / 10 + 3
  -- A key's rate is low when its gain from the finalized block's state stays below an increment.
  --
  -- Eleven times its gain plus one over the depth must also stay within its bound.
  let lowRate (i : ℕ) : Bool :=
    decide (depthFin * gainScaled i < inc) && decide (11 * depth * (gainRate i + 1) ≤ ebUp i)
  let capFor (i : ℕ) :=
    if lowRate i then cap i else capMax
  -- The kept branch includes equality at the gain bound and uses the shorter partial window.
  --
  -- Its rise is then its rounded balance; otherwise it is its whole headroom.
  let keptArm (i : ℕ) : Bool :=
    decide (depthFin ≤ partialDelay) && decide (11 * depth * (gainRate i + 1) ≤ ebUp i)
  -- The top of a key before the downward band.
  --
  -- It is its balance, the window's gain and leak, and its net partials.
  let high (i : ℕ) := actual i + depthFin * (gainScaled i + leak i) + (partialsX i - partialsR i)
  -- The rise bounds the balance from the finalized block's state on, as `ebUp` does.
  let rise (i : ℕ) :=
    -- Outside the shorter partial window or above the gain bound, charge the full headroom.
    if keptArm i then
      -- On another branch the key can keep an effective balance that this branch's update lowered.
      --
      -- It is at most the balance at that update plus the downward band, rounded down.
      --
      -- It is also its effective balance at the finalized block's state or a rounded balance since.
      let kept := high i + preset.downwardBand
      min (capFor i) (min (kept - kept % inc) (max (finEB i) (high i - high i % inc))) -
        effective i
    else capFor i - effective i
  let period := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat
  let due := if electra : .pectra ≤ fork then
      (state.pendingConsolidations electra).data.toList.filter fun c =>
        ((validator c.sourceIndex.toNat).map fun v =>
          v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
    else []
  -- The keys that deposits can credit in one epoch.
  --
  -- Before Electra, those are the recipients of the epoch's block deposits.
  let depositRecipients := if .pectra ≤ fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    else slots * preset.MAX_DEPOSITS.toNat
  let creditedKeys := depth * slots + (depth / period + 2) * preset.SYNC_COMMITTEE_SIZE.toNat +
    depth * depositRecipients + due.length
  -- A due consolidation can be applied on one branch and not the other.
  --
  -- Its source can be slashed on one branch only, which drops it there.
  --
  -- Within `partialDelay` of the finalized block's state, the window applies only queued entries.
  --
  -- Each is in that state's queue, with an unslashed source withdrawable by the next epoch.
  --
  -- Each moves at most the source's effective balance, which stays within its cap there.
  --
  -- An exited key cannot switch to compounding.
  --
  -- Deeper, the charge is moot: `fall` charges every key's whole effective balance at this depth.
  let consolidationSourcesX (electra : .pectra ≤ fork) :=
    ((finalizedState.pendingConsolidations electra).data.toList.filterMap fun c =>
      finalizedState.validators.data[c.sourceIndex.toNat]?).filter fun v =>
        !v.slashed && decide (v.withdrawableEpoch.toNat ≤ epoch.toNat + 1)
  let consolidationsX := if depthFin ≤ partialDelay then
      (if electra : .pectra ≤ fork then
        ((consolidationSourcesX electra).map fun v =>
          (withdrawalMaxEffectiveBalance preset fork v).toNat).sum
      else 0)
    else 0
  -- Each entry of `consolidationsX` can raise its target by one more increment.
  --
  -- That increment earns `unitGain`, three times.
  let consolidationsXCount := if depthFin ≤ partialDelay then
      (if electra : .pectra ≤ fork then (consolidationSourcesX electra).length else 0)
    else 0
  -- Each sync seat of the window debits at most its envelope on each branch.
  --
  -- A key whose sync debits can lower its effective balance has debits of at least an increment.
  --
  -- So there are at most the total seat debits over `inc - 1` such keys.
  let seatExcess := 2 * (depthFin * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope) /
    (inc - 1)
  -- The window's proposer rewards are read at every key that can attest in it.
  --
  -- Such a key exits no earlier than the finalized epoch.
  --
  -- It can activate on the other branch while it is still pending here.
  --
  -- Its effective balance on either branch is at most its effective balance here plus its rise.
  let proposerBase := ∑ i ∈ positions with (validator i).any (fun v =>
      decide (finalized ≤ v.exitEpoch.toNat)),
    max (effective i + rise i) (bF i) / inc * perIncrement
  -- Each key the call's branch credits or debits can move by a rounding step and a band.
  --
  -- The keys are the window's proposers and deposit recipients.
  --
  -- They also hold the sync seats of each period from the finalized block's epoch to the next one.
  --
  -- Each period crossing adds one more set of seats.
  let roundedKeys := depth * slots + depth * depositRecipients +
    preset.SYNC_COMMITTEE_SIZE.toNat *
      (((epoch.toNat + 1) / period - (getCurrentEpoch finalizedState).toNat / period + 1) +
        depth / period)
  -- The other branch's credits can raise its attesters' effective balances above that read.
  --
  -- Each increment they add is counted, with one rounding step per credited key or seat key.
  --
  -- Each deposit the window can apply to a new key counts at the largest effective balance.
  --
  -- A key this branch debits keeps one more rounding step, and the leak its sync debits induce.
  let attesterExcess := (depositFlow + consolidationsX +
      depth * proposerBase + depth * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope) /
        inc +
    creditedKeys + seatExcess + newKeyUnits + roundedKeys + syncLeak / inc
  -- This follows `syncProposerReward` on natural numbers, at the envelope.
  --
  -- It is a bound on the reward, not a read.
  let syncProposer := slots * preset.SYNC_COMMITTEE_SIZE.toNat *
    (syncEnvelope * PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat))
  let proposerCredit := proposerBase + attesterExcess * perIncrement + syncProposer
  -- The slashable keys of the window that the quorum reserve's whistleblower term leaves out.
  --
  -- Those are keys active from the next epoch, or withdrawable after the finalized epoch.
  --
  -- With that term, the allowance covers one slashing credit of each key, and the rises.
  let whistleblowerExtra := ((∑ i ∈ positions with (validator i).any (fun v =>
      v.activationEpoch.toNat = epoch.toNat + 1 ||
        (decide (finalized < v.withdrawableEpoch.toNat) &&
          decide (v.withdrawableEpoch.toNat ≤ epoch.toNat))), max (effective i) (bF i)) +
      ∑ i ∈ positions with current i = true, rise i) /
    p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  -- Slashings on the call's branch after the finalized epoch, which the other branch can lack.
  --
  -- A slashing sets the withdrawable epoch at least `EPOCHS_PER_SLASHINGS_VECTOR` later.
  --
  -- Its effective balance can exceed what it is here by its rise, or by sync debits it had here.
  --
  -- It can also be its balance at the finalized state, after in-epoch debits before that state.
  let whistleblowerR := ((∑ i ∈ positions with slashed i = true ∧ recentSlashing i = true,
      max (effective i + rise i) (finEB i)) + seatExcess * inc) /
    p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let slashedRB (i : ℕ) := decide (slashed i = true ∧ recentSlashing i = true)
  -- A slashing on this branch can drop a key's effective balance by `slashUnits` increments.
  --
  -- Each such key counts once for each of those increments.
  let slashUnits := PinTerms.slashUnitsAt preset fork
  let slashedR := slashUnits * (positions.filter fun i => slashedRB i = true).card
  -- The largest gain rate of one key, its gain rate at the largest effective balance.
  let gainRateMax := gainOf capMax
  -- A late key is charged three times its effective balance here, and its rise once.
  --
  -- A key active by the finalized state can have a larger balance there, and its reward is charged.
  let lateB (i : ℕ) := (validator i).any (fun v =>
    decide (v.activationEligibilityEpoch.toNat ≤ epoch.toNat) &&
      decide (finalized + preset.MAX_SEED_LOOKAHEAD.toNat < v.activationEpoch.toNat))
  -- A key's finalized effective balance above its effective balance and rise here.
  --
  -- It is charged as a whistleblower reward rounded up, and it weighs three.
  let finExcess (i : ℕ) := 3 * ((finEB i - effective i - rise i +
    (p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1)) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
  let late := if tight then 0 else
    ∑ i ∈ positions with lateB i = true,
      (3 * effective i + rise i + finExcess i)
  -- Every seat of every sync committee in the window counts, at the seat's envelope.
  --
  -- The window can include the call's previous period, which its state does not store.
  --
  -- Both branches can credit and debit those seats after the split, so they count twice there.
  --
  -- From the finalized block's state to the split the seats are shared, and they count once more.
  let syncSeats := 3 * ((depth + depthFin) * slots * preset.SYNC_COMMITTEE_SIZE.toNat *
    syncEnvelope)
  -- The credits are scaled by eleven tenths, rounded up, for the gains they compound.
  --
  -- The band of each credited key is not scaled.
  let credits :=
    (11 * (depth * proposerCredit + depositFlow + whistleblowerExtra) + 9) / 10 +
      creditedKeys * preset.upwardBand
  -- Each increment that a slashing on this branch drops is charged here.
  --
  -- Its leak over the window is then read at the dropped balance, so the drop's leak is charged.
  let slashCharge := inc + depthFin * (2 * (2 * perIncrement) + leakMax (2 * inc) + 1)
  -- A credit can raise a key's effective balance by one more increment than its amount rounds to.
  --
  -- That increment earns the flag rewards over the depth, plus two units per epoch for the floors.
  --
  -- Each credited key pays it once, and a key pays two more if the call reads its exit.
  let unitGain := depth * (flagRate + 2)
  -- Each increment that a slashing here drops can stay on the other branch and earn `unitGain`.
  --
  -- The rounding is weighted 3 exactly once, by the `3 *` of this branch term.
  let branchR := 3 * (whistleblowerR + slashCharge * slashedR + unitGain * slashedR +
    depth * proposerCredit + (inc + preset.downwardBand - 1) * roundedKeys)
  -- A key previous-epoch-only in a counting state weighs three times there, at its balance there.
  --
  -- `exiting` reads it here, so its rise since the split also weighs three times.
  --
  -- That rise is its gains, the call's branch's penalties and the other branch's credits.
  --
  -- A credit raises an effective balance by at most itself plus the upward band.
  let exitingRise := ∑ i ∈ positions with exitingB i = true, rise i
  -- An exiting key can still be credited as a proposer.
  --
  -- `credits` charges those credits once at eleven tenths and their bands once.
  --
  -- These charge them twice more, also at eleven tenths, rounded up; `exitingBands` has the bands.
  --
  -- A due consolidation's credit is charged by `consolidationsX`, to every target.
  let exitingCredits := (22 * (depth * proposerCredit) + 9) / 10
  -- A lower bound on a key's effective balance on another branch, up to the counting state.
  --
  -- It starts at the finalized block's state, which lies on every branch, and at most this one's.
  --
  -- The start is also at most the finalized block's balance.
  --
  -- The carry, the leak over the depth, partials, the band and one increment of rounding are drops.
  --
  -- A partial in that state's own epoch can be paid before it, but leaves the activation balance.
  let drop (i : ℕ) := carry i + depthFin * (leakAt (base0 i + inc) i + 1) +
    preset.downwardBand + inc
  let lowEB (i : ℕ) := min (min (min (effective i) (finEB i)) (actualFin i) - partialsDue i)
    preset.MIN_ACTIVATION_BALANCE.toNat - drop i
  -- A key can exit on the other branch with an effective balance below the ejection balance.
  --
  -- Such a key uses little churn, so each one whose `lowEB` falls below `newKeyFloor` is counted.
  --
  -- `lowEB` leaves out sync-seat debits.
  --
  -- A key at or above `newKeyFloor` falls below the bound only with sync debits over `newKeySlack`.
  --
  -- `newKeySeats` counts those keys by the same Markov step as new keys.
  --
  -- Every key not yet withdrawable after the finalized epoch counts.
  --
  -- Its exit here is not its exit there.
  --
  -- A key not active by this epoch here, or created on the other branch, activates there late.
  --
  -- It activates only with at least the activation balance, which it keeps until then.
  --
  -- The pin's drift bound proves that it keeps at least `newKeyFloor` from its activation.
  --
  -- That floor is less its own sync-seat debits and pending partial payments.
  let newKeyFloor := 2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
    preset.MAX_EFFECTIVE_BALANCE.toNat / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat -
      preset.downwardBand - inc
  -- An exit outside these counts consumes at least `exitFloor` of churn.
  --
  -- It is the ejection balance less an increment, kept positive and at most `newKeyFloor`.
  let exitFloor := max 1 (min (config.EJECTION_BALANCE.toNat - inc) newKeyFloor)
  let newKeySlack := newKeyFloor - exitFloor
  let lowB (i : ℕ) := decide ((validator i).any (fun v =>
    decide (finalized < v.withdrawableEpoch.toNat) &&
      decide (v.activationEpoch.toNat ≤ epoch.toNat)) ∧ lowEB i < newKeyFloor)
  let lowKeys := (positions.filter fun i => lowB i = true).card
  -- Outside the tight window, keys can start to exit on the other branch.
  --
  -- The queues admit at most this many keys at `exitFloor` each.
  --
  -- The `+ 2` counts one key at each end of the window that the churn covers only in part.
  --
  -- `lowKeys` adds every key whose `lowEB` is below `newKeyFloor`.
  --
  -- A key not active by this epoch here, or created there, keeps `newKeyFloor` from its activation.
  --
  -- That floor is less its own sync-seat debits and pending partial payments in the window.
  --
  -- One whose effective balance ends below `exitFloor` has those debits above `newKeySlack`.
  --
  -- So has an existing key whose `lowEB` is at least `newKeyFloor`.
  --
  -- The seats of the window debit at most `depthFin·slots·SIZE·syncEnvelope` in all.
  --
  -- So `newKeySeats` counts the keys that sync debits can bring below.
  --
  -- Within `partialDelay`, a key not active by this epoch is paid no pending partial in the window.
  --
  -- Deeper, the count is moot: `fall` charges every key's whole effective balance at this depth.
  --
  -- After an exit starts, the key's proposer and due-consolidation credits are in `exitingCredits`.
  --
  -- Its whistleblower credits are in `reserveW`, `flagged` and the drift's slashed keys.
  let newKeySeats := depthFin * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope /
    max 1 newKeySlack
  -- A carry is a balance that can let several keys exit, so it counts by `exitFloor` too.
  let queueKeys := queueWindow / exitFloor + 2 + lowKeys + newKeySeats
  -- An exiting key weighs three times, so each credited one needs two more upward bands.
  --
  -- Those are the keys whose exit the call reads and those the queues let exit there.
  let exitingCount := (positions.filter fun i => exitingB i = true).card
  let exitingBands := 2 * (exitingCount + queueKeys) * preset.upwardBand
  let queueRise := if tight then 0 else
    3 * queueKeys * (preset.upwardBand + depth * gainRateMax)
  -- A key slashed on another branch credits its whistleblower, the block's proposer.
  --
  -- A key still active there can offset three times the reward with its own counted stake.
  --
  -- A key that has exited there by then has no such balance in the count, so it is charged here.
  --
  -- Those are the keys whose exit the call reads.
  --
  -- Outside the tight window, they include the keys that the queues let exit on the other branch.
  --
  -- A key's balance at the finalized state can exceed its balance and rise here.
  --
  -- Its debits between the start of that epoch and the finalized state are in neither.
  --
  -- Before Electra, a block deposit can top up such a key on another branch, up to its cap.
  let exitedSlashable := ∑ i ∈ positions with PinTerms.exitedSlashable ancestor state i = true,
    if .pectra ≤ fork then max (effective i + rise i) (max (bF i) (finEB i))
    else max (max (effective i + rise i) (max (bF i) (finEB i))) (cap i)
  let reserveW := 3 * (exitedSlashable + (if tight then 0 else
      queueWindow + queueKeys * (preset.upwardBand + depth * gainRateMax))) /
    p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  -- Test whether the balance floor after the slashing penalty can cover the reward in the count.
  --
  -- Charge three times the reward if the floor is too low, and account for seat debits separately.
  let slashable (i : ℕ) := slashed i = false ∧ (validator i).any (fun v =>
    decide (v.activationEpoch.toNat ≤ epoch.toNat + 1) &&
      decide (finalized < v.withdrawableEpoch.toNat))
  -- The reward is read at `ebUp`.
  --
  -- The slashing's loss is read at the finalized balance plus an increment, if that is larger.
  let flagged := ∑ i ∈ positions with slashable i ∧
      2 * (lowEB i - max (ebUp i) (max (finEB i) (base0 i) + inc) /
        p.MIN_SLASHING_PENALTY_QUOTIENT.toNat) <
        3 * (ebUp i / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat),
    3 * (ebUp i / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
  -- No key's sync-seat debits are bounded from what the call reads, so they are charged together.
  --
  -- Twice the debits of every seat in the window covers what they take from the test.
  let seatShortfall := 2 * (depth * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope)
  -- A key can start an exit on this branch after the split and not on the other.
  --
  -- With an exit epoch before this one it is inactive here, but active in the other quorum.
  --
  -- Its exit was set here after the split, at the finalized epoch.
  --
  -- So it lands at the earliest `MAX_SEED_LOOKAHEAD + 1` epochs later; the tight window has none.
  --
  -- Its effective balance there is at most its effective balance here and its rise.
  let exitedRB (i : ℕ) := (validator i).any (fun v =>
    decide (finalized + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat) &&
      decide (v.exitEpoch.toNat + 1 ≤ epoch.toNat))
  let exitedR := ∑ i ∈ positions with exitedRB i = true, (effective i + rise i)
  -- A credit on the other branch alone compounds its gains over the rest of the window.
  --
  -- While eleven gains over the depth stay below the cap, `credits`' eleven tenths pay a new key's.
  --
  -- A consolidation credit's gains are charged at weight three, for every target.
  --
  -- Every key's whistleblower and sync credits on the other branch are charged their gains too.
  --
  -- They are read at every key slashable there, its credits, and the seats.
  --
  -- A key's whistleblower base is the larger of its envelope and its effective balance plus rise.
  --
  -- A slashing here adds its increments to the envelope.
  --
  -- So the base counts once more for each of them.
  --
  -- Its credits count at eleven tenths, with one increment for each credited key.
  --
  -- Its seat debits from the finalized block's state count as a second seat term.
  --
  -- A key whose own gain stays low compounds past that bound too, so its gains count in both.
  --
  -- One floor of all a key's flows bounds its gains, and each split by kind costs an increment's.
  --
  -- Past that bound, each deposit the window can apply to a new key is also charged up to the cap.
  let consolidationGain := gainOf consolidationsX
  -- A key whose only flows are seat debits pays a unit too.
  --
  -- Its seats are those of the call's branch beyond the two shared at the split.
  --
  -- They are also those of the shared segment.
  let seatUnits := (depth / period + (depthFin / period + 2)) * preset.SYNC_COMMITTEE_SIZE.toNat
  let creditUnits := (creditedKeys + seatUnits + 2 * (exitingCount + queueKeys)) * unitGain
  -- The leak of one increment over the window, at the largest score of the finalized state.
  let slashLeak := depthFin * (2 * perIncrement + leakMax inc + 1)
  let otherCredits := 3 * ((slashUnits + 1) * ((∑ i ∈ positions,
          max (max (ebUp i) (effective i + rise i)) (bF i)) +
        (11 * (depositCap +
          consolidationsX + depth * proposerCredit +
          -- The proposer share of the shared segment's seat rewards.
          --
          -- Those are the rewards of keys that exited before the finalized state.
          depthFin * syncProposer +
          -- C's seat rewards.
          depth * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope +
          -- The shared segment's and R's seat debits.
          depthFin * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope) + 9) / 10 +
        creditedKeys * inc +
        -- The bands of the keys that hold a seat on the shared segment or on R's run.
        (depthFin / period + 2) * preset.SYNC_COMMITTEE_SIZE.toNat *
          (inc + preset.downwardBand) +
        -- The units of the keys whose only flows are seat debits, and the leak that those induce.
        creditUnits + syncLeak +
        -- The units and the leak of the keys that only a consolidation or a slashing on R moves.
        unitGain * (consolidationsXCount + 2 * slashedR) + slashedR * slashLeak) /
          -- The credits include the keys' own whistleblower credits, so two quotient steps go.
          (p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 2) +
      -- C's seat flows, and R's and the shared segment's seat debits.
      (depth + depthFin) * slots * preset.SYNC_COMMITTEE_SIZE.toNat * syncEnvelope +
        depth * syncProposer)
  let otherGain := gainOf otherCredits
  let creditLow :=
    (33 * depth * consolidationGain + 11 * depth * otherGain +
      30 * depth * (flagRate + 1) + 9) / 10
  let lowRate := 11 * depth * (gainRateMax + 1) ≤ capMax
  let creditCap := if lowRate then 0
    else depositCap
  let creditGain := creditLow + creditCap
  -- A key here that is not yet eligible can be topped up on the other branch alone.
  --
  -- It can then become eligible there and activate deep in the window, while inactive here.
  --
  -- Its effective balance here and its rise are charged once; the top-up is the other branch's.
  --
  -- A key active by the finalized state can have a larger balance there, and its reward is charged.
  let pendingRB (i : ℕ) := (validator i).any (fun v =>
    decide (epoch.toNat < v.activationEligibilityEpoch.toNat) &&
      v.activationEpoch == FAR_FUTURE_EPOCH)
  let pendingR := if tight then 0 else
    ∑ i ∈ positions with pendingRB i = true,
      (effective i + rise i + finExcess i)
  -- A key that joins at the next epoch here can activate earlier on another branch.
  --
  -- There it gains across its band, so its rise is charged once.
  let joinRise := ∑ i ∈ positions with current i = false ∧ upcoming i = true, rise i
  { quorum := quorumReserve config state ancestor, exiting, queues, queueDep, queueExit, credits,
    branchR, late, syncSeats, rise, fall, positions, current, exitingRise, exitingCredits,
    queueRise, reserveW, flagged, seatShortfall, consolidationsX, exitedR, depth, syncProposer,
    proposerCredit, exitingBands, pendingR, creditGain, creditUnits, syncLeak, unitGain,
    consolidationsXCount, exitBeforeFin, bF, perIncrement, depthFin, scoreMaxFin,
    otherGain, flagRate, slashLeak, high, capFor, keptArm, creditLow, creditCap,
    gainHigh := !decide lowRate, pendingRB,
    joining := joiningStake state,
    joinRise,
    exitingB, lateB, exitedRB, slashedR, slashedRB,
    slashPenalty := PinTerms.slashPenaltyAt preset fork, slashUnits,
    withdrawnRB := fun i => (validator i).any fun v =>
      decide (v.withdrawableEpoch.toNat ≤ epoch.toNat + 1),
    tight, queueKeys, queueWindow, gainRateMax, exitFloor, lowKeys, lowB,
    lowEB, newKeySeats, newKeySlack, newKeyFloor, leakAt, ebUp, leak, partialsDue, base0, gainRate,
    floorC, drop, depositRecipients }

/-! ## The core term of the pin reserve, from PQ

From PQ only the core votes, and each branch rewrites the core at every epoch boundary.

The core term charges what the two branches' core updates can move.

It reads the call's pulled-up head state and the state of its target's finalized checkpoint.
-/

/-- The core of an epoch that a state holds, as a set.

It is empty when the state does not hold the epoch's attesting set. -/
def coreSetAt (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch) :
    Finset ValidatorIndex :=
  match getAttestingSet state pq epoch with
  | .ok set => set.core.data.toList.toFinset
  | .error _ => ∅

/-- The depth of a pin: the call's epoch plus two, less the epoch of the finalized state.

It is the depth that `pinTerms` reads as `depthFin`. -/
def pinDepth (state finalizedState : BeaconState preset fork) : ℕ :=
  (getCurrentEpoch state).toNat + 2 - (getCurrentEpoch finalizedState).toNat

/-- The largest PQ total: `CORE_SIZE + ORBIT_SIZE` members at `MAX_EFFECTIVE_BALANCE_ELECTRA`.

As `get_total_active_balance` does, it reads at least one increment. -/
def pinCoreTotal (config : Config) (preset : Preset) : Gwei :=
  UInt64.ofNat (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat))

/-- The largest core entry churn of one PQ epoch, at the largest PQ total.

From pq-orbit 5f07d0fe8 PQ `get_core_entry_churn_limit` is the exit churn of the total.

This bound does not round to an increment, so it is at least that churn, not always equal.

It is the formula of `coreEntryChurnCap`. -/
def pinCoreChurn (config : Config) (preset : Preset) : ℕ :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) /
      config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)

/-- What the exit and consolidation queues can land in `epochs` epochs at the largest PQ total.

Each epoch adds the exit churn and the consolidation churn of that total.

Two PQ caps cover the exit and the consolidation that overshoot their churn.

It is the formula of `exitReserveBoundWithin` at the PQ cap. -/
def pinExitEnvelope (config : Config) (preset : Preset) (epochs : ℕ) : ℕ :=
  epochs * ((roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (pinCoreTotal config preset / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat +
    (roundToIncrement preset
      (pinCoreTotal config preset / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat) +
  2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- Whether a validator of the call's state exits in the pin's window.

The window runs from after the finalized state's epoch to the epoch after the call's.

A core member that leaves the core of a later epoch unslashed has its exit in this window. -/
def pinCohortMember (state finalizedState : BeaconState preset fork) (i : ℕ) : Bool :=
  (state.validators.data[i]?).any fun v =>
    decide ((getCurrentEpoch finalizedState).toNat < v.exitEpoch.toNat) &&
      decide (v.exitEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1)

/-- The near-exit cohort charge: the caps of the validators that exit in the pin's window.

It is a read of the call's state, with no bound on the number of members. -/
def pinCohort (state finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range state.validators.data.size with pinCohortMember state finalizedState i,
    PinTerms.capAt ⟨fork, state⟩ i

/-- The factor by which the epoch transition can scale a validator's flag deltas, for the pin.

From PQ it is `max 1 ⌈C / K⌉` for every member of the previous orbit, else `1`.

Unlike `orbitScaleAt`, it does not ask for membership of the state's cores.

A pin branch can admit a previous-orbit member to a core that the state does not hold yet. -/
def pinOrbitScaleAt (state : BeaconState preset fork) (i : ℕ) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet state pq (getPreviousEpoch state) with
    | .ok previous =>
      if previous.orbit.data.contains (UInt64.ofNat i) then
        max 1 ((previous.orbitCandidateCount.toNat + previous.orbit.data.size - 1) /
          previous.orbit.data.size)
      else 1
    | .error _ => 1
  else 1

/-- Whether a validator of a state is active at some epoch from the state's on, up to `windowEnd`.

An activation in the pin's window is assigned `1 + MAX_SEED_LOOKAHEAD` epochs ahead.

So the state already holds the activation epoch (`computeActivationExitEpoch`).

A key active now that exits at the next epoch still rises at this end, from deposits. -/
def pinUpcomingAt (state : BeaconState preset fork) (windowEnd : Epoch) (i : ℕ) : Bool :=
  -- Active in the state's own epoch, within the window.
  (decide (getCurrentEpoch state ≤ windowEnd) && isActiveAt state (getCurrentEpoch state) i) ||
  -- Its active epochs `[activation, exit)` meet `[current + 1, windowEnd]`.
  (state.validators.data[i]?).any fun v =>
    decide (getCurrentEpoch state + 1 ≤ windowEnd) && decide (v.activationEpoch ≤ windowEnd) &&
      decide (getCurrentEpoch state + 1 < v.exitEpoch) && decide (v.activationEpoch < v.exitEpoch)

/-- The credit of one validator in a reserve's epoch, at given orbit factors.

From PQ a flag pays `b * w * P / (N * 64)`, with `N` the previous attesting set's balance.

That set holds every participant, so `P / N` is at most one. -/
def reserveCredit (config : Config) (state : BeaconState preset fork) (scale : ℕ → ℕ)
    (i : ℕ) : ℕ :=
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let slots := preset.SLOTS_PER_EPOCH.toNat
  let positions := Finset.range state.validators.data.size
  let validator (i : ℕ) := state.validators.data[i]?
  let effective (i : ℕ) := balanceAt state i
  let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
  let total := ((getTotalActiveBalance state).toOption.getD 0).toNat
  let baseTotal := (getBaseRewardTotal config state).toOption.getD 0
  let base (i : ℕ) := ((getBaseReward state baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat
  let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
  let den := max 1 (total / inc)
  let flagWeight := if .pq ≤ fork then
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
        (participationFlagWeight fork flag).toNat).sum
    else (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
  let seatReward := if .altair ≤ fork then ((syncParticipantReward state).toOption.getD 0).toNat
    else 0
  let seats (i : ℕ) := if during : .altair ≤ fork ∧ fork < .pq then
      ((state.currentSyncCommittee during).value.pubkeys.toList.filter fun key =>
        (validator i).any (·.pubkey == key)).length
    else 0
  (if .altair ≤ fork then
     (if .pq ≤ fork then base i * scale i * flagWeight / WEIGHT_DENOMINATOR.toNat
      else base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den))
   else 3 * (base i * max num den / den) + base i) + slots * (seats i * seatReward)

/-- The penalty of one validator in a reserve's epoch, at given orbit factors. -/
def reservePenalty (config : Config) (state : BeaconState preset fork) (scale : ℕ → ℕ)
    (i : ℕ) : ℕ :=
  let slots := preset.SLOTS_PER_EPOCH.toNat
  let p := parameters preset fork
  let validator (i : ℕ) := state.validators.data[i]?
  let effective (i : ℕ) := balanceAt state i
  let baseTotal := (getBaseRewardTotal config state).toOption.getD 0
  let base (i : ℕ) := ((getBaseReward state baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat
  let seatReward := if .altair ≤ fork then ((syncParticipantReward state).toOption.getD 0).toNat
    else 0
  let seats (i : ℕ) := if during : .altair ≤ fork ∧ fork < .pq then
      ((state.currentSyncCommittee during).value.pubkeys.toList.filter fun key =>
        (validator i).any (·.pubkey == key)).length
    else 0
  let score (i : ℕ) := if altair : .altair ≤ fork then
      (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
  let delay := ((getFinalityDelay state).toOption.getD 0).toNat
  let inactivity (i : ℕ) := if .altair ≤ fork then
      effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
        (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
    else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
      4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
    else 0
  (if .altair ≤ fork then base i * scale i else 3 * base i) + inactivity i +
    slots * (seats i * seatReward)

/-- A validator's credit grows with its orbit factor. -/
theorem reserveCredit_mono (config : Config) (state : BeaconState preset fork)
    {scale scale' : ℕ → ℕ} (i : ℕ) (le : scale i ≤ scale' i) :
    reserveCredit config state scale i ≤ reserveCredit config state scale' i := by
  unfold reserveCredit
  dsimp only
  split_ifs <;> first | exact le_rfl | gcongr

/-- A validator's penalty grows with its orbit factor. -/
theorem reservePenalty_mono (config : Config) (state : BeaconState preset fork)
    {scale scale' : ℕ → ℕ} (i : ℕ) (le : scale i ≤ scale' i) :
    reservePenalty config state scale i ≤ reservePenalty config state scale' i := by
  unfold reservePenalty
  dsimp only
  split_ifs <;> first | exact le_rfl | gcongr

/-- The parts of a quorum reserve that the pin's allowance weighs separately.

`falls` is the sum of the active validators' falls, a part of `loss`.

`keptRise` is the gain without the joining stakes: the rises of validators already active.

It keeps the deposit credit, which pays a pending key's top-up at a weighted end.

`rewardRise` is `keptRise` without the deposit credit and the due stake.

The pin charges those two credits to its due keys separately (pq-orbit-swarm task 332). -/
structure ReserveParts where
  gain : ℕ
  loss : ℕ
  falls : ℕ
  keptRise : ℕ
  rewardRise : ℕ

/-- The gain and the loss of a quorum reserve, at given orbit factors and a given set of risers.

`quorumReserve` is `2 * gain + 3 * loss` at `orbitScaleAt` and the validators active next epoch.

The risers are the validators whose headroom and band crossings the gain counts.

The fallers are the validators whose falls the loss counts. -/
def reserveGainLoss (config : Config) (state ancestor : BeaconState preset fork)
    (scale : ℕ → ℕ) (riser faller : ℕ → Bool) : ReserveParts :=
  --
  -- Every term reads the state, except the queue of partial withdrawals, which the ancestor holds.
  let epoch := getCurrentEpoch state
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let slots := preset.SLOTS_PER_EPOCH.toNat
  let p := parameters preset fork
  let positions := Finset.range state.validators.data.size
  let validator (i : ℕ) := state.validators.data[i]?
  let effective (i : ℕ) := balanceAt state i
  let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
  let cap (i : ℕ) :=
    ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset fork v).toNat).getD 0
  -- Each fork's largest effective balance: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  let capMax := if .pectra ≤ fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    else preset.MAX_EFFECTIVE_BALANCE.toNat
  let current (i : ℕ) := isActiveAt state epoch i
  let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
  let recent (i : ℕ) := before i || current i
  let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
  -- The base reward reads the total that the epoch's rewards read: from PQ, all active stake.
  let baseTotal := (getBaseRewardTotal config state).toOption.getD 0
  let base (i : ℕ) := ((getBaseReward state baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat
  let seatReward := if .altair ≤ fork then ((syncParticipantReward state).toOption.getD 0).toNat
    else 0
  -- PQ has no sync committee, so no seats.
  let seats (i : ℕ) := if during : .altair ≤ fork ∧ fork < .pq then
      ((state.currentSyncCommittee during).value.pubkeys.toList.filter fun key =>
        (validator i).any (·.pubkey == key)).length
    else 0
  let sync (i : ℕ) := seats i * seatReward
  let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
  -- The rewards and penalties of an epoch enter as upper bounds on those of its end.
  --
  -- From PQ a flag pays `b * w * P / (N * 64)`, with `N` the previous attesting set's balance.
  --
  -- That set holds every participant, so `P / N` is at most one.
  --
  -- The orbit's flag deltas are scaled, so its members' base rewards are too.
  let credit (i : ℕ) := reserveCredit config state scale i
  let penalty (i : ℕ) := reservePenalty config state scale i
  -- The proposer share of the sync rewards of a full epoch, paid per seat as in the sync step.
  let syncProposer := if .altair ≤ fork then
      slots * preset.SYNC_COMMITTEE_SIZE.toNat *
        ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
    else 0
  -- From PQ a proposer's reward reads each orbit attester's scaled base reward.
  let proposerCredit := (∑ i ∈ positions with recent i, base i * attesterScaleAt state i) +
    syncProposer
  let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
      v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
    p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let depositCredit := if electra : .pectra ≤ fork then
      (state.depositBalanceToConsume electra).toNat + depositChurn else 0
  let due := if electra : .pectra ≤ fork then
      (state.pendingConsolidations electra).data.toList.filter fun c =>
        ((validator c.sourceIndex.toNat).map fun v =>
          v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
    else []
  let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
  let proposers := if .altair ≤ fork then slots else 2 * slots
  let depositRecipients := if .pectra ≤ fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    else slots * preset.MAX_DEPOSITS.toNat
  let recipients := (if .pectra ≤ fork then depositRecipients else 0) + due.length + proposers
  let nP := state.slot.toNat - epoch.toNat * slots + 1
  let debited := ((if .shapella ≤ fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
    (if .pectra ≤ fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * nP
  let transfers := depositCredit + dueStake + proposerCredit + whistleblower
  let depositGain := if .pectra ≤ fork then 0 else depositRecipients * capMax
  let slashBack (i : ℕ) :=
    if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
  let syncP (i : ℕ) := nP * sync i
  let blockDeposits := if h : fork < .hegota then
      (if .pectra ≤ fork then 0
       else min (preset.MAX_DEPOSITS.toNat * nP) (state.eth1DepositIndex h).toNat)
    else 0
  let creditedP :=
    (if proposerCredit = 0 ∧ seatReward = 0 ∧ positions.filter (slashed ·) = ∅ then 0 else nP) +
      blockDeposits
  -- A riser's credit may be debited inside the epoch, so the largest credit reads the risers.
  let creditMax := positions.sup fun i => if riser i then credit i else 0
  let joining := joiningStake state
  let crossing := ∑ i ∈ positions with riser i,
    if effective i < cap i then
      (let top := actual i + slashBack i + syncP i + credit i
       if effective i + preset.upwardBand < top then top - effective i else 0)
    else (if preset.upwardBand < credit i then credit i else 0)
  let headroom :=
    ∑ i ∈ positions with riser i, (capMax - effective i)
  -- The gain counts validators that join the active set, and the band-crossing rises of the others.
  --
  -- From PQ it also counts the validators that join the core.
  let keptRise := min headroom (crossing +
    (recipients + debited) * preset.upwardBand + debited * creditMax + transfers + depositGain)
  let gain := joining + (coreJoining state + keptRise)
  let partials (i : ℕ) := if electra : .pectra ≤ fork then
      (((ancestor.pendingPartialWithdrawals electra).data.toList.filter fun w =>
        w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
    else 0
  let fall (i : ℕ) :=
    let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
    if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
  let syncPMax := positions.sup fun i => if current i then syncP i else 0
  let whistleblowerP :=
    (∑ i ∈ positions with slashed i, effective i) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let maskBudget := if .pectra ≤ fork then
      min (proposerCredit + whistleblowerP)
        (preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (capMax - preset.MIN_ACTIVATION_BALANCE.toNat))
    else 0
  -- The loss counts each active validator's penalties and due partial withdrawals.
  --
  -- It rounds them to bands.
  let falls := ∑ i ∈ positions with faller i, fall i
  let loss := falls + creditedP * (inc + 2 * preset.downwardBand + syncPMax) + maskBudget
  -- The kept rise without the deposit credit and the due stake.
  --
  -- Keep it the last `let`: `pinBranchDriftWithin_of_run` extracts the `let`s above by position.
  let rewardRise := min headroom (crossing + (recipients + debited) * preset.upwardBand +
    debited * creditMax + proposerCredit + whistleblower + depositGain)
  ⟨gain, loss, falls, keptRise, rewardRise⟩

/-- The quorum reserve is twice the gain and three times the loss of `reserveGainLoss`.

Its factors are `orbitScaleAt`, its risers the validators active next epoch, its fallers those now.
-/
theorem quorumReserve_eq_reserveGainLoss (config : Config)
    (state ancestor : BeaconState preset fork) :
    quorumReserve config state ancestor =
      2 * (reserveGainLoss config state ancestor (orbitScaleAt state)
          (isActiveAt state (getCurrentEpoch state + 1))
          (isActiveAt state (getCurrentEpoch state))).gain +
        3 * (reserveGainLoss config state ancestor (orbitScaleAt state)
          (isActiveAt state (getCurrentEpoch state + 1))
          (isActiveAt state (getCurrentEpoch state))).loss := by
  unfold quorumReserve reserveGainLoss
  rfl

/-- A fall of the reserve's shape grows with the amount subtracted from the balance. -/
theorem reserveFall_mono {effective balance band inc p q : ℕ} (le : p ≤ q) :
    (if effective ≤ balance - p + band then 0
     else effective - (balance - p - (balance - p) % inc)) ≤
    (if effective ≤ balance - q + band then 0
     else effective - (balance - q - (balance - q) % inc)) := by
  have floor : balance - q - (balance - q) % inc ≤ balance - p - (balance - p) % inc := by
    rcases Nat.eq_zero_or_pos inc with zero | pos
    · subst zero
      simp
    · have := Nat.div_add_mod (balance - q) inc
      have := Nat.div_add_mod (balance - p) inc
      have := Nat.mul_le_mul_left inc (Nat.div_le_div_right (c := inc)
        (show balance - q ≤ balance - p by omega))
      omega
  split <;> split <;> omega

/-- `reserveGainLoss` grows with the orbit factors and the sets of risers and fallers. -/
theorem reserveGainLoss_mono (config : Config) (state ancestor : BeaconState preset fork)
    {scale scale' : ℕ → ℕ} {riser riser' faller faller' : ℕ → Bool}
    (scales : ∀ i, scale i ≤ scale' i) (risers : ∀ i, riser i = true → riser' i = true)
    (fallers : ∀ i, faller i = true → faller' i = true) :
    (reserveGainLoss config state ancestor scale riser faller).gain ≤
        (reserveGainLoss config state ancestor scale' riser' faller').gain ∧
      (reserveGainLoss config state ancestor scale riser faller).loss ≤
        (reserveGainLoss config state ancestor scale' riser' faller').loss := by
  have credit := fun i => reserveCredit_mono config state (scale' := scale') i (scales i)
  have penalty := fun i => reservePenalty_mono config state (scale' := scale') i (scales i)
  -- Every riser of the first set is a riser of the second.
  have sub : (Finset.range state.validators.data.size).filter (fun i => riser i = true) ⊆
      (Finset.range state.validators.data.size).filter (fun i => riser' i = true) :=
    fun i member => by
      simp only [Finset.mem_filter] at member ⊢
      exact ⟨member.1, risers i member.2⟩
  unfold reserveGainLoss
  dsimp only
  refine ⟨?_, ?_⟩
  · gcongr _ + (_ + min ?_ (?_ + _ + _ * ?_ + _ + _))
    · exact Finset.sum_le_sum_of_subset sub
    · refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.sum_le_sum_of_subset sub)
      have := credit i
      split_ifs <;> omega
    · refine Finset.sup_mono_fun fun i _ => ?_
      by_cases rises : riser i = true
      · simp only [rises, risers i rises, ↓reduceIte]
        exact credit i
      · simp only [rises, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
  · have subF : (Finset.range state.validators.data.size).filter (fun i => faller i = true) ⊆
        (Finset.range state.validators.data.size).filter (fun i => faller' i = true) :=
      fun i member => by
        simp only [Finset.mem_filter] at member ⊢
        exact ⟨member.1, fallers i member.2⟩
    gcongr ?_ + _ + _
    exact (Finset.sum_le_sum fun i _ => reserveFall_mono (Nat.add_le_add_left (penalty i) _)).trans
      (Finset.sum_le_sum_of_subset subF)

/-- The gain and the loss of the pin's end reserve at a state, from PQ.

They are those of `quorumReserve`, with two changes.

Every member of the previous orbit is scaled, `pinOrbitScaleAt`.

Its headroom, crossings and falls count each validator active at some epoch up to `windowEnd`. -/
def pinEndGainLoss (config : Config) (state ancestor : BeaconState preset fork)
    (windowEnd : Epoch) : ReserveParts :=
  reserveGainLoss config state ancestor (pinOrbitScaleAt state) (pinUpcomingAt state windowEnd)
    (pinUpcomingAt state windowEnd)

/-- The pin's orbit factor is at least the quorum reserve's, validator by validator. -/
theorem orbitScaleAt_le_pinOrbitScaleAt (state : BeaconState preset fork) (i : ℕ) :
    orbitScaleAt state i ≤ pinOrbitScaleAt state i := by
  unfold orbitScaleAt pinOrbitScaleAt
  split
  · rename_i pq
    cases prev : getAttestingSet state pq (getPreviousEpoch state) with
    | error => simp
    | ok previous => split <;> (repeat' split) <;> simp_all
  · exact le_rfl

/-- A validator active in the next epoch is a riser of the pin, when the window reaches it. -/
theorem pinUpcomingAt_of_isActiveAt {state : BeaconState preset fork} {windowEnd : Epoch} {i : ℕ}
    (active : isActiveAt state (getCurrentEpoch state + 1) i = true)
    (reach : getCurrentEpoch state + 1 ≤ windowEnd) : pinUpcomingAt state windowEnd i = true := by
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  unfold pinUpcomingAt
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  rw [UInt64.le_iff_toNat_le] at reach live ⊢
  rw [UInt64.lt_iff_toNat_lt] at live ⊢
  rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- A validator active now is a riser of the pin, when the window reaches the next epoch. -/
theorem pinUpcomingAt_of_isActiveAt_current {state : BeaconState preset fork} {windowEnd : Epoch}
    {i : ℕ} (active : isActiveAt state (getCurrentEpoch state) i = true)
    (reach : getCurrentEpoch state + 1 ≤ windowEnd) : pinUpcomingAt state windowEnd i = true := by
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  -- The epoch is below the exit, so its successor does not wrap.
  have below := UInt64.lt_iff_toNat_lt.mp live.2
  have small := v.exitEpoch.toNat_lt
  have nextNat : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  rw [UInt64.le_iff_toNat_le, nextNat] at reach
  unfold pinUpcomingAt
  refine Bool.or_eq_true_iff.mpr (.inl ?_)
  simp only [active, Bool.and_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  omega

/-- The pin's end reserve is at least the quorum reserve at the same state.

It holds when the window reaches the state's next epoch. -/
theorem quorumReserve_le_pinEndReserve (config : Config) (state ancestor : BeaconState preset fork)
    {windowEnd : Epoch} (reach : getCurrentEpoch state + 1 ≤ windowEnd) :
    quorumReserve config state ancestor ≤
      2 * (pinEndGainLoss config state ancestor windowEnd).gain +
        3 * (pinEndGainLoss config state ancestor windowEnd).loss := by
  rw [quorumReserve_eq_reserveGainLoss]
  obtain ⟨gain, loss⟩ := reserveGainLoss_mono config state ancestor
    (riser := isActiveAt state (getCurrentEpoch state + 1))
    (riser' := pinUpcomingAt state windowEnd) (faller := isActiveAt state (getCurrentEpoch state))
    (faller' := pinUpcomingAt state windowEnd) (orbitScaleAt_le_pinOrbitScaleAt state)
    (fun _ active => pinUpcomingAt_of_isActiveAt active reach)
    fun _ active => pinUpcomingAt_of_isActiveAt_current active reach
  unfold pinEndGainLoss
  omega

/-- The core turnover that a state already holds, at some weights.

A receiver one epoch later counts the next core, and still counts the current core's voters.

A receiver in the call's epoch still counts the previous core's voters. -/
def coreTurnoverAt (weight : ValidatorIndex → ℕ) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) : ℕ :=
  let previous := coreSetAt state pq (getPreviousEpoch state)
  let current := coreSetAt state pq (getCurrentEpoch state)
  let next := coreSetAt state pq (getCurrentEpoch state + 1)
  3 * stake weight (previous \ current) + 2 * stake weight (current \ next) +
    stake weight (next \ current)

/-- The core turnover that the call's state already holds, at its effective balances. -/
def pinTurnover (state : BeaconState preset fork) (pq : .pq ≤ fork) : ℕ :=
  coreTurnoverAt (fun v => balanceAt state v.toNat) state pq

/-- The charge for both branches' core updates over `depth` epochs, with a cohort charge.

Each branch admits at most `b`, the opening bank and the churn, and its departures `U`.

It displaces at most as much, so a branch removes at most `b + 2 * U`.

The call's turnover pays for the members of the split's next core that the call's core lacks.

Then the counted branch's admissions cost once, and the call's admissions twice.

The counted branch's removals cost twice.

That is at most `5 * b + 2 * U_call + 5 * U_counted`, below `5 * b + 7 * (envelope + cohort)`.

It is a bound, not a claim that the coefficients are the least possible. -/
def pinCoreCharge (config : Config) (preset : Preset) (depth cohort : ℕ) : ℕ :=
  5 * (3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + depth * pinCoreChurn config preset) +
    7 * (pinExitEnvelope config preset depth + cohort)

/-- The conservative guard on the depth that the PQ pin reserve charges past depth 4.

It was set by pq-orbit-swarm task 338.

On mainnet's capped Threshold row the priced cutoff at 80% is depth 108, and the guard stays at 40.

`review/pq-ring-fcr-l8-depth2/deep_pin2_electra.md`, the 2,048 ETH cap table, prices it. -/
def pinDeepGuard : ℕ := 40

/-- The deepest pin that the deep charge covers on a preset: `pinDeepGuard`.

Past `MAX_SEED_LOOKAHEAD + 1` the counted branch's bookings after the split land by its state.

`pinPostEnvelope` charges them, so the guard needs no seed bound. -/
def pinDeepLimit (_preset : Preset) : ℕ :=
  pinDeepGuard

/-- The exit churn of one epoch at the largest PQ total: the per-epoch exit term of the envelope.
-/
def pinExitChurn (config : Config) (preset : Preset) : ℕ :=
  (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (pinCoreTotal config preset / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat

/-- The consolidation churn of one epoch at the largest PQ total: the envelope's other term. -/
def pinConsolidationChurn (config : Config) (preset : Preset) : ℕ :=
  (roundToIncrement preset
    (pinCoreTotal config preset / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat

/-- What the exit queue of a state carries above a cap, where the carry still counts.

The carry counts while the queue's epoch is no earlier than a booking at the state would land in.

Before that epoch a booking restarts the queue at its own churn, so the carry no longer counts.

Before Electra there is no queue. -/
def exitCarryExcess (cap : ℕ) (s : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    if (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (s.earliestExitEpoch electra).toNat then
      (s.exitBalanceToConsume electra).toNat - cap
    else 0
  else 0

/-- What the consolidation queue of a state carries above a cap, where the carry still counts. -/
def consolidationCarryExcess (cap : ℕ) (s : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    if (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (s.earliestConsolidationEpoch electra).toNat then
      (s.consolidationBalanceToConsume electra).toNat - cap
    else 0
  else 0

/-- What the departure queues of a state carry above two caps, where each carry still counts. -/
def queueCarryExcess (exitCap consolidationCap : ℕ) (s : BeaconState preset fork) : ℕ :=
  exitCarryExcess exitCap s + consolidationCarryExcess consolidationCap s

/-- What the departure queues of a state carry above the PQ churns at `pinCoreTotal`.

From PQ each booking moves the queue under those churns, so this is what the state inherited.

At the first PQ state it is what Heze's churn left, at most one epoch of the largest churn read.

From PQ it falls to `0` once each queue has moved (`pinCarryExcess_eq_zero_of_moved`). -/
def pinCarryExcess (s : BeaconState preset fork) : ℕ :=
  queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset) s

/-- What the counted branch's exits booked after the split land by its state, at depth `d`.

A booking in the split's epoch or later lands `MAX_SEED_LOOKAHEAD + 1` epochs on.

Up to that depth none lands by the counted state, at most `d - 1` epochs after the split.

Past it the charge is the exit envelope of the epochs after the split's epoch plus the lookahead.

It adds `carry` once: what the queues carry above the PQ churns at the finalized state. -/
def pinPostEnvelope (config : Config) (preset : Preset) (depth carry : ℕ) : ℕ :=
  if depth ≤ preset.MAX_SEED_LOOKAHEAD.toNat + 1 then 0
  else pinExitEnvelope config preset (depth - (preset.MAX_SEED_LOOKAHEAD.toNat + 1)) + carry

/-- The charge for both branches' core updates past depth 4.

From depth 5 the call's previous core is one that its branch wrote.

So the call's branch also pays its removals, once, besides its admissions, twice.

The counted branch pays its admissions once and its removals twice.

Each branch admits at most `b`, and displaces at most `b`, plus its credits.

The call's departures are in its cohort, and so are the counted ones with an exit set at the split.

The others are the counted branch's bookings after the split, `pinPostEnvelope`.

That is `6 * b + 4 * U_call + 5 * U_counted`, at most `6 * b + 9 * cohort + 5 * post`.

The post bookings include `carry` once, what the queues carry above the PQ churns. -/
def pinDeepCoreCharge (config : Config) (preset : Preset) (depth cohort carry : ℕ) : ℕ :=
  6 * (3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + depth * pinCoreChurn config preset) +
    9 * cohort +
    5 * pinPostEnvelope config preset depth carry

/-- The core term of the pin reserve: `0` before PQ.

Within depth 4 it charges both branches' core updates since their split, and the call's turnover.

Past depth 4 and up to `pinDeepLimit` it charges them with `pinDeepCoreCharge`.

That charge reads the finalized state's queue carries above the PQ churns, `pinCarryExcess`.

Past that it is three times the call's core, so no voter set meets the reserved count. -/
def pinCoreReserve (config : Config) (state finalizedState : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    if pinDepth state finalizedState ≤ 4 then
      pinCoreCharge config preset (pinDepth state finalizedState)
          (pinCohort state finalizedState) +
        pinTurnover state pq
    else if pinDepth state finalizedState ≤ pinDeepLimit preset then
      pinDeepCoreCharge config preset (pinDepth state finalizedState)
          (pinCohort state finalizedState) (pinCarryExcess (config := config) finalizedState) +
        pinTurnover state pq
    else 3 * stake (fun v => balanceAt state v.toNat) (coreSetAt state pq (getCurrentEpoch state))
  else 0

/-- Before PQ the core term is `0`. -/
theorem pinCoreReserve_of_lt_pq (early : fork < .pq) (config : Config)
    (state finalizedState : BeaconState preset fork) :
    pinCoreReserve config state finalizedState = 0 :=
  dite_eq_right (Nat.not_le_of_lt early)

/-- A state at the last slot of its epoch, with nothing else changed.

A quorum reserve read there counts a full epoch of blocks. -/
def atEpochEnd (state : BeaconState preset fork) : BeaconState preset fork :=
  { state with slot := getCurrentEpoch state * preset.SLOTS_PER_EPOCH +
      (preset.SLOTS_PER_EPOCH - 1) }

/-- The partial withdrawals of the finalized state's queue that fall due in the pin's window.

The window ends at the epoch after the state's. Before Electra there is no queue. -/
def pinPartialsDue (state finalizedState : BeaconState preset fork) :
    List PendingPartialWithdrawal :=
  if electra : .pectra ≤ fork then
    (finalizedState.pendingPartialWithdrawals electra).data.toList.filter fun w =>
      w.withdrawableEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1
  else []

/-- The partials due for one registry index in the call's window, read at the finalized state. -/
def pinPartialDueAmount (state finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  ((pinPartialsDue state finalizedState).filter (fun w => w.validatorIndex.toNat = i) |>.map
    (·.amount.toNat)).sum

/-- The finalized state's effective balance above its actual balance at one registry index. -/
def pinOriginDeficit (finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  balanceAt finalizedState i - actualBalanceAt ⟨fork, finalizedState⟩ i

/-- Unslashed, not-yet-exited indices with a due partial or an above-band origin deficit. -/
def pinBridgeEnvelope (state finalizedState : BeaconState preset fork) : Finset ℕ :=
  (Finset.range finalizedState.validators.data.size).filter fun i =>
    ((finalizedState.validators.data[i]?).any fun v =>
      decide (v.slashed = false ∧ getCurrentEpoch finalizedState < v.exitEpoch)) = true ∧
      (0 < pinPartialDueAmount state finalizedState i ∨
        preset.downwardBand < pinOriginDeficit finalizedState i)

/-- The payment, origin deficit and rounding allowance for an exposed index. -/
def pinBridgeExposure (state finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  pinPartialDueAmount state finalizedState i + pinOriginDeficit finalizedState i +
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1)

/-- Five times the exposure of the finalized-state envelope, without the cohort uplift. -/
def pinBridgeBound (state finalizedState : BeaconState preset fork) : ℕ :=
  5 * ∑ i ∈ pinBridgeEnvelope state finalizedState, pinBridgeExposure state finalizedState i

/-- The falls of the validators with a partial due in the window, three times on each branch.

It charges each one's whole effective balance at the finalized state, and `0` when nothing is due.
-/
def pinSeparatorTerm (state finalizedState : BeaconState preset fork) : ℕ :=
  6 * ∑ v ∈ ((pinPartialsDue state finalizedState).map (·.validatorIndex.toNat)).toFinset,
    balanceAt finalizedState v

/-- The joint coefficient of a near-exit cohort member's uplift, drift and bridge together.

It is the largest over every admissible membership at depth `d` (pq-orbit-swarm task 331).

It is `5`, `6` and `8` at depths 2, 3 and 4.

Depth 2 is `5`, not `3`, because `BridgeFits` lets the counted state sit in the call's epoch.

A cohort key in the call's current core, outside its next core and not a voter, weighs `3 + 2`.

This is from pq-orbit-swarm task 324. -/
def pinCohortCoeff (depth : ℕ) : ℕ :=
  if depth ≤ 2 then 5 else if depth = 3 then 6 else 8

/-- The cohort's joint coefficient is at least five at every depth, the drift's weight. -/
theorem five_le_pinCohortCoeff (depth : ℕ) : 5 ≤ pinCohortCoeff depth := by
  unfold pinCohortCoeff
  split_ifs <;> omega

/-- The joint coefficient of the rise of a key with a partial due at the finalized state.

The key is outside the cohort. The values are `6`, `7` and `9` at depths 2, 3 and 4. -/
def pinDueCoeff (depth : ℕ) : ℕ :=
  if depth ≤ 2 then 6 else if depth = 3 then 7 else 9

/-- The extra weight on the call's falls that the bridge's repricing needs at depth `d`.

It is `0`, `1` and `5` at depths 2, 3 and 4. -/
def pinExtraFalls (depth : ℕ) : ℕ :=
  if depth ≤ 2 then 0 else if depth = 3 then 1 else 5

/-- Whether a validator of the call's state has a partial due in the window, outside the cohort.

It is unslashed at the finalized state, and its exit is after the finalized state's epoch. -/
def pinDueMember (state finalizedState : BeaconState preset fork) (i : ℕ) : Bool :=
  !pinCohortMember state finalizedState i &&
    (pinPartialsDue state finalizedState).any (·.validatorIndex.toNat == i) &&
    (finalizedState.validators.data[i]?).any fun v =>
      !v.slashed && decide (getCurrentEpoch finalizedState < v.exitEpoch)

/-- The caps of the validators with a partial due in the window, outside the cohort.

It prices the repricing of post-split bookings, which applies only outside the cohort. -/
def pinDueCaps (state finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range state.validators.data.size with pinDueMember state finalizedState i,
    PinTerms.capAt ⟨fork, state⟩ i

/-- Whether a validator of the finalized state is idle there.

It was not active in the finalized state's previous epoch, and it is unslashed and exits later.

Such a key can still be paid a queued partial earlier in that epoch, before the finalized state. -/
def pinFinIdleMember (_state finalizedState : BeaconState preset fork) (i : ℕ) : Bool :=
  !isActiveAt finalizedState (getPreviousEpoch finalizedState) i &&
    (finalizedState.validators.data[i]?).any fun v =>
      !v.slashed && decide (getCurrentEpoch finalizedState < v.exitEpoch)

/-- The effective balances at the finalized state of its idle keys.

It bounds their falls at the end of the finalized state's own epoch. -/
def pinFinIdleFalls (state finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range finalizedState.validators.data.size with
      pinFinIdleMember state finalizedState i,
    balanceAt finalizedState i

/-- The partials due in the window, over every validator of the call's state.

The cohort is included: a cohort key that just activated can carry a queued partial. -/
def pinDueAmounts (state finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range state.validators.data.size, pinPartialDueAmount state finalizedState i

/-- The number of validators of the call's state with a partial due in the window. -/
def pinDueCount (state finalizedState : BeaconState preset fork) : ℕ :=
  ((Finset.range state.validators.data.size).filter
    fun i => pinPartialDueAmount state finalizedState i ≠ 0).card

/-- A validator is in at most one of the two uplift classes. -/
theorem pinDueMember_disjoint {state finalizedState : BeaconState preset fork} {i : ℕ}
    (due : pinDueMember state finalizedState i = true) :
    pinCohortMember state finalizedState i = false := by
  simp only [pinDueMember, Bool.and_eq_true, Bool.not_eq_true'] at due
  exact due.1.1

/-- The parts of the call's end reserve: the pin-only reserve at the call's epoch end. -/
def pinCallParts (config : Config) (state finalizedState : BeaconState preset fork) :
    ReserveParts :=
  pinEndGainLoss config (atEpochEnd state) finalizedState (getCurrentEpoch state + 1)

/-- The weighted end reserves of both branches at depth `d`, at the maximum count of ends.

Branch A crosses `d - 2` ends at `2 * G + 4 * L`, branch B `d - 1` at `3 * G + 2 * L`.

The bridge's repricing adds `pinExtraFalls d` falls and `3 * (d - 2)` kept rises. -/
def pinWeightedEnds (parts : ReserveParts) (depth : ℕ) : ℕ :=
  (depth - 2) * (2 * parts.gain + 4 * parts.loss) +
    (depth - 1) * (3 * parts.gain + 2 * parts.loss) +
    pinExtraFalls depth * parts.falls + 3 * (depth - 2) * parts.keptRise

/-- The deposit balance to consume that the finalized state carries, `0` before Electra. -/
def pinDepositCarry (finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then (finalizedState.depositBalanceToConsume electra).toNat else 0

/-- The consolidations that can land on a partial-due key in the pin's window, at their caps.

They are the entries of the finalized state's queue whose target is a due key.

Their source is unslashed there and can withdraw by the epoch after the call's.

Each counts at its source's cap at the finalized state.

A consolidation that lands within the window was queued at the finalized state.

`Run.consolidationsDue_subset_of_pq` and `Run.consolidationLanded_of_pq` prove it. -/
def pinDueLanded (state finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    (((finalizedState.pendingConsolidations electra).data.toList.filter fun c =>
        pinDueMember state finalizedState c.targetIndex.toNat &&
          (finalizedState.validators.data[c.sourceIndex.toNat]?).any fun v =>
            !v.slashed &&
              decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1)).map
      fun c => PinTerms.capAt ⟨fork, finalizedState⟩ c.sourceIndex.toNat).sum
  else 0

/-- The reach of the partial-due keys over both branches' epoch ends.

The carry counts twice, once per branch, and each end adds the deposit churn cap.

The landings count once: each eligible entry of the initial queue counts once.

Both branches land entries from that queue, but not necessarily the same entries.

One branch can slash a source that the other lands. -/
def pinDueReachOf (carry churn ends rewards landed : ℕ) : ℕ :=
  2 * carry + ends * churn + rewards + landed

/-- The call's reach for the partial-due keys at depth `d`.

Both branches cross `2 * d - 3` ends.

Each is charged the deposit churn cap and the call's reward rise. -/
def pinDueCallReach (config : Config) (state finalizedState : BeaconState preset fork) : ℕ :=
  let ends := 2 * pinDepth state finalizedState - 3
  pinDueReachOf (pinDepositCarry finalizedState)
    config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat ends
    (ends * (pinCallParts config state finalizedState).rewardRise)
    (pinDueLanded state finalizedState)

/-- At depth 4 the call's reach charges five ends, at the config's churn cap and its reward rise.
-/
theorem pinDueCallReach_of_depth_four {config : Config}
    {state finalizedState : BeaconState preset fork} (four : pinDepth state finalizedState = 4) :
    pinDueCallReach config state finalizedState =
      pinDueReachOf (pinDepositCarry finalizedState)
        config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat 5
        (5 * (pinCallParts config state finalizedState).rewardRise)
        (pinDueLanded state finalizedState) := by
  simp only [pinDueCallReach, four]

/-- The churn cap that the reach reads is 256 ETH on mainnet and 128 ETH on minimal. -/
theorem pinDueReach_churn_caps :
    Config.mainnet.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = 256 * 10 ^ 9 ∧
      Config.minimal.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = 128 * 10 ^ 9 := by
  decide

/-! ### The partial-due term on the 8-key trace, in the kernel

Eight keys with an 8,192 ETH cap, at depth 4 on mainnet, with no carry and no landing.

The trace is historical: PQ now keeps Electra's 2,048 ETH cap.

At that cap the cap-only term `9 * 8 * 2048` would be 147,456 ETH.

The arithmetic below is unchanged.

The reward rise per end is the light-orbit free seat's, 1,048.310854172 ETH.

Each wrong reading below gives another value. -/

/-- The reach charges `2 * 4 - 3 = 5` ends at 256 ETH plus the reward rise each, below the caps. -/
theorem pinDueTerm_trace_mainnet :
    pinDueCoeff 4 * min (8 * 8192 * 10 ^ 9)
        (pinDueReachOf 0 (256 * 10 ^ 9) (2 * 4 - 3) ((2 * 4 - 3) * 1048310854172) 0) =
      58693988437740 := by decide

/-- Counting only branch B's `d - 1` ends would charge less than both branches' ends. -/
theorem pinDueTerm_trace_one_branch :
    pinDueCoeff 4 * min (8 * 8192 * 10 ^ 9)
        (pinDueReachOf 0 (256 * 10 ^ 9) (4 - 1) ((4 - 1) * 1048310854172) 0) ≠
      58693988437740 := by decide

/-- Minimal's churn cap is 128 ETH, so the same trace charges less there than at a fixed 256 ETH. -/
theorem pinDueTerm_trace_minimal :
    pinDueCoeff 4 * min (8 * 8192 * 10 ^ 9)
        (pinDueReachOf 0 (128 * 10 ^ 9) (2 * 4 - 3) ((2 * 4 - 3) * 1048310854172) 0) =
      52933988437740 := by decide

/-- The cap form of task 331 charged the eight caps nine times. -/
theorem pinDueTerm_trace_cap_form :
    pinDueCoeff 4 * (8 * 8192 * 10 ^ 9) = 589824000000000 ∧
      pinDueCoeff 4 * (8 * 8192 * 10 ^ 9) ≠ 58693988437740 := by decide

/-- Each branch can spend the carry, so the reach counts it twice, not once. -/
theorem pinDueReachOf_carry_twice :
    pinDueReachOf (100 * 10 ^ 9) 0 0 0 0 = 200 * 10 ^ 9 ∧
      pinDueReachOf (100 * 10 ^ 9) 0 0 0 0 ≠ 100 * 10 ^ 9 := by decide

/-- Each eligible entry of the initial queue counts once in the reach.

The branches need not land the same entries, since one branch can slash a source. -/
theorem pinDueReachOf_landed_once :
    pinDueReachOf 0 0 0 0 (2048 * 10 ^ 9) = 2048 * 10 ^ 9 := by decide

/-! ### The due keys' repricing weight on the capped ring, in the kernel

The capped ring holds 7,168 keys at the 2,048 ETH cap, with an 80% margin of 5,872,025.6 ETH.

Its reserves at depths 40, 115 and 116 are `deep_pin2.py`'s, in Gwei, with no due key.

Its rows hold no due key, so the repricing part `5 * pinDueCaps` adds nothing there.

One due key at the cap would add five caps, 10,240 ETH. -/

/-- With no due key the term adds nothing: d40 uses 34.26% and depth 115 is the deepest that fits.
-/
theorem pinDueRepricing_ring_mainnet :
    2011828299382784 + (12 + 5) * 0 < 5872025600000000 ∧
      5865716130627584 + (12 + 5) * 0 < 5872025600000000 ∧
      ¬ 5917101301710848 + (12 + 5) * 0 < 5872025600000000 := by decide

/-- One due key at the cap adds 10,240 ETH of repricing; at depth 115 that no longer fits.

It is five caps, the difference between `(12 + 5)` and `12` caps. -/
theorem pinDueRepricing_one_key_mainnet :
    (12 + 5) * (2048 * 10 ^ 9) - 12 * (2048 * 10 ^ 9) = 10240 * 10 ^ 9 ∧
      ¬ 5865716130627584 + 5 * (2048 * 10 ^ 9) < 5872025600000000 := by decide

/-! ### The idle keys at the finalized state's own epoch end, in the kernel

The joint bound charges such a key at `7` and `5` there, as a due key, and the repricing at `5`.

The capped ring's rows hold no idle key at the finalized state, so the term adds nothing there.

One idle key at the 2,048 ETH cap would add seventeen caps, 34,816 ETH. -/

/-- With no idle key the term adds nothing: d40 still uses 34.26%, and depth 115 still fits. -/
theorem pinFinIdle_ring_mainnet :
    2011828299382784 + (12 + 5) * 0 < 5872025600000000 ∧
      5865716130627584 + (12 + 5) * 0 < 5872025600000000 ∧
      ¬ 5917101301710848 + (12 + 5) * 0 < 5872025600000000 := by decide

/-- One idle key at the cap adds 34,816 ETH, and depth 115 then no longer fits. -/
theorem pinFinIdle_one_key_mainnet :
    (12 + 5) * (2048 * 10 ^ 9) = 34816 * 10 ^ 9 ∧
      ¬ 5865716130627584 + (12 + 5) * (2048 * 10 ^ 9) < 5872025600000000 := by decide

/-! ### The due keys' term per charged end, in the kernel

A due key's idle falls sum to at most its due amount and one band and one increment per end.

The call's branch charges at most `d - 2` ends at weight 7, and the counted one `d - 1` at 5.

The capped ring's rows hold no due key, so the term adds nothing there.

On mainnet the band and the increment are 0.25 and 1 ETH. -/

/-- On mainnet a charged end adds 1.25 ETH to a due key's idle falls. -/
theorem pinDueEnds_band_mainnet :
    Preset.mainnet.downwardBand + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat =
      1250000000 := by decide

/-- With no due key the term adds nothing: d40 still uses 34.26%, and depth 115 still fits. -/
theorem pinDueEnds_ring_mainnet :
    2011828299382784 + 7 * (0 + 38 * 1250000000 * 0) + 5 * (0 + 39 * 1250000000 * 0) +
        5 * 0 < 5872025600000000 ∧
      5865716130627584 + 7 * (0 + 113 * 1250000000 * 0) + 5 * (0 + 114 * 1250000000 * 0) +
        5 * 0 < 5872025600000000 := by
  decide

/-- One due key of 2,016 ETH costs 24,768.25 ETH at d40 in the per-end term.

With its repricing at the cap, depth 114 fits and depth 115 does not. -/
theorem pinDueEnds_one_key_mainnet :
    7 * (2016000000000 + 38 * 1250000000 * 1) + 5 * (2016000000000 + 39 * 1250000000 * 1) =
        24768250000000 ∧
      5814330959544320 + 7 * (2016000000000 + 112 * 1250000000 * 1) +
          5 * (2016000000000 + 113 * 1250000000 * 1) + 5 * (2048 * 10 ^ 9) <
        5872025600000000 ∧
      ¬ 5865716130627584 + 7 * (2016000000000 + 113 * 1250000000 * 1) +
          5 * (2016000000000 + 114 * 1250000000 * 1) + 5 * (2048 * 10 ^ 9) <
        5872025600000000 := by decide

/-- Charging the call's branch `d - 2` ends saves 8.75 ETH per due key at d40.

That is one band and one increment at weight 7, against `d - 1` ends for both branches.

Swapping the two counts, `d - 1` at 7 and `d - 2` at 5, would charge 2.5 ETH more. -/
theorem pinDueEnds_branchA_mainnet :
    12 * (2016000000000 + 39 * 1250000000 * 1) -
        (7 * (2016000000000 + 38 * 1250000000 * 1) + 5 * (2016000000000 + 39 * 1250000000 * 1)) =
      8750000000 ∧
      7 * (2016000000000 + 39 * 1250000000 * 1) + 5 * (2016000000000 + 38 * 1250000000 * 1) =
        24770750000000 := by decide

/-- The consolidation inflow's coefficient at depth `d`: `6` at depths 3 and 4, `0` at depth 2.

The integrator ruled these values on pq-orbit-swarm task 349.

At depth 2 no end of a branch is before the call's epoch, so nothing is charged. -/
def pinInflowCoeff (depth : ℕ) : ℕ :=
  if depth ≤ 2 then 0 else 6

/-- From PQ within depth 4, the call's allowance for its balance drift since the split.

Its branch part weighs each epoch end that the branches cross, `pinWeightedEnds`.

Each end is read at a full epoch, with the partials of the finalized state, as the pin-only reserve.

It adds the bridge's exposure and its validators' falls, read at the finalized state.

It adds the cohort's caps at its joint coefficient.

It adds the consolidations that the finalized state's queue can move into a key by the call.

The partial-due keys add nothing: the bridge charges them at most their falls (`PinDueBridge.lean`).

The outer `max` keeps the call's own quorum reserve. -/
def pinCallAllowance (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    ℕ :=
  max (quorumReserve config state ancestor)
      (pinWeightedEnds (pinCallParts config state finalizedState)
        (pinDepth state finalizedState)) +
    pinBridgeBound state finalizedState +
    pinCohortCoeff (pinDepth state finalizedState) * pinCohort state finalizedState +
    pinSeparatorTerm state finalizedState +
    pinConsolidationInflow (pinInflowCoeff (pinDepth state finalizedState)) state finalizedState

/-- The extra weight on the falls at an epoch end that the deep ledger's bridge needs at depth `d`.

At depth 5 it is the enumerated value over core memberships, `12` (`PinDeepCoefficients.lean`).

From depth 6 it is the per-end sum `6 * d - 15` (`PinDeepGeneric.fallsExtra_eq`). -/
def pinDeepFalls (depth : ℕ) : ℕ :=
  if depth ≤ 5 then 12 else 6 * depth - 15

/-- The weighted end reserves of both branches past depth 4, at the maximum count of ends.

Branch A crosses `d - 2` ends at `2 * G + 4 * L`, branch B `d - 1` at `3 * G + 2 * L`.

The bridge adds `pinDeepFalls d` falls and `4 * d - 10` kept rises (`PinDeepGeneric`). -/
def pinDeepWeightedEnds (parts : ReserveParts) (depth : ℕ) : ℕ :=
  (depth - 2) * (2 * parts.gain + 4 * parts.loss) +
    (depth - 1) * (3 * parts.gain + 2 * parts.loss) +
    pinDeepFalls depth * parts.falls + (4 * depth - 10) * parts.keptRise

/-- The bridge's exposure past depth 4: eight times that of the finalized-state envelope.

At depth 5 one key's events weigh at most `5` on the counted branch and `3` on the call's.

At every depth `keyBridge_le` bounds one key's events by `3` per branch (`PinDeepGeneric.lean`). -/
def pinDeepBridgeBound (state finalizedState : BeaconState preset fork) : ℕ :=
  8 * ∑ i ∈ pinBridgeEnvelope state finalizedState, pinBridgeExposure state finalizedState i

/-- The rise of keys that the branches fund outside the kept rise, at depth `d`.

Each branch crosses at most `d - 1` ends, and each end is charged.

Past the fixed epochs a funded key is no riser, so its rise is a processed deposit.

Early ends can fund a deep key not yet activated by their fixed epoch (pq-orbit-swarm task 350).

The kept rise covers only risers, so that key's deposit is charged here too.

Those are at most `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` per end, besides the split's carry.

Each of at most `MAX_PENDING_DEPOSITS_PER_EPOCH` funded keys can also round up by the upward band.

They are charged at the largest rise coefficients, 3 on the call's branch and 6 on the counted one.

`pinDeepAllowance` charges the split's carry on its own, through the carry at the finalized state.

It stays separate until a joint form with `keptRise`'s deposit term lands (task 324). -/
def pinDepartedRise (config : Config) (preset : Preset) (depth : ℕ) : ℕ :=
  (3 + 6) * (config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand) *
    (depth - 1)

/-- From PQ past depth 4, the call's allowance for its balance drift since the split.

It has the shape of `pinCallAllowance`, with the deep weights `pinDeepWeightedEnds` on its parts.

It adds the bridge's exposure, the cohort's caps at 11 and the separator.

The cohort's 11 is its uplift bound at every depth (`PinDeepGeneric.uplift_le`).

It adds the idle falls of keys with a partial due, at 7 and 5 per end: due amounts, and bands.

Each charged end adds the downward band and one increment per key.

The call's branch ends at the call, so it charges at most `d - 2` ends; the counted one `d - 1`.

The cohort may be charged twice, in `11 * pinCohort` and in these idle falls.

Both charges are needed until task 496's queue invariant, so neither is dropped without proof.

It adds the rise of keys funded past the fixed epochs, `pinDepartedRise`.

It adds the counted branch's repricing of its bookings: five times the falls of each of its ends.

A booked key that joined after the split can be pending at an end, where only its due bounds it.

That repricing is five times the due keys' caps, `5 * pinDueCaps`.

`pinDueMember` is enough there: the repricing applies only outside the cohort.

A key idle at the end of `fin`'s own epoch can be paid before `fin`.

Its fall there weighs `12 + 5`, `pinFinIdleFalls`.

It adds the deposit carry at the finalized state, at the largest rise coefficients `3 + 6`.

It bounds the carry at the split together with the slack of `pinDepartedRise`.

It adds the consolidations that land before the call's epoch end, `pinConsolidationInflow`.

Their coefficient `3 + 6` is A's and B's rise maxima at one end (`PinDeepGeneric.riseShared_le`).

Each charged entry's target can also round up by one upward band, at the same `3 + 6`.

The outer `max` keeps the call's own quorum reserve. -/
def pinDeepAllowance (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    ℕ :=
  max (quorumReserve config state ancestor)
      (pinDeepWeightedEnds (pinCallParts config state finalizedState)
        (pinDepth state finalizedState)) +
    pinDeepBridgeBound state finalizedState + 11 * pinCohort state finalizedState +
    7 * (pinDueAmounts state finalizedState +
      (pinDepth state finalizedState - 2) *
        (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        pinDueCount state finalizedState) +
    5 * (pinDueAmounts state finalizedState +
      (pinDepth state finalizedState - 1) *
        (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        pinDueCount state finalizedState) +
    5 * pinDueCaps state finalizedState + pinSeparatorTerm state finalizedState +
    pinDepartedRise config preset (pinDepth state finalizedState) +
    5 * (pinDepth state finalizedState - 1) * (pinCallParts config state finalizedState).falls +
    (3 + 6) * pinDepositCarry finalizedState +
    pinConsolidationInflow (3 + 6) state finalizedState +
    (3 + 6) * preset.upwardBand * pinInflowEntryCount state finalizedState +
    (12 + 5) * pinFinIdleFalls state finalizedState

/-- The reserve of a call for a counting state that may be on another branch.

It bounds drift in the quorum inequality at the target's epoch or the next.

The proof covers `pectra ≤ fork < glamsterdam` under the pin's drift assumptions.

From PQ the core term is added, and the proof takes the core and balance laws as assumptions.

From PQ within depth 4 the named terms give way to the call's allowance, `pinCallAllowance`.

Past depth 4 and up to `pinDeepLimit` they give way to `pinDeepAllowance`. -/
def pinReserve (config : Config) (state ancestor finalizedState : BeaconState preset fork) : ℕ :=
  -- The branches can differ in both active stake and validator balances.
  --
  -- They differ only after their last shared state.
  --
  -- The reserve accounts for these differences without reading the other branch's state.
  --
  -- Within the partial window, the rise uses the kept branch even at equality in the gain test.
  --
  -- Past that window, the fall charges the call's effective balance.
  --
  -- That window is measured from the finalized state.
  --
  -- From PQ the core term charges the core updates of both branches.
  --
  -- From PQ within depth 4 the call's allowance replaces the named terms, which are pre-PQ.
  --
  -- Past depth 4 and up to `pinDeepLimit` the deep allowance replaces them.
  (if .pq ≤ fork ∧ pinDepth state finalizedState ≤ 4 then
      pinCallAllowance config state ancestor finalizedState
    else if .pq ≤ fork ∧ pinDepth state finalizedState ≤ pinDeepLimit preset then
      pinDeepAllowance config state ancestor finalizedState
    else (pinTerms config state ancestor finalizedState).total) +
    pinCoreReserve config state finalizedState

/-- Before PQ the pin reserve is the sum of its named terms. -/
theorem pinReserve_of_lt_pq (early : fork < .pq) (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      (pinTerms config state ancestor finalizedState).total := by
  have notPq : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ 4) :=
    fun both => Nat.not_le_of_lt early both.1
  have notDeep : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ pinDeepLimit preset) :=
    fun both => Nat.not_le_of_lt early both.1
  rw [pinReserve, ite_eq_right notPq, ite_eq_right notDeep, pinCoreReserve_of_lt_pq early,
    Nat.add_zero]

/-- From PQ within depth 4 the pin reserve is the call's allowance plus the core term. -/
theorem pinReserve_of_pq (pq : .pq ≤ fork) (config : Config)
    {state finalizedState : BeaconState preset fork} (shallow : pinDepth state finalizedState ≤ 4)
    (ancestor : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      pinCallAllowance config state ancestor finalizedState +
        pinCoreReserve config state finalizedState := by
  rw [pinReserve, ite_eq_left ⟨pq, shallow⟩]

/-- From PQ past depth 4 and up to `pinDeepLimit`, the pin reserve is the deep allowance and charge.
-/
theorem pinReserve_of_deep (pq : .pq ≤ fork) (config : Config)
    {state finalizedState : BeaconState preset fork} (deep : 4 < pinDepth state finalizedState)
    (guarded : pinDepth state finalizedState ≤ pinDeepLimit preset)
    (ancestor : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      pinDeepAllowance config state ancestor finalizedState +
        (pinDeepCoreCharge config preset (pinDepth state finalizedState)
            (pinCohort state finalizedState) (pinCarryExcess (config := config) finalizedState) +
          pinTurnover state pq) := by
  have shallow : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ 4) :=
    fun both => Nat.not_le_of_lt deep both.2
  rw [pinReserve, ite_eq_right shallow, ite_eq_left ⟨pq, guarded⟩]
  simp only [pinCoreReserve, pq, Nat.not_le_of_lt deep, guarded, ↓reduceDIte, ↓reduceIte]

/-- Before PQ, the pin reserve contains the sum of its named terms. -/
theorem pinTerms_total_le_pinReserve_of_lt_pq (early : fork < .pq) (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).total ≤
      pinReserve config state ancestor finalizedState :=
  (pinReserve_of_lt_pq early config state ancestor finalizedState).ge

/-- The pin reserve contains the quorum reserve. -/
theorem quorumReserve_le_pinReserve (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    quorumReserve config state ancestor ≤ pinReserve config state ancestor finalizedState := by
  rw [pinReserve]
  refine Nat.le_trans ?_ (Nat.le_add_right _ (pinCoreReserve config state finalizedState))
  split
  · unfold pinCallAllowance
    have := Nat.le_max_left (quorumReserve config state ancestor)
      (pinWeightedEnds (pinCallParts config state finalizedState) (pinDepth state finalizedState))
    omega
  · split
    · unfold pinDeepAllowance
      have := Nat.le_max_left (quorumReserve config state ancestor)
        (pinDeepWeightedEnds (pinCallParts config state finalizedState)
          (pinDepth state finalizedState))
      omega
    · unfold PinTerms.total pinTerms
      dsimp only
      exact Nat.le_add_right _ _

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

/-- An honest voter set of a call keeps its stake in each counting state, up to the quorum reserve.
-/
def QuorumDriftWithin (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ u ∈ J, ∀ n (head : Root) (pulled anc : BeaconState preset fork) (target : Checkpoint),
    (e.world n).time ≤ last →
    -- The call reads the pulled-up head state and the current target of an honest store.
    ((e.world n).state u).getPulledUpHeadState config head = .ok pulled →
    ((e.world n).state u).getCurrentTarget config head = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    ∀ w ∈ J, ∀ k (root : Root) (rootState state : BeaconState preset fork),
    (e.world k).time ≤ last → ((e.world k).state w).blockStates[root]? = some rootState →
    -- The counting state belongs to an honest store whose chain reads that target.
    ((e.world k).state w).getCheckpointBlock root target.epoch = .ok target.root →
    -- It is the state of that chain's block or a later slot of it.
    --
    -- Its epoch is the target's epoch or the next.
    (state = rootState ∨ ∃ slot, processSlots config checks rootState slot = .ok state) →
    target.epoch ≤ getCurrentEpoch state →
    (getCurrentEpoch state).toNat ≤ target.epoch.toNat + 1 → getCurrentEpoch state ≤ horizon →
    ∀ (voters : Finset ValidatorIndex) (total pulledTotal : Gwei),
    (∀ v ∈ voters, v ∈ (justificationVoters pulled (getCurrentEpoch pulled)).toFinset ∧ (slashedFlagAt state v.toNat).getD false = false) →
    (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) = .ok total →
    (if pq : .pq ≤ fork then getTotalCoreBalance pulled pq else getTotalActiveBalance pulled) = .ok pulledTotal →
    -- Then the stake of unslashed active voters of the call drifts by at most the call's reserve.
    2 * total.toNat + 3 * stake (fun v => balanceAt pulled v.toNat) voters ≤
        2 * pulledTotal.toNat + 3 * stake (fun v => balanceAt state v.toNat) voters +
          quorumReserve config pulled anc ∨
      -- The reserve reads the call's block at the target root.
      --
      -- So two honest stores may collide instead.
      HonestCollision (e := e) last

end EthLib.Consensus.Models.Network
