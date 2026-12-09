module

public import EthLib.Consensus.Proofs.DirectSafety.BalanceSources
public import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
public import EthLib.Consensus.Proofs.DirectSafety.Identity
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.DepositCarry
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.ActivationReserve
public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.DirectSafety.Provenance
import EthLib.Consensus.Proofs.Transition.UpgradePq
import Batteries.Data.UInt

/-!
# Source bounds over a selected execution interval

The replay below executes the concrete transition passes and records their inputs and results.

It records positive changes per validator, so transfers cannot cancel losses or gains elsewhere.

No caller supplies the amount of a source or an accounting cap.

The source bounds retain the initial queues, scores and balances needed by arbitrary intervals.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

inductive BalanceSource where
  | rewards | penalties | inactivity | slashings | deposits | consolidations
  | withdrawals | sync | excess | crossing
  /-- From PQ, the rewards of the reserve, charged to the reserve issuance. -/
  | reserve
  deriving DecidableEq

structure BalanceEvent (preset : Preset) where
  source : BalanceSource
  before : ForkedBeaconState preset
  after : ForkedBeaconState preset
  creditLimit : Nat
  debitLimit : Nat

def BalanceEvent.credits (event : BalanceEvent preset) : Nat :=
  ∑ i ∈ Finset.range event.after.state.balances.data.size,
    (actualBalanceAt event.after i - actualBalanceAt event.before i)

def BalanceEvent.debits (event : BalanceEvent preset) : Nat :=
  ∑ i ∈ Finset.range event.before.state.balances.data.size,
    (actualBalanceAt event.before i - actualBalanceAt event.after i)

abbrev BalanceReplay (preset : Preset) (fork : Fork) :=
  BeaconState preset fork × List (BalanceEvent preset)

/-- Replay a pass and charge its protocol-computed limits, not its observed balance difference. -/
def recordBalance {fork : Fork} (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (pre : BalanceReplay preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  let (credit, debit) ← limits pre.1
  let post ← action pre.1
  return (post, pre.2 ++ [⟨source, ⟨fork, pre.1⟩, ⟨fork, post⟩, credit, debit⟩])

def carryBalance {fork : Fork}
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (pre : BalanceReplay preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  return (← action pre.1, pre.2)

/-- Separate the reward and penalty updates even when the concrete pass interleaves them. -/
def replayDeltas {fork : Fork} (penaltySource : BalanceSource)
    (deltas : Array Gwei × Array Gwei) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  (List.range pre.1.validators.data.size).foldlM (fun pre i => do
    let index ← liftAccessor (liftArith (Uint64.ofNatChecked i))
    let reward := deltas.1.getD i 0
    let penalty := deltas.2.getD i 0
    let pre ← recordBalance .rewards (fun _ => pure (reward.toNat, 0))
      (fun s => liftAccessor (increaseBalance s index reward)) pre
    recordBalance penaltySource (fun _ => pure (0, penalty.toNat))
      (fun s => liftAccessor (decreaseBalance s index penalty)) pre) pre

def replayRewards {fork : Fork} (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) := do
  if getCurrentEpoch pre.1 = GENESIS_EPOCH then return pre
  let ordinary ← rewardPasses config pre.1
  let inactivity ← getInactivityPenaltyDeltas config pre.1
  if .altair ≤ fork then
    let pre ← ordinary.foldlM (fun pre deltas => replayDeltas .penalties deltas pre) pre
    replayDeltas .inactivity inactivity pre
  else
    -- Phase 0 combines arrays first; splitting their saturating debits has the same endpoint.
    let rewards ← (List.range pre.1.validators.data.size).mapM fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun p => (p.1.getD i 0).toNat).sum)))
    let pre ← replayDeltas .penalties (rewards.toArray, #[]) pre
    let pre ← ordinary.foldlM (fun pre p => replayDeltas .penalties (#[], p.2) pre) pre
    replayDeltas .inactivity (#[], inactivity.2) pre

/-- One stage of the epoch replay, over the stages that run before the payments. -/
def epochReplayAction {fork : Fork} (stage : EpochStage) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  match stage with
  -- Justification and inactivity change no balance and record nothing.
  | .justification => carryBalance processJustificationAndFinalization pre
  | .inactivity =>
    if altair : .altair ≤ fork then carryBalance (processInactivityUpdates config · altair) pre
    else pure pre
  -- The rewards record their protocol-computed limit.
  | .rewards => replayRewards (config := config) pre
  -- From PQ the reserve rewards record the reserve issuance, which is zero before PQ.
  | .reserveRewards =>
    if pq : .pq ≤ fork then
      recordBalance .reserve (fun s => pure (preset.reserveIssuanceAt config s, 0))
        (processReserveRewards config · pq) pre
    else pure pre
  -- Registry updates change no balance and record nothing.
  | .registry => carryBalance (processRegistryUpdates config) pre
  -- The slashings record their protocol-computed limit.
  | .slashings =>
    recordBalance .slashings (fun s => return (0, ← delayedSlashingLimit s)) processSlashings pre
  -- The eth1 reset changes no balance and records nothing.
  | .eth1Reset =>
    if before : fork < .hegota then carryBalance (processEth1DataReset before) pre else pure pre
  -- Pending deposits and pending consolidations record their consumed amounts.
  | .pendingDeposits =>
    if electra : .pectra ≤ fork then do
      let deposited ← processPendingDepositsAtFork config checks pre.1 electra
      return (deposited, pre.2 ++ [⟨.deposits, ⟨fork, pre.1⟩, ⟨fork, deposited⟩,
        consumedDeposits pre.1 deposited electra, 0⟩])
    else pure pre
  | .pendingConsolidations =>
    if electra : .pectra ≤ fork then do
      let consolidated ← processPendingConsolidations pre.1 electra
      let moved := consumedConsolidations pre.1 consolidated electra
      return (consolidated, pre.2 ++
        [⟨.consolidations, ⟨fork, pre.1⟩, ⟨fork, consolidated⟩, moved, moved⟩])
    else pure pre
  -- From PQ the seat pass keeps every balance, so it records nothing.
  | .seats => carryBalance (EpochStage.action config checks .seats) pre
  -- A stage that is absent at the fork, or that runs after the payments, leaves the pair unchanged.
  | _ => pure pre

/-- The replay ends after the last balance-changing epoch pass, before effective-balance updates.

It runs the stages before the payments, in the order of the epoch schedule. -/
@[no_expose] def epochBalanceReplay {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (BalanceReplay preset fork) :=
  EpochTrace.run (epochReplayAction (config := config) (checks := checks))
    EpochStage.prefixStages (s, [])

/-- The whistleblower and penalty limits of a slashing of some indices, read at its input state.

Every index must name a validator.

Only the validators slashable at the current epoch count, since a slashing skips the others. -/
def slashingLimits {fork : Fork} (indices : List ValidatorIndex) (s : BeaconState preset fork) :
    Except TransitionError (Nat × Nat) := do
  let validators ← liftAccessor (indices.mapM (getValidator s))
  let slashable := validators.filter fun v => isSlashableValidator v (getCurrentEpoch s)
  let p := EthLib.Consensus.parameters preset fork
  return ((slashable.map fun v => v.effectiveBalance.toNat /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat).sum,
    (slashable.map fun v => v.effectiveBalance.toNat / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat).sum)

/-- The credit and debit limits of a sync aggregate, read at its input state.

Each seat credits its member's reward and the proposer's share, or debits the member's reward.
-/
def syncAggregateLimits {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (Nat × Nat) := do
  let reward ← syncParticipantReward s
  let proposer ← syncProposerReward reward
  return (preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat),
    preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat)

/-- Pre-Gloas block replay, with limits read at the actual site of each operation. -/
def blockBalanceReplay {fork : Fork} (early : fork < .glamsterdam)
    (engine : ExecutionEngine preset fork) (s : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  let before := Nat.lt_trans early (by decide : Fork.glamsterdam < .hegota)
  let pre ← carryBalance (processBlockHeader · block) (s, [])
  let pre ← if bellatrix : .bellatrix ≤ fork then
      recordBalance .withdrawals (fun s => do
        if capella : .shapella ≤ fork then
          return (0, ((← getExpectedWithdrawals s capella).withdrawals.toList.map
            fun w => w.amount.toNat).sum)
        else return (0, 0))
        (processBlockExecution config checks engine · block.body bellatrix) pre
    else pure pre
  let pre ← carryBalance (processRandao config checks · block.body) pre
  let pre ← carryBalance (processEth1Data before · block.body) pre
  let expected ← expectedDepositCount pre.1 before
  let deposits := (block.body.deposits before).data
  ensure (deposits.size = expected) (.wrongDepositCount deposits.size expected)
  let pre ← block.body.proposerSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre) pre
  let pre ← block.body.attesterSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre) pre
  let pre ← block.body.attestations.data.toList.foldlM (fun pre att =>
    recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre) pre
  let pre ← (block.body.deposits before).data.toList.foldlM (fun pre dep =>
    recordBalance .deposits (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
      (processDeposit config checks before · dep) pre) pre
  let pre ← carryBalance (fun s =>
    (block.body.voluntaryExits (Nat.lt_trans early (by decide))).data.foldlM
      (processVoluntaryExit config checks) s) pre
  let pre ← carryBalance (processBlsToExecutionChanges config checks · block.body) pre
  let pre ← if electra : .pectra ≤ fork then do
      let requests := block.body.executionRequests ⟨electra, early⟩
      let pre ← carryBalance (fun s => requests.deposits.data.foldlM
        (processDepositRequest · electra ·) s) pre
      let pre ← carryBalance (fun s => requests.withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) s) pre
      requests.consolidations.data.toList.foldlM (fun pre request =>
        recordBalance .excess (fun s => pure (0,
          match findValidatorByPubkey s request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · electra request) pre) pre
    else pure pre
  if during : .altair ≤ fork ∧ fork < .pq then
    recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · during (block.body.syncAggregate during)) pre
  else pure pre

/-- From Gloas: the replay of the payload of the parent, with one event per consolidation request.
-/
def parentBalanceReplay {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) (pre : BalanceReplay preset fork) :
    Except TransitionError (BalanceReplay preset fork) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  let parented ← processParentExecutionPayload config checks pre.1 gloas body
  let requests := body.parentExecutionRequests gloas
  let parentBid := pre.1.latestExecutionPayloadBid gloas
  let parentSlot := pre.1.latestBlockHeader.slot
  -- An empty parent leaves the state as it is.
  if (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ parentBid.blockHash then
    return (parented, pre.2)
  -- The payment of the builder, then the deposit and withdrawal requests, record nothing.
  let pre ← carryBalance (fun s => do
    let s ← settleParentPayment s gloas
    let s ← requests.deposits.data.toList.foldlM (processDepositRequest · electra ·) s
    requests.withdrawals.data.toList.foldlM (processWithdrawalRequest config · electra ·) s) pre
  -- Each consolidation request records the balance above the floor of its source.
  let pre ← requests.consolidations.data.toList.foldlM (fun pre request =>
    recordBalance .excess (fun s => pure (0,
      match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
      (processConsolidationRequest config · electra request) pre) pre
  -- The requests of builders and the record of the payload change no balance.
  carryBalance (fun s => do
    let s ← (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) s
    let s ← (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) s
    let s ← if pq : .pq ≤ fork then do
        let s ← (requests.validatorPreregistrations pq).data.foldlM
          (processValidatorPreregistrationRequest · pq ·) s
        (requests.voluntaryExits pq).data.foldlM (processVoluntaryExitRequest config · pq ·) s
      else processParentPqRegistrations s requests
    let bits ← liftAccessor
      (writeCircular (s.executionPayloadAvailability gloas).bits parentSlot true)
    return { s with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => parentBid.blockHash }) pre

/-- From Gloas: the limits of the withdrawals of a block, read at their input state.

They debit at most the expected withdrawals of validators, and only after a full parent.

A withdrawal to a builder debits the registry of builders, not the balances.
-/
def gloasWithdrawalLimits {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (s : BeaconState preset fork) : Except TransitionError (Nat × Nat) := do
  if isParentBlockFull s gloas then
    let expected ← getExpectedWithdrawals s (Nat.le_trans (by decide) gloas)
    return (0, ((expected.withdrawals.toList.filter fun w => !isBuilderIndex w.validatorIndex).map
      fun w => w.amount.toNat).sum)
  else return (0, 0)

/-- Block replay from Gloas, with limits read at the input of each recorded stage.

The payload of the parent runs first, with one event for each of its consolidation requests.

The withdrawals and the bid form one stage, whose withdrawals run only after a full parent.

The vote on the deposit contract runs only before Heze.

The operations follow the Gloas list.
-/
def gloasBlockBalanceReplay {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (engine : ExecutionEngine preset fork) (s : BeaconState preset fork)
    (block : BeaconBlock preset fork) : Except TransitionError (BalanceReplay preset fork) := do
  -- The payload of the parent records one event for each of its consolidation requests.
  let pre ← parentBalanceReplay (config := config) (checks := checks) gloas block.body (s, [])
  let pre ← carryBalance (processBlockHeader · block) pre
  -- The withdrawals debit at most the expected withdrawals of validators, after a full parent.
  let pre ← recordBalance .withdrawals (gloasWithdrawalLimits gloas)
      (processBlockExecution config checks engine · block.body (Nat.le_trans (by decide) gloas))
      pre
  let pre ← carryBalance (processRandao config checks · block.body) pre
  -- The vote on the deposit contract runs only before Heze, which drops it.
  let pre ← (if early : fork < .hegota then carryBalance (processEth1Data early · block.body) pre
    else pure pre)
  let pre ← block.body.proposerSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre) pre
  let pre ← block.body.attesterSlashings.data.toList.foldlM (fun pre sl =>
    recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre) pre
  let pre ← block.body.attestations.data.toList.foldlM (fun pre att =>
    recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre) pre
  -- From PQ the block holds no voluntary exit, credential change or payload attestation.
  --
  -- From PQ the block holds no sync aggregate either.
  if before : fork < .pq then
    let pre ← carryBalance (fun s => (block.body.voluntaryExits before).data.foldlM
      (processVoluntaryExit config checks) s) pre
    let pre ← carryBalance (processBlsToExecutionChanges config checks · block.body) pre
    let pre ← carryBalance (fun s => (block.body.payloadAttestations ⟨gloas, before⟩).data.foldlM
      (processPayloadAttestation config checks · gloas ·) s) pre
    have during : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) gloas, before⟩
    recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · during (block.body.syncAggregate during)) pre
  else pure pre

private theorem replay_fold_result {α : Type} {fork : Fork}
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (replay : BalanceReplay preset fork → α → Except TransitionError (BalanceReplay preset fork))
    (step : ∀ s x t, action s x = .ok t → ∀ events,
      ∃ recorded, replay (s, events) x = .ok (t, recorded))
    (items : List α) (s t : BeaconState preset fork)
    (ok : items.foldlM action s = .ok t) (events : List (BalanceEvent preset)) :
    ∃ recorded, items.foldlM replay (s, events) = .ok (t, recorded) := by
  induction items generalizing s events with
  | nil =>
    cases ok
    exact ⟨events, rfl⟩
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨middle, first, rest⟩ := ok
    obtain ⟨recorded, replayed⟩ := step s x middle first events
    obtain ⟨final, replayedRest⟩ := ih middle rest recorded
    exact ⟨final, (middle, recorded), replayed, replayedRest⟩

private theorem replayDeltas_result {fork : Fork} (s t : BeaconState preset fork)
    (source : BalanceSource) (deltas : Array Gwei × Array Gwei)
    (ok : applyAllDeltas s deltas = .ok t) (events : List (BalanceEvent preset)) :
    ∃ recorded, replayDeltas source deltas (s, events) = .ok (t, recorded) := by
  unfold replayDeltas applyAllDeltas at *
  apply replay_fold_result _ _ ?_ _ s t ok events
  intro state i after step previous
  simp only [applyDeltas, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨index, indexOk, raised, raisedOk, loweredOk⟩ := step
  have indexLift := liftAccessor_ok.mpr indexOk
  have raisedLift := liftAccessor_ok.mpr raisedOk
  have loweredLift := liftAccessor_ok.mpr loweredOk
  simp only [recordBalance, indexLift, raisedLift, loweredLift,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

private theorem replayRewards_altair {fork : Fork} (altair : .altair ≤ fork)
    (s t : BeaconState preset fork) (events : List (BalanceEvent preset))
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∃ recorded, replayRewards (config := config) (s, events) = .ok (t, recorded) := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at ok
    subst t
    exact ⟨events, by simp only [replayRewards, genesis, ↓reduceIte]; rfl⟩
  · simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
      bind_ok_iff, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
      bind_pure] at ok
    obtain ⟨ordinary, ordinaryOk, inactivity, inactivityOk, middle, ordinaryApplied,
      inactivityApplied⟩ := ok
    obtain ⟨recorded, ordinaryReplay⟩ := replay_fold_result applyAllDeltas
      (fun pre deltas => replayDeltas .penalties deltas pre)
      (fun s deltas t ok events => replayDeltas_result s t .penalties deltas ok events)
      ordinary s middle ordinaryApplied events
    obtain ⟨final, inactivityReplay⟩ :=
      replayDeltas_result middle t .inactivity inactivity inactivityApplied recorded
    refine ⟨final, ?_⟩
    simp only [replayRewards, rewardPasses, genesis, altair, ↓reduceIte, ↓reduceDIte,
      ordinaryOk, inactivityOk, ordinaryReplay, inactivityReplay,
      bind, Except.bind]

private theorem replay_distinct_exists {α σ ε : Type} {step : σ → α → Except ε σ}
    (key : α → Nat) (Ready : σ → α → Prop)
    (advance : ∀ last x, Ready last x → ∃ next, step last x = .ok next ∧
      ∀ y, key y ≠ key x → Ready last y → Ready next y) :
    ∀ (xs : List α) (start : σ), (xs.map key).Nodup → (∀ x ∈ xs, Ready start x) →
      ∃ out, xs.foldlM step start = .ok out
  | [], start, _, _ => ⟨start, rfl⟩
  | x :: rest, start, distinct, ready => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨next, stepped, keeps⟩ := advance start x (ready x List.mem_cons_self)
    obtain ⟨out, folded⟩ := replay_distinct_exists key Ready advance rest next distinct.2
      fun y member => keeps y (fun same => distinct.1 (same ▸ List.mem_map_of_mem member))
        (ready y (List.mem_cons_of_mem _ member))
    exact ⟨out, by rw [List.foldlM_cons, stepped]; exact folded⟩

private theorem replay_apply_exists {fork : Fork} (s : BeaconState preset fork)
    (rewards penalties : Array Gwei)
    (ready : ∀ i, i < s.validators.data.size → i < 2 ^ 64 ∧
      ∃ balance, s.balances.data[i]? = some balance ∧
        balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64) :
    ∃ t, applyAllDeltas s (rewards, penalties) = .ok t := by
  unfold applyAllDeltas
  refine replay_distinct_exists id (fun (last : BeaconState preset fork) i =>
      ∃ inside : i < last.balances.data.size, i < 2 ^ 64 ∧
        last.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64)
    (fun last i ⟨inside, lt, fit⟩ => ?_) _ s (by simpa using List.nodup_range) ?_
  · intro i member
    obtain ⟨small, balance, found, fits⟩ := ready i (List.mem_range.mp member)
    obtain ⟨inside, same⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨inside, small, by simpa [same] using fits⟩
  · refine ⟨_, applyDeltas_eq_ok_iff.mpr ⟨lt, inside, fit, rfl⟩,
      fun j other ⟨insideJ, ltJ, fitJ⟩ => ?_⟩
    have ne : i ≠ j := fun same => other same.symm
    exact ⟨by simpa [BeaconState.putBalance] using insideJ, ltJ,
      by simpa [BeaconState.putBalance, Array.getElem_set, ne] using fitJ⟩

private theorem replay_indices_small {fork : Fork} {s t : BeaconState preset fork}
    {deltas : Array Gwei × Array Gwei} (ok : applyAllDeltas s deltas = .ok t)
    {i : Nat} (inside : i < s.validators.data.size) : i < 2 ^ 64 := by
  have all := foldlM_forall_of_ok (P := fun j => j < 2 ^ 64)
    (fun _ _ _ step => (applyDeltas_eq_ok_iff.mp step).1) _ _ _ ok
  exact all i (List.mem_range.mpr inside)

private theorem replay_penalties_exists {fork : Fork} (s : BeaconState preset fork)
    (penalties : List (Array Gwei))
    (ready : ∀ i, i < s.validators.data.size → i < 2 ^ 64 ∧
      ∃ balance, s.balances.data[i]? = some balance) :
    ∃ t, (penalties.map fun p => (#[], p)).foldlM applyAllDeltas s = .ok t := by
  induction penalties generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons p ps ih =>
    obtain ⟨middle, applied⟩ := replay_apply_exists s #[] p (fun i inside => by
      obtain ⟨small, balance, found⟩ := ready i inside
      exact ⟨small, balance, found, by simpa using balance.toNat_lt_size⟩)
    have sizes := sameSizes_applyAllDeltas applied
    obtain ⟨t, rest⟩ := ih middle (fun i inside => by
      rw [sizes.1] at inside
      obtain ⟨balance, _, _, found⟩ := (applyAllDeltas_balances applied i).1 inside
      exact ⟨(ready i inside).1, _, found⟩)
    exact ⟨t, by simpa only [List.map_cons, List.foldlM_cons, applied, bind, Except.bind]
      using rest⟩

/-- The instrumented reward pass has the same endpoint as the real reward pass. -/
private theorem replayRewards_result {fork : Fork} (s t : BeaconState preset fork)
    (events : List (BalanceEvent preset))
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∃ recorded, replayRewards (config := config) (s, events) = .ok (t, recorded) := by
  by_cases altair : .altair ≤ fork
  · exact replayRewards_altair altair s t events ok
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · simp only [processRewardsAndPenalties, genesis, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at ok
    subst t
    exact ⟨events, by simp only [replayRewards, genesis, ↓reduceIte]; rfl⟩
  simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at ok
  obtain ⟨⟨rewards, penalties⟩, computed, applied⟩ := ok
  obtain ⟨source, target, head, inclusion, inactivity, sourceOk, targetOk, headOk,
    inclusionOk, inactivityOk, sums⟩ := getAttestationDeltas_getD _ computed
  let ordinary := [source, target, head, inclusion]
  let amounts := (List.range s.validators.data.size).map fun i => rewards.getD i 0
  have amountsOk : (List.range s.validators.data.size).mapM (fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun p => (p.1.getD i 0).toNat).sum)))) = .ok amounts := by
    apply mapM_eq_ok_iff.mpr
    refine ⟨by simp [amounts], fun i inside => ?_⟩
    simp only [List.length_range] at inside
    have sum := (sums i inside).1
    have value : ((ordinary.map fun p => (p.1.getD i 0).toNat).sum) =
        (rewards.getD i 0).toNat := by simpa [ordinary, Nat.add_assoc] using sum.symm
    simp only [amounts, List.getElem_map, List.getElem_range, value]
    rw [Uint64.ofNatChecked_ok_iff.mpr ⟨(rewards.getD i 0).toNat_lt_size, rfl⟩]
    rfl
  have amountAt (i : Nat) (inside : i < s.validators.data.size) :
      amounts.toArray.getD i 0 = rewards.getD i 0 := by
    simp [amounts, Array.getD, inside]
  obtain ⟨raised, raisedOk⟩ := replay_apply_exists s amounts.toArray #[] (fun i inside => by
    obtain ⟨balance, found, fits, _⟩ := (applyAllDeltas_balances applied i).1 inside
    exact ⟨replay_indices_small applied inside, balance, found, by rwa [amountAt i inside]⟩)
  let ps := [source.2, target.2, head.2, inclusion.2, inactivity.2]
  obtain ⟨final, loweredOk⟩ := replay_penalties_exists raised ps (fun i inside => by
    have original : i < s.validators.data.size :=
      (sameSizes_applyAllDeltas raisedOk).1 ▸ inside
    obtain ⟨balance, _, _, found⟩ := (applyAllDeltas_balances raisedOk i).1 original
    exact ⟨replay_indices_small applied original, _, found⟩)
  have inclusionZero (i : Nat) : inclusion.2.getD i 0 = 0 := by
    unfold getInclusionDelayDeltas at inclusionOk
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at inclusionOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := inclusionOk
    exact replicate_getD_zero _ _
  have endpoint : final = t := by
    have finalFrame : final = {s with balances := final.balances} := by
      have kept := foldlM_ok_invariant
        (fun next : BeaconState preset fork => next = {s with balances := next.balances})
        (fun _ _ _ previous step => by rw [applyAllDeltas_frame step, previous])
        (applyAllDeltas_frame raisedOk) loweredOk
      exact kept
    have balances : final.balances = t.balances := by
      suffices data : final.balances.data = t.balances.data by
        have ext (a b : Balances preset fork) (h : a.data = b.data) : a = b := by
          cases a
          cases b
          cases h
          rfl
        exact ext _ _ data
      apply Array.ext_getElem?
      intro i
      by_cases inside : i < s.validators.data.size
      · obtain ⟨balance, found, fits, result⟩ := (applyAllDeltas_balances applied i).1 inside
        obtain ⟨balance', found', fits', result'⟩ :=
          (applyAllDeltas_balances raisedOk i).1 inside
        have same : balance' = balance := Option.some.inj (found'.symm.trans found)
        subst balance'
        have lowered := (foldlM_applyAllDeltas_balances loweredOk i).1
          (by rwa [(sameSizes_applyAllDeltas raisedOk).1])
        rw [lowered, result', result]
        simp only [Option.map_some, Option.some.injEq]
        apply UInt64.toNat_inj.mp
        have empty : (#[] : Array Gwei).getD i 0 = 0 := by simp
        simp only [ps, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          empty, UInt64.add_zero, Uint64.toNat_saturatingSub, UInt64.toNat_zero,
          Nat.sub_zero, amountAt i inside, inclusionZero]
        rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.sub_add_eq]
        rw [(sums i inside).2]
        simp only [Nat.add_assoc]
      · rw [(applyAllDeltas_balances applied i).2 (by omega)]
        rw [(foldlM_applyAllDeltas_balances loweredOk i).2.2
          (by rw [(sameSizes_applyAllDeltas raisedOk).1]; omega)]
        exact (applyAllDeltas_balances raisedOk i).2 (by omega)
    rw [finalFrame, applyAllDeltas_frame applied, balances]
  subst final
  have folded : ((amounts.toArray, #[]) :: ps.map (fun p => (#[], p))).foldlM
      applyAllDeltas s = .ok t := by
    simpa only [List.foldlM_cons, raisedOk, bind, Except.bind] using loweredOk
  -- The final inactivity pass has the same state action, but a different event label.
  simp only [ps, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
    bind_pure, bind_ok_iff] at folded
  obtain ⟨r, rOk, a, aOk, b, bOk, c, cOk, d, dOk, lastOk⟩ := folded
  obtain ⟨er, erOk⟩ := replayDeltas_result s r .penalties _ rOk events
  obtain ⟨ea, eaOk⟩ := replayDeltas_result r a .penalties _ aOk er
  obtain ⟨eb, ebOk⟩ := replayDeltas_result a b .penalties _ bOk ea
  obtain ⟨ec, ecOk⟩ := replayDeltas_result b c .penalties _ cOk eb
  obtain ⟨ed, edOk⟩ := replayDeltas_result c d .penalties _ dOk ec
  obtain ⟨et, etOk⟩ := replayDeltas_result d t .inactivity _ lastOk ed
  refine ⟨et, ?_⟩
  simp only [replayRewards, rewardPasses, genesis, altair, ↓reduceIte, ↓reduceDIte,
    sourceOk, targetOk, headOk, inclusionOk, inactivityOk, bind, Except.bind, pure, Except.pure]
  change (do
    let rs ← (List.range s.validators.data.size).mapM (fun i =>
      liftAccessor (liftArith (Uint64.ofNatChecked
        ((ordinary.map fun (p : Array Gwei × Array Gwei) => (p.1.getD i 0).toNat).sum))))
    let pre ← replayDeltas .penalties (rs.toArray, #[]) (s, events)
    let pre ← ordinary.foldlM
      (fun pre (p : Array Gwei × Array Gwei) => replayDeltas .penalties (#[], p.2) pre) pre
    replayDeltas .inactivity (#[], inactivity.2) pre) = .ok (t, et)
  simp only [amountsOk, erOk, ordinary, List.foldlM_cons, List.foldlM_nil,
    eaOk, ebOk, ecOk, edOk, etOk, bind, Except.bind, pure, Except.pure]

private theorem carryBalance_result {fork : Fork} {s t : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    (ok : action s = .ok t) (events : List (BalanceEvent preset)) :
    carryBalance action (s, events) = .ok (t, events) := by
  simp [carryBalance, ok]

private theorem recordBalance_result {fork : Fork} {s t : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    (ok : action s = .ok t) (bounded : ∃ limit, limits s = .ok limit)
    (source : BalanceSource) (events : List (BalanceEvent preset)) :
    ∃ recorded, recordBalance source limits action (s, events) = .ok (t, recorded) := by
  obtain ⟨⟨credit, debit⟩, computed⟩ := bounded
  refine ⟨events ++ [⟨source, ⟨fork, s⟩, ⟨fork, t⟩, credit, debit⟩], ?_⟩
  simp only [recordBalance, computed, ok, bind, Except.bind, pure, Except.pure]

/-- A fold of recorded stages ends at the state of the fold of their actions. -/
private theorem record_fold_state {α : Type} {fork : Fork} (source : BalanceSource)
    (limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (items : List α) (pre post : BalanceReplay preset fork)
    (ok : items.foldlM (fun pre x => recordBalance source (limits x) (action · x) pre) pre =
      .ok post) :
    items.foldlM action pre.1 = .ok post.1 := by
  induction items generalizing pre with
  | nil =>
    cases ok
    rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨middle, first, rest⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨_, -, after, acted, rfl⟩ := first
    exact ⟨after, acted, ih _ rest⟩

/-- From Gloas, a full parent settles the payment, runs its requests in order, then records it.

From PQ the preregistrations and voluntary exits follow the requests of builders.

Before PQ the PQ registrations follow them. -/
private theorem processParentExecutionPayload_full {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (full : ¬(body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (s.latestExecutionPayloadBid gloas).blockHash) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited dispatched bits,
      settleParentPayment s gloas = .ok settled ∧
      (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      ((body.parentExecutionRequests gloas).builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      (∀ pq : .pq ≤ fork, ∃ preregistered,
        ((body.parentExecutionRequests gloas).validatorPreregistrations pq).data.foldlM
          (processValidatorPreregistrationRequest · pq ·) exited = .ok preregistered ∧
        ((body.parentExecutionRequests gloas).voluntaryExits pq).data.foldlM
          (processVoluntaryExitRequest config · pq ·) preregistered = .ok dispatched) ∧
      (¬.pq ≤ fork →
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) =
          .ok dispatched) ∧
      writeCircular (dispatched.executionPayloadAvailability gloas).bits
        s.latestBlockHeader.slot true = .ok bits ∧
      t = { dispatched with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  rw [ite_eq_right full] at ok
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨_, -, -, -, applied⟩ := ok
  obtain ⟨settled, requested, bits, paid, ran, written, rfl⟩ :=
    applyParentExecutionPayload_writes applied
  unfold processParentRequests at ran
  simp only [bind_ok_iff] at ran
  obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidated, consolidationsOk,
    builderDeposited, buildersOk, exited, exitsOk, tail⟩ := ran
  simp only [← Array.foldlM_toList] at depositsOk withdrawalsOk consolidationsOk buildersOk exitsOk
  refine ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, requested, bits,
    paid, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, fun pq => ?_,
    fun before => ?_, written, rfl⟩
  · simp only [pq, ↓reduceDIte, bind_ok_iff] at tail
    obtain ⟨preregistered, preregisteredOk, exitedOk⟩ := tail
    exact ⟨preregistered, preregisteredOk, exitedOk⟩
  · simpa only [before, ↓reduceDIte] using tail

/-- From Gloas, the replay of a parent payload ends at the state after the real step. -/
theorem parentBalanceReplay_parent {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    processParentExecutionPayload config checks pre.1 gloas body = .ok post.1 := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  rw [parentedOk]
  dsimp only at ok
  split at ok
  · cases ok
    rfl
  -- A full parent: the stages are the pieces of the real step.
  rename_i full
  obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, dispatched, bits,
    settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, pqOk, hezeOk,
    bitsOk, rfl⟩ := processParentExecutionPayload_full parentedOk full
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, settledOk, depositsOk, withdrawalsOk, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq] at carriedOk
  subst carriedOk
  have folded := record_fold_state _ _ _ _ _ _ recordedOk
  rw [consolidationsOk, Except.ok.injEq] at folded
  have bitsLift := liftAccessor_ok.mpr bitsOk
  by_cases pq : .pq ≤ fork
  · obtain ⟨preregistered, preregisteredOk, exitedOk⟩ := pqOk pq
    simp only [carryBalance, ← folded, buildersOk, exitsOk, pq, ↓reduceDIte, preregisteredOk,
      exitedOk, bitsLift, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at last
    subst last
    rfl
  · simp only [carryBalance, ← folded, buildersOk, exitsOk, pq, ↓reduceDIte, hezeOk pq, bitsLift,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at last
    subst last
    rfl

/-- From Gloas, a parent payload that the step accepts has a replay from any recorded events. -/
theorem parentBalanceReplay_result {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (prior : List (BalanceEvent preset)) :
    ∃ events, parentBalanceReplay (config := config) (checks := checks) gloas body (s, prior) =
      .ok (t, events) := by
  by_cases full : ¬(body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (s.latestExecutionPayloadBid gloas).blockHash
  rotate_left
  · -- An empty parent keeps the state, and the replay records nothing.
    have empty := not_not.mp full
    have same : t = s := by
      unfold processParentExecutionPayload at ok
      simp only [empty, ne_eq, not_false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, -, rfl⟩ := ok
      rfl
    subst same
    refine ⟨prior, ?_⟩
    simp only [parentBalanceReplay, ok, bind, Except.bind, empty, ne_eq, not_false_eq_true,
      ↓reduceIte, pure, Except.pure]
  obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, dispatched, bits,
    settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, pqOk, hezeOk,
    bitsOk, tEq⟩ := processParentExecutionPayload_full ok full
  -- A full parent: each consolidation request records a limit that is always computed.
  obtain ⟨recorded, recordedOk⟩ := replay_fold_result
    (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·)
    (fun pre request => recordBalance .excess (fun s => pure (0,
      match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) request) pre)
    (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
    _ withdrawn consolidated consolidationsOk prior
  refine ⟨recorded, ?_⟩
  simp only [pure, Except.pure] at recordedOk
  have bitsLift := liftAccessor_ok.mpr bitsOk
  by_cases pq : .pq ≤ fork
  · obtain ⟨preregistered, preregisteredOk, exitedOk⟩ := pqOk pq
    simp only [parentBalanceReplay, ok, full, ↓reduceIte, carryBalance,
      settledOk, depositsOk, withdrawalsOk, recordedOk, buildersOk, exitsOk, pq, ↓reduceDIte,
      preregisteredOk, exitedOk, bitsLift, tEq, bind, Except.bind, pure, Except.pure]
  · simp only [parentBalanceReplay, ok, full, ↓reduceIte, carryBalance,
      settledOk, depositsOk, withdrawalsOk, recordedOk, buildersOk, exitsOk, pq, ↓reduceDIte,
      hezeOk pq, bitsLift, tEq, bind, Except.bind, pure, Except.pure]

/-- From Gloas, the replay of a parent payload adds only events of the excess source. -/
theorem parentBalanceReplay_sources {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    ∀ event ∈ post.2, event ∈ pre.2 ∨ event.source = .excess := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact fun event member => .inl member
  -- The carries keep the events, and each request records one event of the excess source.
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at carriedOk last
  obtain ⟨middle, -, rfl⟩ := carriedOk
  obtain ⟨_, -, rfl⟩ := last
  refine foldlM_ok_invariant (b := (middle, pre.2)) (b' := recorded)
    (fun p : BalanceReplay preset fork => ∀ event ∈ p.2, event ∈ pre.2 ∨ event.source = .excess)
    (fun _ request _ h step => ?_) (fun event member => .inl member) recordedOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, -, _, -, rfl⟩ := step
  intro event member
  rcases List.mem_append.mp member with old | added
  · exact h event old
  · simp only [List.mem_singleton] at added
    exact .inr (by rw [added])

private theorem delayedSlashingLimit_result {fork : Fork} {s t : BeaconState preset fork}
    (ok : processSlashings s = .ok t) : ∃ limit, delayedSlashingLimit s = .ok limit := by
  simp only [processSlashings, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨total, totalOk, sum, sumOk, scaled, scaledOk, _⟩ := ok
  simp only [delayedSlashingLimit, bind_ok_iff, liftAccessor_ok, totalOk, sumOk,
    Except.ok.injEq, pure, Except.pure]
  exact ⟨_, total, rfl, sum, rfl, rfl⟩

/-- The six stages of an epoch before the pending deposits, with two values that they compute.

These are the events of the replay of the rewards, and the limit of the slashings. -/
structure ReplayedPrefix (config : Config) (checks : SignatureChecks) {fork : Fork}
    (s reset : BeaconState preset fork) extends EpochPrefix config checks s reset where
  /-- The events of the replay of the rewards. -/
  recorded : List (BalanceEvent preset)
  /-- The limit of the slashings. -/
  limit : Nat
  replay : replayRewards (config := config) (scored, []) = .ok (rewarded, recorded)
  /-- The events after the reserve rewards: from PQ they add one reserve event. -/
  reserveRecorded : List (BalanceEvent preset)
  reserveReplay : epochReplayAction (config := config) (checks := checks) .reserveRewards
    (rewarded, recorded) = .ok (reserved, reserveRecorded)
  limitOk : delayedSlashingLimit registered = .ok limit

/-- The six stages of an epoch before the pending deposits replay their rewards and slashings. -/
theorem _root_.EthLib.Consensus.EpochPrefix.replayed {fork : Fork}
    {s reset : BeaconState preset fork} (epoch : EpochPrefix config checks s reset) :
    Nonempty (ReplayedPrefix config checks s reset) :=
  have ⟨recorded, replay⟩ := replayRewards_result _ _ [] epoch.rewardedOk
  have ⟨reserveRecorded, reserveReplay⟩ : ∃ reserveRecorded,
      epochReplayAction (config := config) (checks := checks) .reserveRewards
        (epoch.rewarded, recorded) = .ok (epoch.reserved, reserveRecorded) := by
    have edge := epoch.reservedOk
    simp only [EpochStage.Edge] at edge
    simp only [epochReplayAction]
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · exact recordBalance_result edge ⟨_, rfl⟩ .reserve _
    · rw [← edge]
      exact ⟨_, rfl⟩
  have ⟨limit, limitOk⟩ := delayedSlashingLimit_result epoch.slashedOk
  ⟨{ epoch with recorded, limit, replay, reserveRecorded, reserveReplay, limitOk }⟩

/-- The reserve stage of the replay adds only events of the reserve source. -/
theorem reserveReplay_events {fork : Fork} {pre post : BalanceReplay preset fork}
    (ok : epochReplayAction (config := config) (checks := checks) .reserveRewards pre =
      .ok post) :
    ∃ added, post.2 = pre.2 ++ added ∧ ∀ e ∈ added, e.source = .reserve := by
  simp only [epochReplayAction] at ok
  split at ok
  · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨_, rfl, by simp⟩
  · cases ok
    exact ⟨[], by simp, by simp⟩

/-- A successful replay is a trace of the replay over the stages before the payments. -/
theorem epochBalanceReplay_trace {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    EpochTrace (epochReplayAction (config := config) (checks := checks))
      EpochStage.prefixStages (s, []) post :=
  EpochTrace.run_ok_iff.mp ok
/-- Justification, inactivity, registry updates and the eth1 reset record nothing. -/
private theorem epochReplayAction_carried {fork : Fork} {k : EpochStage}
    (member : k ∈ [EpochStage.justification, .inactivity, .registry, .eth1Reset])
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks k s t)
    (events : List (BalanceEvent preset)) :
    epochReplayAction (config := config) (checks := checks) k (s, events) = .ok (t, events) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp only [EpochStage.Edge] at edge <;>
    simp only [epochReplayAction]
  case inl | inr.inr.inl => exact carryBalance_result edge events
  all_goals
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · exact carryBalance_result edge events
    · subst edge
      rfl

/-- Each stage before the payments has a replay step that reaches the same state. -/
private theorem epochReplayAction_of_action {fork : Fork} {k : EpochStage}
    (member : k ∈ EpochStage.prefixStages) {s t : BeaconState preset fork}
    (ok : EpochStage.action config checks k s = .ok t) (events : List (BalanceEvent preset)) :
    ∃ recorded, epochReplayAction (config := config) (checks := checks) k (s, events) =
      .ok (t, recorded) := by
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification | inactivity | registry | eth1Reset =>
    exact ⟨events, epochReplayAction_carried (by simp) edge events⟩
  case seats => exact ⟨events, carryBalance_result ok events⟩
  all_goals simp only [EpochStage.Edge] at edge
  all_goals simp only [epochReplayAction]
  case rewards => exact replayRewards_result s t events edge
  case slashings =>
    obtain ⟨limit, computed⟩ := delayedSlashingLimit_result edge
    exact recordBalance_result edge ⟨(0, limit), by rw [computed]; rfl⟩ .slashings events
  case reserveRewards =>
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · exact recordBalance_result edge ⟨_, rfl⟩ .reserve events
    · subst edge
      exact ⟨events, rfl⟩
  case pendingDeposits | pendingConsolidations =>
    split at edge <;> rename_i h <;> simp only [h, ↓reduceDIte]
    · simp only [edge, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
    · subst edge
      exact ⟨events, rfl⟩
  all_goals simp [EpochStage.prefixStages] at member

/-- A trace of stages before the payments has a replay trace with the same end state. -/
private theorem epochReplay_of_trace {fork : Fork} {ks : List EpochStage}
    {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) ks s t)
    (inside : ∀ k ∈ ks, k ∈ EpochStage.prefixStages) (events : List (BalanceEvent preset)) :
    ∃ recorded, EpochTrace (epochReplayAction (config := config) (checks := checks)) ks
      (s, events) (t, recorded) := by
  induction trace generalizing events with
  | nil => exact ⟨events, .nil⟩
  | cons first rest ih =>
    obtain ⟨middle, step⟩ := epochReplayAction_of_action (inside _ List.mem_cons_self) first events
    obtain ⟨recorded, tail⟩ := ih (fun k member => inside k (List.mem_cons_of_mem _ member)) middle
    exact ⟨recorded, .cons step tail⟩

/-- The stages before the payments have a replay with the same end state. -/
theorem epochBalanceReplay_before {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t) :
    ∃ events, epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events) := by
  rw [epochBeforePayments_eq_run] at ok
  obtain ⟨events, trace⟩ := epochReplay_of_trace (EpochTrace.run_ok_iff.mp ok)
    (fun _ member => member) []
  exact ⟨events, EpochTrace.run_ok_iff.mpr trace⟩

/-- The remaining epoch passes keep balances; the replay endpoint is the effective-update input.

The epoch is cut after the stages before the payments, which have a replay.

The payments and the stages up to the update keep the registry and the balances.

The stages after the effective-balance update keep the validators and the balances. -/
theorem epochBalanceReplay_result_before {fork : Fork} (s t : BeaconState preset fork)
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle updated events,
      epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events) ∧
      processEffectiveBalanceUpdates middle = .ok updated ∧
      updated.validators = t.validators ∧ middle.balances = t.balances ∧
      epochBeforePayments config checks s = .ok middle := by
  obtain ⟨middle, paid, head, paidOk, tail⟩ := processEpoch_cut .payments ok
  rw [stagesBefore_payments] at head
  obtain ⟨events, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
  obtain ⟨ready, updated, between, updatedOk, rest⟩ :=
    tail.cut_after (last := .effectiveBalances) (by decide)
  have paidEdge := EpochStage.action_cases.mp paidOk
  have betweenSame := sameBalancesRegistryScores_between between
  have validators : ready.validators = middle.validators :=
    betweenSame.2.1.trans (paidEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩)
  have balances : ready.balances = middle.balances :=
    betweenSame.1.trans (paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩)
  have updatedEdge := EpochStage.action_cases.mp updatedOk
  change processEffectiveBalanceUpdates ready = .ok updated at updatedEdge
  -- From PQ the update also reads the slot and the attester records, which the payments keep.
  have reads : ready.slot = middle.slot ∧ ready.attesterRecords = middle.attesterRecords := by
    have betweenReads : ready.slot = paid.slot ∧ ready.attesterRecords = paid.attesterRecords :=
      between.transport (fun (a b : BeaconState preset fork) =>
          b.slot = a.slot ∧ b.attesterRecords = a.attesterRecords)
        (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
        fun k member _ _ _ => by cases k <;> exact absurd member (by decide)
    have paidRecords : paid.attesterRecords = middle.attesterRecords := by
      have edge := paidEdge
      simp only [EpochStage.Edge] at edge
      split at edge
      · rw [processBuilderPendingPayments_eq edge]
      · cases edge; rfl
    exact ⟨betweenReads.1.trans paidEdge.slot_eq, betweenReads.2.trans paidRecords⟩
  -- The update reads only these, the registry and the balances.
  --
  -- So it runs alike from the replay end.
  have resultOk := processEffectiveBalanceUpdates_congr validators.symm balances.symm
    (fun _ => ⟨reads.1.symm, reads.2.symm⟩) updatedEdge
  have kept := balanceDrift_late rest
  exact ⟨middle, _, events, EpochTrace.run_ok_iff.mpr replay, resultOk, kept.1.symm,
    (balances.symm.trans (processEffectiveBalanceUpdates_balances updatedEdge).symm).trans
      kept.2.symm,
    (epochBeforePayments_eq_run config checks s).trans (EpochTrace.run_ok_iff.mpr head)⟩

/-- The replay endpoint supplies the effective-update input and keeps the final balances. -/
theorem epochBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle updated events,
      epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events) ∧
      processEffectiveBalanceUpdates middle = .ok updated ∧
      updated.validators = t.validators ∧ middle.balances = t.balances := by
  obtain ⟨middle, updated, events, replay, update, validators, balances, _⟩ :=
    epochBalanceReplay_result_before s t ok
  exact ⟨middle, updated, events, replay, update, validators, balances⟩

private theorem slashingLimits_result {fork : Fork} (s : BeaconState preset fork)
    (indices : List ValidatorIndex)
    (found : ∀ i ∈ indices, ∃ v, getValidator s i = .ok v) :
    ∃ limit, slashingLimits indices s = .ok limit := by
  obtain ⟨validators, computed⟩ := mapM_exists_ok found
  simp only [slashingLimits, bind_ok_iff, liftAccessor_ok]
  exact ⟨_, validators, computed, rfl⟩

private theorem proposerLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {sl : ProposerSlashing fork} (ok : processProposerSlashing config checks s sl = .ok t) :
    ∃ limit, slashingLimits [sl.signedHeader1.message.proposerIndex] s = .ok limit := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  apply slashingLimits_result
  intro i member
  simp only [List.mem_singleton] at member
  exact member ▸ ⟨run.proposer, run.proposerOk⟩

/-- Each index that the steps of an attester slashing visit names a validator of their input. -/
private theorem foldlM_slashIfSlashable_found {fork : Fork} :
    ∀ {indices : List ValidatorIndex} {step after : BeaconState preset fork × Bool},
      indices.foldlM (slashIfSlashable config) step = .ok after →
      ∀ i ∈ indices, ∃ v, getValidator step.1 i = .ok v
  | [], _, _, _, _, member => nomatch member
  | first :: rest, ⟨state, slashedAny⟩, _, ok, i, member => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, firstOk, restOk⟩ := ok
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps firstOk
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, run.validatorOk⟩
    · -- The step keeps the size of the registry, so a later index is in range before it.
      obtain ⟨v, found⟩ := foldlM_slashIfSlashable_found restOk i later
      have sizes := (slashIfSlashable_ok firstOk).1.1
      rw [getValidator_eq_ok_iff] at found
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      exact ⟨_, getValidator_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq inside sizes))⟩

/-- At every fork, the steps of a valid attester slashing read each validator they name. -/
private theorem attesterLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {sl : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s sl = .ok t) :
    ∃ limit, slashingLimits (slashingIndices sl) s = .ok limit :=
  slashingLimits_result s _
    (foldlM_slashIfSlashable_found (foldlM_slashIfSlashable_of_processAttesterSlashing ok))

private theorem attestationCredit_result {fork : Fork} {s t : BeaconState preset fork}
    {att : Attestation preset fork} {parent : Slot}
    (ok : processAttestation config checks s parent att = .ok t) :
    ∃ credit, attestationCredit config s att parent = .ok credit := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair, processAttestationAltair_eq_ok_iff] at ok
    obtain ⟨-, earned, _, total, attesters, updated, numerator, _, _, earnedOk, -, -, totalOk,
      attestersOk, resultOk, -⟩ := ok
    simp only [attestationCredit, altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok]
    exact ⟨_, earned, earnedOk, total, totalOk, attesters, attestersOk,
      (updated, numerator), resultOk, rfl⟩
  · simp only [attestationCredit, altair, ↓reduceDIte]
    exact ⟨0, rfl⟩

private theorem syncAggregateLimits_result {fork : Fork} {s t : BeaconState preset fork}
    {during : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks s during aggregate = .ok t) :
    ∃ limit, syncAggregateLimits s = .ok limit := by
  obtain ⟨run, -⟩ := processSyncAggregate_ok ok
  simp only [syncAggregateLimits, run.rewardOk, run.proposerRewardOk, bind, Except.bind, pure,
    Except.pure]
  exact ⟨_, rfl⟩

private theorem execution_bounds {fork : Fork} {s t : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (body : BeaconBlockBody preset fork) (bellatrix : .bellatrix ≤ fork)
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ debit, (if capella : .shapella ≤ fork then do
        return (0, ((← getExpectedWithdrawals s capella).withdrawals.toList.map
          fun w => w.amount.toNat).sum)
      else pure (0, 0)) = Except.ok (0, debit) ∧
      balanceCredits s t ≤ 0 ∧ balanceDebits s t ≤ debit := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  -- The fields written after the withdrawals keep the balances.
  have credits : balanceCredits s run.result = balanceCredits s run.withdrawn := rfl
  have debits : balanceDebits s run.result = balanceDebits s run.withdrawn := rfl
  rw [credits, debits]
  by_cases capella : .shapella ≤ fork
  · obtain ⟨expected, expectedOk, _, applied⟩ :=
      processWithdrawals_expected early (run.withdrawnOk capella)
    obtain ⟨v, applied, balances, _⟩ := applyExpectedWithdrawals_balances applied
    have bounds := withdrawal_debit_bound s v expected.withdrawals applied
    -- Before Gloas no withdrawal goes to a builder.
    have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [notGloas, decide_false, Bool.false_and, Bool.not_false,
      List.filter_true] at bounds
    refine ⟨(expected.withdrawals.toList.map fun w => w.amount.toNat).sum, ?_, ?_, ?_⟩
    · simp [capella, expectedOk, bind, Except.bind, pure, Except.pure]
    · simpa only [balanceCredits, actualBalanceAt, balances] using bounds.1.le
    · simpa only [balanceDebits, actualBalanceAt, balances] using bounds.2
  · refine ⟨0, by simp [capella, pure, Except.pure], ?_⟩
    -- Before Capella no withdrawals run.
    rw [run.withdrawnBefore (Nat.lt_of_not_le capella)]
    simp [balanceCredits, balanceDebits]

private theorem gloasWithdrawalLimits_result {fork : Fork} {s t : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ limit, gloasWithdrawalLimits gloas s = .ok limit := by
  unfold gloasWithdrawalLimits
  simp only [processBlockExecution, gloas, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨withdrawn, withdrawnOk, -⟩ := ok
  simp only [processWithdrawals, gloas, ↓reduceDIte] at withdrawnOk
  by_cases full : isParentBlockFull s gloas = true
  · simp only [full, ↓reduceIte, bind_ok_iff] at withdrawnOk
    obtain ⟨expected, expectedOk, -⟩ := withdrawnOk
    simp only [full, ↓reduceIte, expectedOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  · simp only [full, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Every real pre-Gloas block has the exact endpoint of the instrumented passes. -/
theorem blockBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ events, blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok (t, events) := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  obtain ⟨_, operated, started, operationsOk, _, syncOk⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  -- Before Gloas no parent payload runs, so the header runs on the state before the block.
  have headerOk := run.headedOk
  rw [run.parentedBefore early] at headerOk
  have randaoOk := run.revealedOk
  have eth1Ok := run.votedOk before
  have executedReplay : ∃ events,
      (if bellatrix : Fork.bellatrix ≤ fork then
        recordBalance .withdrawals (fun site => do
          if capella : Fork.shapella ≤ fork then
            return (0, ((← getExpectedWithdrawals site capella).withdrawals.toList.map
              fun w => w.amount.toNat).sum)
          else return (0, 0))
          (processBlockExecution config checks engine · block.body bellatrix) (run.headed, [])
        else pure (run.headed, [])) =
      (Except.ok (run.executed, events) : Except TransitionError _) := by
    by_cases h : Fork.bellatrix ≤ fork
    · simp only [h, ↓reduceDIte]
      have executionOk := run.executedOk h
      obtain ⟨_, limits, _⟩ := execution_bounds early engine block.body h executionOk
      exact recordBalance_result executionOk ⟨_, limits⟩ _ []
    · have executionOk := run.executedBefore (Nat.lt_of_not_le h)
      exact ⟨[], by simp only [h, ↓reduceDIte, executionOk]; rfl⟩
  obtain ⟨executionEvents, executionReplay⟩ := executedReplay
  simp only [processOperations, gloas, ↓reduceDIte, bind_ok_iff,
    ← Array.foldlM_toList] at operationsOk
  obtain ⟨expected, expectedOk, _, countOk, proposed, proposedOk, attestedSlashes,
    attestedSlashesOk, attested, attestedOk, deposited, depositedOk,
    exited, exitedOk, changed, changedOk, requestsOk⟩ := operationsOk
  obtain ⟨proposedEvents, proposedReplay⟩ := replay_fold_result
    (processProposerSlashing config checks)
    (fun pre sl => recordBalance .slashings
      (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (proposerLimits_result step) _ events)
    _ run.result proposed proposedOk executionEvents
  obtain ⟨slashedEvents, slashedReplay⟩ := replay_fold_result
    (processAttesterSlashing config checks)
    (fun pre sl => recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre)
    (fun _ _ _ step events => recordBalance_result step (attesterLimits_result step) _ events)
    _ proposed attestedSlashes attestedSlashesOk proposedEvents
  obtain ⟨attestedEvents, attestedReplay⟩ := replay_fold_result
    (processAttestation config checks · s.latestBlockHeader.slot ·)
    (fun pre att => recordBalance .rewards (fun site => do
      return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
      (processAttestation config checks · s.latestBlockHeader.slot att) pre)
    (fun site att result step events => recordBalance_result step (by
      obtain ⟨credit, computed⟩ := attestationCredit_result step
      exact ⟨(credit, 0), by rw [computed]; rfl⟩) _ events)
    _ attestedSlashes attested attestedOk slashedEvents
  obtain ⟨depositEvents, depositReplay⟩ := replay_fold_result
    (processDeposit config checks before)
    (fun pre dep => recordBalance .deposits
      (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
      (processDeposit config checks before · dep) pre)
    (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
    _ attested deposited depositedOk attestedEvents
  have requestReplay : ∃ events, (if electra : Fork.pectra ≤ fork then do
      let requests := block.body.executionRequests ⟨electra, early⟩
      let pre ← carryBalance (fun site => requests.deposits.data.foldlM
        (processDepositRequest · electra ·) site) (changed, depositEvents)
      let pre ← carryBalance (fun site => requests.withdrawals.data.foldlM
        (processWithdrawalRequest config · electra ·) site) pre
      requests.consolidations.data.toList.foldlM (fun pre request =>
        recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · electra request) pre) pre
      else pure (changed, depositEvents)) =
        (Except.ok (operated, events) : Except TransitionError _) := by
    split at requestsOk <;> rename_i h
    · simp only [processExecutionRequests, bind_ok_iff] at requestsOk
      obtain ⟨deposits, depositsOk, withdrawals, withdrawalsOk, consolidationsOk⟩ := requestsOk
      obtain ⟨events, replay⟩ := replay_fold_result
        (processConsolidationRequest config · h ·)
        (fun pre request => recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
          (processConsolidationRequest config · h request) pre)
        (fun _ _ _ step events => recordBalance_result step ⟨_, rfl⟩ _ events)
        _ withdrawals operated (by simpa only [← Array.foldlM_toList] using consolidationsOk)
        depositEvents
      refine ⟨events, ?_⟩
      have depositsReplay := carryBalance_result (action := fun site =>
        (block.body.executionRequests ⟨h, early⟩).deposits.data.foldlM
          (processDepositRequest · h ·) site) depositsOk depositEvents
      have withdrawalsReplay := carryBalance_result (action := fun site =>
        (block.body.executionRequests ⟨h, early⟩).withdrawals.data.foldlM
          (processWithdrawalRequest config · h ·) site) withdrawalsOk depositEvents
      simp only [h, ↓reduceDIte, depositsReplay, withdrawalsReplay, replay, bind, Except.bind]
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact ⟨depositEvents, by simp only [h, ↓reduceDIte, requestsOk]; rfl⟩
  obtain ⟨requestEvents, requestsReplay⟩ := requestReplay
  have syncedReplay : ∃ events, (if during : Fork.altair ≤ fork ∧ fork < .pq then
      recordBalance .sync syncAggregateLimits
        (processSyncAggregate config checks · during (block.body.syncAggregate during))
        (operated, requestEvents)
      else pure (operated, requestEvents)) =
        (Except.ok (t, events) : Except TransitionError _) := by
    split at syncOk <;> rename_i h
    · simp only [h]
      exact recordBalance_result
        (action := (processSyncAggregate config checks · h (block.body.syncAggregate h))) syncOk
        (syncAggregateLimits_result syncOk) _ _
    · simp only [pure, Except.pure, Except.ok.injEq] at syncOk
      exact ⟨requestEvents, by simp only [h, ↓reduceDIte, syncOk]; rfl⟩
  obtain ⟨events, synced⟩ := syncedReplay
  have headerReplay := carryBalance_result (action := (processBlockHeader · block)) headerOk []
  have randaoReplay := carryBalance_result
    (action := (processRandao config checks · block.body)) randaoOk executionEvents
  have eth1Replay := carryBalance_result (action := (processEth1Data before · block.body))
    eth1Ok executionEvents
  have exitReplay := carryBalance_result
    (action := fun site => (block.body.voluntaryExits (Nat.lt_trans early (by decide))).data.foldlM
      (processVoluntaryExit config checks) site)
    (by simpa only [← Array.foldlM_toList] using exitedOk) depositEvents
  have changeReplay := carryBalance_result
    (action := (processBlsToExecutionChanges config checks · block.body)) changedOk depositEvents
  refine ⟨events, ?_⟩
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases electra : Fork.pectra ≤ fork
  all_goals
    simp only [altair, bellatrix, electra, ↓reduceDIte, bind, Except.bind,
      pure, Except.pure] at executionReplay requestsReplay synced attestedReplay depositReplay
    simp only [blockBalanceReplay, altair, bellatrix, electra, ↓reduceDIte,
      headerReplay, executionReplay, randaoReplay, eth1Replay,
      expectedOk, countOk, proposedReplay, slashedReplay, attestedReplay, depositReplay,
      exitReplay, changeReplay, requestsReplay, synced,
      bind, Except.bind, pure, Except.pure]
    repeat' (split at requestsReplay <;> simp_all)

def upgradeBalanceReplay (s : ForkedBeaconState preset) :
    Except TransitionError (List (BalanceEvent preset)) := do
  if upgradeDue config s then
    let next ← upgradeNext config checks s
    let rest ← upgradeBalanceReplay next.val
    if s.fork = .dencun then
      if electra : .pectra ≤ next.val.fork then
        let queued := ((next.val.state.pendingDeposits electra).data.toList.map
          fun d => d.amount.toNat).sum
        return ⟨.crossing, s, next.val, 0, queued⟩ :: rest
      else return rest
    else return rest
  else return []
termination_by Fork.last.ctorIdx + 1 - s.fork.ctorIdx
decreasing_by
  have later : s.fork.ctorIdx < next.val.fork.ctorIdx := next.property
  have bounded : next.val.fork.ctorIdx ≤ Fork.last.ctorIdx := by cases next.val.fork <;> decide
  omega

def _root_.EthLib.Consensus.Step.balanceEvents {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    Except TransitionError (List (BalanceEvent preset)) :=
  match step with
  | .block engine signed _ _ => do
    if early : x.fork < .glamsterdam then
      return (← blockBalanceReplay (config := config) (checks := checks)
        early engine x.state signed.message).2
    else
      return (← gloasBlockBalanceReplay (config := config) (checks := checks)
        (Nat.le_of_not_lt early) engine x.state signed.message).2
  | .slot _ => do
    let cached ← processSlot x.state
    let next ← liftAccessor (liftArith (Uint64.addChecked x.state.slot 1))
    let events ← if next % preset.SLOTS_PER_EPOCH = 0 then do
        pure (← epochBalanceReplay (config := config) (checks := checks) cached).2
      else pure []
    let advanced ← advanceSlot config checks x.state
    return events ++
      (← upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩)

/-- Before Gloas, the events of a block step are those of the replay of its block.

That replay ends at the state after the block. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_block {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    (early : fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    blockBalanceReplay (config := config) (checks := checks) early engine s signed.message =
      .ok (t, events) := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨blockEvents, blockReplay⟩ :=
    blockBalanceReplay_result _ _ early engine signed.message run.processedOk
  simp only [Step.balanceEvents, early, ↓reduceDIte, blockReplay,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
  subst replayed
  exact blockReplay

/-- From Gloas, a block that the transition accepts replays to the state after it. -/
theorem gloasBlockBalanceReplay_result {fork : Fork} (s t : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ events, gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok (t, events) := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨_, operated, started, operationsOk, _, syncOk⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  -- From Gloas, each step before the operations runs, except the vote from Heze.
  have paidOk := run.parentedOk gloas
  have headerOk := run.headedOk
  have executionOk := run.executedOk bellatrix
  have randaoOk := run.revealedOk
  -- The payload of the parent records a limit for each consolidation request it carries.
  obtain ⟨paidEvents, paidReplay⟩ := parentBalanceReplay_result (config := config)
    (checks := checks) paidOk []
  have headerReplay := carryBalance_result (action := (processBlockHeader · block)) headerOk
    paidEvents
  -- The withdrawals read the expected withdrawals only after a full parent.
  obtain ⟨executionEvents, executionReplay⟩ :=
    recordBalance_result (limits := gloasWithdrawalLimits gloas)
    (action := (processBlockExecution config checks engine · block.body bellatrix))
    executionOk (gloasWithdrawalLimits_result gloas executionOk) .withdrawals paidEvents
  have randaoReplay := carryBalance_result
    (action := (processRandao config checks · block.body)) randaoOk executionEvents
  -- The vote runs only before Heze.
  --
  -- From Heze the state after the RANDAO reveal carries over.
  have eth1Replay : (if early : fork < .hegota then
      carryBalance (processEth1Data early · block.body) (run.revealed, executionEvents)
      else pure (run.revealed, executionEvents)) =
        (Except.ok (run.result, executionEvents) : Except TransitionError _) := by
    split
    · exact carryBalance_result (run.votedOk _) executionEvents
    · rename_i heze
      rw [show run.result = run.revealed from run.votedSkipped (Nat.le_of_not_lt heze)]
      rfl
  simp only [processOperations, gloas, ↓reduceDIte, processOperationsGloas] at operationsOk
  -- Before PQ the operations end with the exits, changes and payload attestations.
  --
  -- Before PQ the sync aggregate follows them, and from PQ the attestations end the block.
  by_cases before : fork < .pq
  · have notPq : ¬.pq ≤ fork := Nat.not_le_of_lt before
    have during : .altair ≤ fork ∧ fork < .pq := ⟨altair, before⟩
    simp only [during] at syncOk
    simp only [notPq, before, ↓reduceIte, ↓reduceDIte, bind_ok_iff, ← Array.foldlM_toList]
      at operationsOk
    obtain ⟨proposed, proposedOk, attestedSlashes, attestedSlashesOk, attested, attestedOk, exited,
      exitedOk, changed, changedOk, payloadOk⟩ := operationsOk
    obtain ⟨proposedEvents, proposedReplay⟩ := replay_fold_result
      (processProposerSlashing config checks)
      (fun pre sl => recordBalance .slashings
        (slashingLimits [sl.signedHeader1.message.proposerIndex])
        (processProposerSlashing config checks · sl) pre)
      (fun _ _ _ step events => recordBalance_result step (proposerLimits_result step) _ events)
      _ run.result proposed proposedOk executionEvents
    obtain ⟨slashedEvents, slashedReplay⟩ := replay_fold_result
      (processAttesterSlashing config checks)
      (fun pre sl => recordBalance .slashings (slashingLimits (slashingIndices sl))
        (processAttesterSlashing config checks · sl) pre)
      (fun _ _ _ step events => recordBalance_result step (attesterLimits_result step) _ events)
      _ proposed attestedSlashes attestedSlashesOk proposedEvents
    obtain ⟨attestedEvents, attestedReplay⟩ := replay_fold_result
      (processAttestation config checks · s.latestBlockHeader.slot ·)
      (fun pre att => recordBalance .rewards (fun site => do
        return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
        (processAttestation config checks · s.latestBlockHeader.slot att) pre)
      (fun site att result step events => recordBalance_result step (by
        obtain ⟨credit, computed⟩ := attestationCredit_result step
        exact ⟨(credit, 0), by rw [computed]; rfl⟩) _ events)
      _ attestedSlashes attested attestedOk slashedEvents
    have exitReplay := carryBalance_result
      (action := fun site => (block.body.voluntaryExits before).data.foldlM
        (processVoluntaryExit config checks) site)
      (by simpa only [← Array.foldlM_toList] using exitedOk) attestedEvents
    -- From Capella the changes of credentials are one fold over the block.
    have changeReplay := carryBalance_result
      (action := (processBlsToExecutionChanges config checks · block.body))
      (by simpa only [processBlsToExecutionChanges, capella, before, and_self, ↓reduceDIte,
        ← Array.foldlM_toList] using changedOk) attestedEvents
    have payloadReplay := carryBalance_result
      (action := fun site => (block.body.payloadAttestations ⟨gloas, before⟩).data.foldlM
        (processPayloadAttestation config checks · gloas ·) site)
      (by simpa only [← Array.foldlM_toList] using payloadOk) attestedEvents
    obtain ⟨events, synced⟩ := recordBalance_result
      (action := (processSyncAggregate config checks · during (block.body.syncAggregate during)))
      syncOk (syncAggregateLimits_result syncOk)
      .sync attestedEvents
    refine ⟨events, ?_⟩
    simp only [bind, Except.bind] at executionReplay attestedReplay
    simp only [gloasBlockBalanceReplay, paidReplay, headerReplay, executionReplay, randaoReplay,
      eth1Replay, proposedReplay, slashedReplay, attestedReplay, before, ↓reduceDIte, exitReplay,
      changeReplay, payloadReplay, synced, bind, Except.bind]
  · have pq : .pq ≤ fork := Nat.le_of_not_lt before
    have notDuring : ¬(.altair ≤ fork ∧ fork < .pq) := fun h => before h.2
    simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
    subst syncOk
    simp only [pq, before, ↓reduceIte, ↓reduceDIte, bind_ok_iff, ← Array.foldlM_toList, pure,
      Except.pure] at operationsOk
    obtain ⟨_, -, proposed, proposedOk, attestedSlashes, attestedSlashesOk, attested, attestedOk,
      done⟩ := operationsOk
    cases done
    obtain ⟨proposedEvents, proposedReplay⟩ := replay_fold_result
      (processProposerSlashing config checks)
      (fun pre sl => recordBalance .slashings
        (slashingLimits [sl.signedHeader1.message.proposerIndex])
        (processProposerSlashing config checks · sl) pre)
      (fun _ _ _ step events => recordBalance_result step (proposerLimits_result step) _ events)
      _ run.result proposed proposedOk executionEvents
    obtain ⟨slashedEvents, slashedReplay⟩ := replay_fold_result
      (processAttesterSlashing config checks)
      (fun pre sl => recordBalance .slashings (slashingLimits (slashingIndices sl))
        (processAttesterSlashing config checks · sl) pre)
      (fun _ _ _ step events => recordBalance_result step (attesterLimits_result step) _ events)
      _ proposed attestedSlashes attestedSlashesOk proposedEvents
    obtain ⟨attestedEvents, attestedReplay⟩ := replay_fold_result
      (processAttestation config checks · s.latestBlockHeader.slot ·)
      (fun pre att => recordBalance .rewards (fun site => do
        return (← attestationCredit config site att s.latestBlockHeader.slot, 0))
        (processAttestation config checks · s.latestBlockHeader.slot att) pre)
      (fun site att result step events => recordBalance_result step (by
        obtain ⟨credit, computed⟩ := attestationCredit_result step
        exact ⟨(credit, 0), by rw [computed]; rfl⟩) _ events)
      _ attestedSlashes operated attestedOk slashedEvents
    refine ⟨attestedEvents, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure] at executionReplay attestedReplay eth1Replay
    simp only [gloasBlockBalanceReplay, paidReplay, headerReplay, executionReplay, randaoReplay,
      eth1Replay, proposedReplay, slashedReplay, attestedReplay, before, ↓reduceDIte, bind,
      Except.bind, pure, Except.pure]

/-- From Gloas, the events of a block step are those of the Gloas replay.

That replay ends at the state after the block. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_block_gloas {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    (gloas : .glamsterdam ≤ fork) {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events) :
    gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s
      signed.message = .ok (t, events) := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨blockEvents, blockReplay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
    signed.message run.processedOk
  have notEarly : ¬ fork < .glamsterdam := Nat.not_lt_of_le gloas
  simp only [Step.balanceEvents, notEarly, ↓reduceDIte, blockReplay,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
  subst replayed
  exact blockReplay

/-- An epoch-boundary slot records its epoch passes and the subsequent fork-upgrade passes. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_epoch_slot
    {x y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks x = .ok y)
    {cached middle advanced : BeaconState preset x.fork} {next : Slot}
    {events crossings : List (BalanceEvent preset)}
    (cachedOk : processSlot x.state = .ok cached)
    (nextOk : liftAccessor (liftArith (Uint64.addChecked x.state.slot 1)) =
      (Except.ok next : Except TransitionError Slot))
    (last : next % preset.SLOTS_PER_EPOCH = 0)
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events))
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (crossed : upgradeBalanceReplay (config := config) (checks := checks)
      ⟨x.fork, advanced⟩ = .ok crossings) :
    (Step.slot ok).balanceEvents = .ok (events ++ crossings) := by
  simp [Step.balanceEvents, cachedOk, nextOk, last, replayed, advancedOk, crossed,
    pure, Except.pure, bind, Except.bind]

/-- The balance events of the run, for each step that starts at an epoch of at most `high + 1`. -/
def _root_.EthLib.Consensus.Run.balanceEvents {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y →
      Except TransitionError (List (BalanceEvent preset))
  | _, .nil => pure []
  | _, .snoc (middle := m) pre step => do
    let prior ← pre.balanceEvents high
    if (getCurrentEpoch m.state).toNat ≤ high + 1 then
      return prior ++ (← step.balanceEvents)
    else return prior

/-- Filtering by the same horizon preserves the selected prefix's events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_prefix {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (tail : Run config checks m y) (high : Nat)
    (events : List (BalanceEvent preset))
    (ok : (pre.append tail).balanceEvents high = .ok events) :
    ∃ before, pre.balanceEvents high = .ok before ∧ before <+: events := by
  induction tail generalizing events with
  | nil => exact ⟨events, ok, List.prefix_refl _⟩
  | snoc tail step ih =>
    simp only [Run.append, Run.balanceEvents, bind_ok_iff] at ok
    obtain ⟨prior, priorOk, remaining⟩ := ok
    obtain ⟨before, beforeOk, initial⟩ := ih prior priorOk
    refine ⟨before, beforeOk, ?_⟩
    split at remaining
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at remaining
      obtain ⟨added, _, rfl⟩ := remaining
      exact initial.trans (List.prefix_append _ _)
    · cases remaining
      exact initial

/-- A property of a replay that each recorded reward and each recorded penalty keep.

It then holds through the whole replay of the rewards, at every fork. -/
theorem replayRewards_induction {fork : Fork} (P : BalanceReplay preset fork → Prop)
    (rewarded : ∀ {pre post : BalanceReplay preset fork} {index : ValidatorIndex}
      {reward : Gwei}, P pre →
      recordBalance .rewards (fun _ => pure (reward.toNat, 0))
        (fun s => liftAccessor (increaseBalance s index reward)) pre = .ok post → P post)
    (penalized : ∀ {source : BalanceSource} {pre post : BalanceReplay preset fork}
      {index : ValidatorIndex} {penalty : Gwei}, (source = .penalties ∨ source = .inactivity) →
      P pre → recordBalance source (fun _ => pure (0, penalty.toNat))
        (fun s => liftAccessor (decreaseBalance s index penalty)) pre = .ok post → P post)
    {pre post : BalanceReplay preset fork} (initial : P pre)
    (ok : replayRewards (config := config) pre = .ok post) : P post := by
  -- One pass of deltas records a reward and then a penalty for each validator.
  have deltas {source : BalanceSource} (penalty : source = .penalties ∨ source = .inactivity)
      (amounts : Array Gwei × Array Gwei) {pre post : BalanceReplay preset fork}
      (initial : P pre) (ok : replayDeltas source amounts pre = .ok post) : P post := by
    refine foldlM_ok_invariant P (fun _ _ _ prior ok => ?_) initial ok
    simp only [bind_ok_iff] at ok
    obtain ⟨_, _, _, rewardOk, penaltyOk⟩ := ok
    exact penalized penalty (rewarded prior rewardOk) penaltyOk
  have passes {amounts : List (Array Gwei × Array Gwei)} {f : _ → Array Gwei × Array Gwei}
      {pre post : BalanceReplay preset fork} (initial : P pre)
      (ok : amounts.foldlM (fun pre p => replayDeltas .penalties (f p) pre) pre = .ok post) :
      P post :=
    foldlM_ok_invariant P (fun _ _ _ prior ok => deltas (.inl rfl) _ prior ok) initial ok
  unfold replayRewards at ok
  split at ok
  · cases ok; exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · obtain ⟨middle, folded, last⟩ := bind_ok_iff.mp ok
      exact deltas (.inr rfl) _ (passes (f := id) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact deltas (.inr rfl) _ (passes (deltas (.inl rfl) _ initial rewardOk) folded) last

/-- The rewards pass records reward, penalty and inactivity events only.

So a log with only those sources keeps only those sources. -/
theorem replayRewards_sources {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : ∀ e ∈ pre.2,
      e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity)
    (ok : replayRewards (config := config) pre = .ok post) :
    ∀ e ∈ post.2, e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity :=
  replayRewards_induction (fun pre => ∀ e ∈ pre.2,
      e.source = .rewards ∨ e.source = .penalties ∨ e.source = .inactivity)
    (fun held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact held e old
      · obtain rfl := List.mem_singleton.mp new
        exact .inl rfl)
    (fun penalty held ok => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, rfl⟩ := ok
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact held e old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr penalty)
    initial ok

def EventsBounded (events : List (BalanceEvent preset)) : Prop :=
  ∀ event ∈ events, event.credits ≤ event.creditLimit ∧ event.debits ≤ event.debitLimit

private theorem eventsBounded_append {left right : List (BalanceEvent preset)}
    (first : EventsBounded left) (last : EventsBounded right) :
    EventsBounded (left ++ right) := by
  intro event member
  rcases List.mem_append.mp member with member | member
  · exact first event member
  · exact last event member

private theorem recordBalance_bounded {fork : Fork} (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (bound : ∀ s t credit debit, limits s = .ok (credit, debit) → action s = .ok t →
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
    {pre post : BalanceReplay preset fork} (initial : EventsBounded pre.2)
    (ok : recordBalance source limits action pre = .ok post) : EventsBounded post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := ok
  apply eventsBounded_append initial
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact bound pre.1 after credit debit limitOk actionOk

/-- The rewards replay records only bounded events. -/
theorem replayRewards_bounded {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : EventsBounded pre.2)
    (ok : replayRewards (config := config) pre = .ok post) : EventsBounded post.2 :=
  replayRewards_induction (fun pre => EventsBounded pre.2)
    (fun prior ok => recordBalance_bounded .rewards _ _ (fun _ _ _ _ limits action => by
      cases limits
      have bounds := credits_increase (liftAccessor_ok.mp action)
      exact ⟨bounds.1.le, bounds.2.le⟩) prior ok)
    (fun _ prior ok => recordBalance_bounded _ _ _ (fun _ _ _ _ limits action => by
      cases limits
      have bounds := debits_decrease (liftAccessor_ok.mp action)
      exact ⟨bounds.1.le, bounds.2⟩) prior ok) initial ok

private theorem replayDeltas_matches {fork : Fork} (source : BalanceSource)
    (deltas : Array Gwei × Array Gwei) {pre post : BalanceReplay preset fork}
    (initial : BalancesMatch pre.1) (ok : replayDeltas source deltas pre = .ok post) :
    BalancesMatch post.1 := by
  apply foldlM_ok_invariant (fun pre => BalancesMatch pre.1) _ initial ok
  intro pre i post initial ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left', liftAccessor_ok] at ok
  obtain ⟨index, _, rewarded, rewardedOk, after, afterOk, rfl⟩ := ok
  obtain ⟨middle, rewardedOk, rfl⟩ := rewardedOk
  exact balancesMatch_of_sameSizes (sameSizes_decreaseBalance afterOk)
    (balancesMatch_of_sameSizes (sameSizes_increaseBalance rewardedOk) initial)

private theorem replayRewards_matches {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : BalancesMatch pre.1)
    (ok : replayRewards (config := config) pre = .ok post) : BalancesMatch post.1 := by
  simp only [replayRewards] at ok
  split at ok
  · cases ok
    exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff] at ok
      obtain ⟨middle, folded, last⟩ := ok
      exact replayDeltas_matches _ _
        (foldlM_ok_invariant (fun pre => BalancesMatch pre.1)
          (fun _ _ _ h ok => replayDeltas_matches _ _ h ok) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact replayDeltas_matches _ _
        (foldlM_ok_invariant (fun pre => BalancesMatch pre.1)
          (fun _ _ _ h ok => replayDeltas_matches _ _ h ok)
          (replayDeltas_matches _ _ initial rewardOk) folded) last

private theorem replayDeltas_indexable {fork : Fork} (source : BalanceSource)
    (deltas : Array Gwei × Array Gwei) {pre post : BalanceReplay preset fork}
    (initial : pre.1.RegistryIndexable) (ok : replayDeltas source deltas pre = .ok post) :
    post.1.RegistryIndexable := by
  apply foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable) _ initial ok
  intro pre i post initial ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left', liftAccessor_ok] at ok
  obtain ⟨index, _, rewarded, rewardedOk, after, afterOk, rfl⟩ := ok
  obtain ⟨middle, rewardedOk, rfl⟩ := rewardedOk
  unfold BeaconState.RegistryIndexable at initial ⊢
  rw [(sameSizes_decreaseBalance afterOk).1, (sameSizes_increaseBalance rewardedOk).1]
  exact initial

private theorem replayRewards_indexable {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : pre.1.RegistryIndexable)
    (ok : replayRewards (config := config) pre = .ok post) : post.1.RegistryIndexable := by
  simp only [replayRewards] at ok
  split at ok
  · cases ok
    exact initial
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff] at ok
      obtain ⟨middle, folded, last⟩ := ok
      exact replayDeltas_indexable _ _
        (foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable)
          (fun _ _ _ h ok => replayDeltas_indexable _ _ h ok) initial folded) last
    · simp only [bind_ok_iff] at ok
      obtain ⟨rewards, _, rewarded, rewardOk, middle, folded, last⟩ := ok
      exact replayDeltas_indexable _ _
        (foldlM_ok_invariant (fun pre => pre.1.RegistryIndexable)
          (fun _ _ _ h ok => replayDeltas_indexable _ _ h ok)
          (replayDeltas_indexable _ _ initial rewardOk) folded) last

/-- From PQ, the reserve rewards only raise balances.

They credit at most the rise of the balance sum and debit nothing. -/
private theorem reserveRewards_rise {fork : Fork} {pq : .pq ≤ fork}
    {r t : BeaconState preset fork} (ok : processReserveRewards config r pq = .ok t) :
    balanceDebits r t = 0 ∧ balanceCredits r t + balanceSum r ≤ balanceSum t ∧
      t.balances.data.size = r.balances.data.size := by
  refine processReserveRewards_rel
    (fun a b => balanceDebits a b = 0 ∧ balanceCredits a b + balanceSum a ≤ balanceSum b ∧
      b.balances.data.size = a.balances.data.size)
    (fun a => ⟨by simp [balanceDebits], by simp [balanceCredits], rfl⟩)
    (fun {a b c} one two => ?_) (fun raised => ?_) ok
  · have credits := credits_triangle a b c two.2.2
    have debits := debits_triangle a b c one.2.2.symm
    exact ⟨by omega, by omega, two.2.2.trans one.2.2⟩
  · have bounds := credits_increase raised
    have sum := balanceSum_increaseBalance raised
    exact ⟨bounds.2, by omega, (sameSizes_increaseBalance raised).2⟩

/-- From PQ, a reserve stage whose rate of the curve fails pays nothing.

Each reserve validator that is not slashed reads its base reward at that rate. -/
private theorem reserveRewards_of_rate_error {fork : Fork} {pq : .pq ≤ fork}
    {r t : BeaconState preset fork} {curve : Gwei} {e : AccessorError}
    (curved : getBaseRewardTotal config r = .ok curve)
    (failed : getBaseRewardPerIncrement preset curve = .error e)
    (ok : processReserveRewards config r pq = .ok t) : t = r := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  unfold processReserveRewards at ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok.symm
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok.symm
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, -, curve', curveOk, _, -, _, -, folded⟩ := ok
  obtain rfl := Except.ok.inj (curveOk.symm.trans curved)
  refine (foldlM_ok_rel (fun a b : BeaconState preset fork => b = a) (fun _ => rfl)
    (fun one two => two.trans one) (fun a index b step => ?_) folded)
  simp only [bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, -, step⟩ := step
  split at step
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    exact step.symm
  obtain ⟨base, baseOk, -⟩ := bind_ok_iff.mp step
  rw [liftAccessor_ok] at baseOk
  simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff, failed] at baseOk
  obtain ⟨_, -, baseOk⟩ := baseOk
  simp at baseOk

/-- From PQ, the reserve rewards credit at most the reserve issuance of their input.

They debit nothing.

The flags of the previous epoch must each be set by at most the active balance. -/
private theorem reserveRewards_event_bounds {fork : Fork} {pq : .pq ≤ fork}
    {r t : BeaconState preset fork}
    (signed : ∀ total, getTotalActiveBalance r = .ok total →
      ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices r altair flagIndex.val.toUInt64
          (getPreviousEpoch r) = .ok indices →
      getTotalBalance r indices = .ok participatingBalance → participatingBalance ≤ total)
    (ok : processReserveRewards config r pq = .ok t) :
    balanceCredits r t ≤ preset.reserveIssuanceAt config r ∧ balanceDebits r t ≤ 0 := by
  obtain ⟨debits, credits, -⟩ := reserveRewards_rise ok
  refine ⟨?_, Nat.le_of_eq debits⟩
  -- A stage that pays nothing credits nothing.
  have still (same : t = r) : balanceCredits r t ≤ preset.reserveIssuanceAt config r := by
    subst same
    simp [balanceCredits]
  -- A stage that runs past the genesis epoch and the leak reads the total and the curve.
  have reads : t = r ∨ (∃ total, getTotalActiveBalance r = .ok total) ∧
      ∃ curve, getBaseRewardTotal config r = .ok curve := by
    unfold processReserveRewards at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact .inl ok.symm
    obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact .inl ok.symm
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨total, totalOk, curve, curveOk, -⟩ := ok
    exact .inr ⟨⟨total, totalOk⟩, curve, curveOk⟩
  rcases reads with same | ⟨⟨total, active⟩, curve, curved⟩
  · exact still same
  cases rate : getBaseRewardPerIncrement preset curve with
  | error e => exact still (reserveRewards_of_rate_error curved rate ok)
  | ok perIncrement =>
    obtain ⟨-, -, bound⟩ :=
      processReserveRewards_balanceSum_le active (signed total active) curved rate ok
    have issued := le_add_reserveIssuance (preset := preset) bound
    rw [← reserveIssuanceAt_eq pq curved rate] at issued
    omega

/-- The seat pass keeps the sizes of the registry and the balances, and so the match. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.seats_sameSizes {fork : Fork}
    {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .seats s t) : SameSizes s t := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · obtain ⟨_, _, prunedOk, seatedOk, exitedOk⟩ := edge
    exact sameSizes_seatPass prunedOk seatedOk exitedOk
  · subst edge
    exact ⟨rfl, rfl⟩

/-- The seat pass keeps the balances. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.seats_balances {fork : Fork}
    {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .seats s t) : t.balances = s.balances := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · obtain ⟨_, _, prunedOk, seatedOk, exitedOk⟩ := edge
    exact (seatPass_kept prunedOk seatedOk exitedOk).2.1
  · subst edge
    rfl

/-- Every event of an epoch replay is bounded by its recorded limits.

The trace carries the bounds, the equal balance sizes and the 64-bit registry fit, step by step. -/
private theorem epochBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork} (initial : BalancesMatch s)
    (indexable : s.RegistryIndexable)
    -- From PQ, each flag of the previous epoch was set by at most the active balance.
    (signed : .pq ≤ fork → ∀ total, getTotalActiveBalance s = .ok total →
      ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices s altair flagIndex.val.toUInt64
          (getPreviousEpoch s) = .ok indices →
      getTotalBalance s indices = .ok participatingBalance → participatingBalance ≤ total)
    -- From PQ no active, unslashed validator can withdraw in the next epoch.
    --
    -- With a positive delay the stages before the pending consolidations keep that.
    (settled : .pq ≤ fork →
      0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧ ActiveNotWithdrawable s)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    EventsBounded post.2 := by
  let Holds (pre : BalanceReplay preset fork) : Prop :=
    BalancesMatch pre.1 ∧ EventsBounded pre.2 ∧ pre.1.RegistryIndexable
  -- Carrying passes keep the events, so only the sizes need a frame.
  have carry {pre post : BalanceReplay preset fork}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (frame : ∀ a b, action a = .ok b → BalancesMatch a → BalancesMatch b)
      (fit : ∀ a b, action a = .ok b → a.RegistryIndexable → b.RegistryIndexable)
      (held : Holds pre) (step : carryBalance action pre = .ok post) : Holds post := by
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨after, afterOk, rfl⟩ := step
    exact ⟨frame _ _ afterOk held.1, held.2.1, fit _ _ afterOk held.2.2⟩
  have single (event : BalanceEvent preset) (credits : event.credits ≤ event.creditLimit)
      (debits : event.debits ≤ event.debitLimit) : EventsBounded [event] := by
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact ⟨credits, debits⟩
  -- Until the reserve stage, the replay keeps the registry, the slot, the flags and records of `s`.
  let Reads (a : BeaconState preset fork) : Prop :=
    a.validators = s.validators ∧ a.slot = s.slot ∧
      a.previousEpochParticipation = s.previousEpochParticipation ∧
      a.currentEpochParticipation = s.currentEpochParticipation ∧
      ∀ pq : .pq ≤ fork, a.attesterRecords pq = s.attesterRecords pq
  have putBalance {a : BeaconState preset fork} {i : Nat} {inside} {value : Gwei}
      (reads : Reads a) : Reads (a.putBalance i inside value) := reads
  -- Up to the pending consolidations, from PQ, no active, unslashed validator can withdraw yet.
  refine ((epochBalanceReplay_trace ok).induction_on
    (fun rest b => rest <:+ EpochStage.prefixStages ∧ Holds b ∧
      (EpochStage.reserveRewards ∈ rest → Reads b.1) ∧
      (.pq ≤ fork → EpochStage.pendingConsolidations ∈ rest → ActiveNotWithdrawable b.1))
    ⟨List.suffix_refl _, ⟨initial, by simp [EventsBounded], indexable⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun pq _ => (settled pq).2⟩ ?_).2.1.2.1
  intro k rest pre after step ⟨tail, held, ready, fixed⟩
  have member : k ∈ EpochStage.prefixStages := tail.subset List.mem_cons_self
  refine ⟨(List.suffix_cons k rest).trans tail, ?_, fun later => ?_, fun pq later => ?_⟩
  rotate_left
  · -- Only justification, inactivity and the rewards run before the reserve stage.
    have reads := ready (List.mem_cons_of_mem k later)
    simp only [EpochStage.prefixStages, List.suffix_cons_iff, List.cons.injEq,
      List.suffix_nil, reduceCtorEq, or_false] at tail
    rcases tail with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, or_self] at later <;>
      simp only [epochReplayAction] at step
    · simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨justified, justifiedOk, rfl⟩ := step
      obtain ⟨-, -, -, -, -, validators, -, -, previous, current⟩ :=
        processJustificationAndFinalization_keeps justifiedOk
      have records : ∀ pq : .pq ≤ fork,
          justified.attesterRecords pq = pre.1.attesterRecords pq := by
        obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
        · exact fun _ => rfl
        · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
          exact fun _ => by rw [← rest]
      exact ⟨validators.trans reads.1,
        (processJustificationAndFinalization_slot justifiedOk).trans reads.2.1,
        previous.trans reads.2.2.1, current.trans reads.2.2.2.1,
        fun pq => (records pq).trans (reads.2.2.2.2 pq)⟩
    · split at step
      · simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨scored, scoredOk, rfl⟩ := step
        rw [processInactivityUpdates_frame scoredOk]
        exact reads
      · cases step; exact reads
    · exact replayRewards_induction (fun p => Reads p.1)
        (fun prior raised => by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at raised
          obtain ⟨_, -, _, raisedOk, rfl⟩ := raised
          obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
          exact putBalance prior)
        (fun _ prior lowered => by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at lowered
          obtain ⟨_, -, _, loweredOk, rfl⟩ := lowered
          obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
          exact putBalance prior) reads step
  · -- Each stage before the pending consolidations keeps the order.
    have prior := fixed pq (List.mem_cons_of_mem k later)
    have viaEdge {k : EpochStage} {a b : BeaconState preset fork}
        (edge : EpochStage.Edge config checks k a b)
        (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
          (.pq ≤ fork → k ≠ .pendingConsolidations))
        (held : ActiveNotWithdrawable a) (seats : k ≠ .seats := by decide) :
        ActiveNotWithdrawable b :=
      ActiveNotWithdrawable.of_validators (edge.validators_eq other fun _ => seats) edge.slot_eq
        held
    cases k <;> simp only [epochReplayAction] at step
    case justification =>
      simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨b, bOk, rfl⟩ := step
      exact viaEdge (k := .justification) bOk ⟨nofun, nofun, nofun, fun _ => nofun⟩ prior
    case inactivity =>
      split at step
      · rename_i altair
        simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨b, bOk, rfl⟩ := step
        exact viaEdge (k := .inactivity) (by simpa [EpochStage.Edge, altair] using bOk)
          ⟨nofun, nofun, nofun, fun _ => nofun⟩ prior
      · cases step; exact prior
    case rewards =>
      have kept := replayRewards_induction
        (fun p => p.1.validators = pre.1.validators ∧ p.1.slot = pre.1.slot)
        (fun prior raised => by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at raised
          obtain ⟨_, -, _, raisedOk, rfl⟩ := raised
          obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
          exact prior)
        (fun _ prior lowered => by
          simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at lowered
          obtain ⟨_, -, _, loweredOk, rfl⟩ := lowered
          obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
          exact prior) ⟨rfl, rfl⟩ step
      exact ActiveNotWithdrawable.of_validators kept.1 kept.2 prior
    case reserveRewards =>
      simp only [pq, ↓reduceDIte, recordBalance, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at step
      obtain ⟨_, -, b, bOk, rfl⟩ := step
      exact viaEdge (k := .reserveRewards) (by simpa [EpochStage.Edge, pq] using bOk)
        ⟨nofun, nofun, nofun, fun _ => nofun⟩ prior
    case registry =>
      simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨b, bOk, rfl⟩ := step
      exact (activeNotWithdrawable_processRegistryUpdates pq (settled pq).1 bOk).2 prior
    case slashings =>
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, -, b, bOk, rfl⟩ := step
      exact viaEdge (k := .slashings) bOk ⟨nofun, nofun, nofun, fun _ => nofun⟩ prior
    case eth1Reset =>
      split at step
      · rename_i before
        simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨b, bOk, rfl⟩ := step
        exact viaEdge (k := .eth1Reset) (by simpa [EpochStage.Edge, before] using bOk)
          ⟨nofun, nofun, nofun, fun _ => nofun⟩ prior
      · cases step; exact prior
    case pendingDeposits =>
      split at step
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨deposited, depositedOk, rfl⟩ := step
        exact (activeNotWithdrawable_processPendingDepositsAtFork pq depositedOk).2 prior
      · cases step; exact prior
    case pendingConsolidations | seats =>
      -- Only the seat pass follows the pending consolidations, and nothing follows it.
      simp [EpochStage.prefixStages, List.suffix_cons_iff] at tail
      subst tail
      simp at later
    all_goals simp [EpochStage.prefixStages] at member
  cases k <;> simp only [epochReplayAction] at step
  case reserveRewards =>
    split at step
    · rename_i pq
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨⟨credit, debit⟩, limitOk, reserved, reservedOk, rfl⟩ := step
      simp only [Prod.mk.injEq] at limitOk
      obtain ⟨rfl, rfl⟩ := limitOk
      -- The reserve stage reads the totals and the flags of `s`.
      obtain ⟨validators, slot, previous, current, records⟩ := ready List.mem_cons_self
      obtain ⟨active, totals, participating, previousEpoch, -⟩ :=
        reserveReads_congr (config := config) validators records slot previous current
      have bounds := reserveRewards_event_bounds (pq := pq)
        (fun total totalOk altair flagIndex indices balance listed summed =>
          signed pq total (active ▸ totalOk) altair flagIndex indices balance
            (by rw [← participating, ← previousEpoch]; exact listed)
            (by rw [← totals]; exact summed)) reservedOk
      have frame := processReserveRewards_rel MutatorFrame MutatorFrame.refl
        (fun one two => one.trans two)
        (fun raised => mutatorEpochFrameLaws.increaseBalance raised) reservedOk
      exact ⟨frame.balancesMatch held.1, eventsBounded_append held.2.1
        (single _ bounds.1 bounds.2), frame.registryIndexable held.2.2⟩
    · cases step; exact held
  case justification =>
    exact carry (fun _ _ ok => balancesMatch_of_sameSizes
      (sameSizes_processJustificationAndFinalization ok))
      (fun _ _ ok fit => by
        unfold BeaconState.RegistryIndexable at fit ⊢
        rw [(sameSizes_processJustificationAndFinalization ok).1]
        exact fit) held step
  case inactivity =>
    split at step
    · exact carry (fun _ _ ok => (frame_processInactivityUpdates ok).balancesMatch)
        (fun _ _ ok => (frame_processInactivityUpdates ok).registryIndexable) held step
    · cases step; exact held
  case rewards =>
    exact ⟨replayRewards_matches held.1 step, replayRewards_bounded held.2.1 step,
      replayRewards_indexable held.2.2 step⟩
  case registry =>
    exact carry (fun _ _ ok => (frame_processRegistryUpdates ok).balancesMatch)
      (fun _ _ ok => (frame_processRegistryUpdates ok).registryIndexable) held step
  case slashings =>
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨⟨credit, debit⟩, limitOk, slashed, slashedOk, rfl⟩ := step
    simp only [Prod.mk.injEq] at limitOk
    obtain ⟨limit, limitOk, rfl, rfl⟩ := limitOk
    obtain ⟨limit', limitOk', credits, debits⟩ :=
      delayed_slashing_bounds pre.1 slashed held.2.2 slashedOk
    obtain rfl := Except.ok.inj (limitOk.symm.trans limitOk')
    exact ⟨(frame_processSlashings slashedOk).balancesMatch held.1,
      eventsBounded_append held.2.1 (single _ credits.le debits),
      (frame_processSlashings slashedOk).registryIndexable held.2.2⟩
  case eth1Reset =>
    split at step
    · exact carry (fun _ _ ok => (frame_processEth1DataReset ok).balancesMatch)
        (fun _ _ ok => (frame_processEth1DataReset ok).registryIndexable) held step
    · cases step; exact held
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, depositedOk, rfl⟩ := step
      have bounds := pending_deposit_bound_atFork pre.1 deposited held.1 electra depositedOk
      exact ⟨(mutatorEpochFrameLaws.processPendingDepositsAtFork depositedOk).balancesMatch held.1,
        eventsBounded_append held.2.1 (single _ bounds.2 bounds.1.le),
        (mutatorEpochFrameLaws.processPendingDepositsAtFork depositedOk).registryIndexable held.2.2⟩
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, consolidatedOk, rfl⟩ := step
      have bounds := consolidation_transfer_bound pre.1 consolidated electra
        (fun pq => fixed pq List.mem_cons_self) consolidatedOk
      exact ⟨(frame_processPendingConsolidations consolidatedOk).balancesMatch held.1,
        eventsBounded_append held.2.1 (single _ bounds.1 bounds.2),
        (frame_processPendingConsolidations consolidatedOk).registryIndexable held.2.2⟩
    · cases step; exact held
  case seats =>
    -- The seat pass keeps the sizes and records nothing.
    exact carry (fun _ _ ok => balancesMatch_of_sameSizes
        (EpochStage.Edge.seats_sameSizes (EpochStage.action_cases.mp ok)))
      (fun _ _ ok fit => by
        unfold BeaconState.RegistryIndexable at fit ⊢
        rw [(EpochStage.Edge.seats_sameSizes (EpochStage.action_cases.mp ok)).1]
        exact fit) held step
  all_goals simp [EpochStage.prefixStages] at member

private theorem deposit_bounds {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch s) (before : fork < .hegota) (deposit : Deposit)
    (ok : processDeposit config checks before s deposit = .ok t) :
    balanceCredits s t ≤ (if fork < .pectra then deposit.data.amount.toNat else 0) ∧
      balanceDebits s t ≤ 0 := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  let site := { s with eth1DepositIndex := fun _ => next }
  have matchedSite : BalancesMatch site := matched
  change applyDeposit config checks site _ _ _ _ = .ok t at applied
  rcases applyDeposit_cases applied with
    unchanged | ⟨electra, u, _, added, -, rfl⟩ | ⟨early, applied⟩
  · subst unchanged
    simp [balanceCredits, balanceDebits, actualBalanceAt, site]
  · have notEarly : ¬ fork < .pectra := Nat.not_lt.mpr electra
    simp only [notEarly, ↓reduceIte]
    rcases added with rfl | ⟨-, add⟩
    · simp [balanceCredits, balanceDebits, actualBalanceAt, site]
    have balances := (addValidatorToRegistry_push add matchedSite).2
    have point (j : Nat) : actualBalanceAt ⟨fork, u⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
      simp only [actualBalanceAt, balances, site, Array.getElem?_push]
      split <;> simp_all
    have zero : balanceCredits s u = 0 ∧ balanceDebits s u = 0 := by
      simp [balanceCredits, balanceDebits, point]
    exact ⟨zero.1.le, zero.2.le⟩
  · have early : fork < .pectra := early
    have bounds := deposit_credit_bound site t matchedSite _ applied
    simpa only [early, ↓reduceIte, balanceCredits, balanceDebits, actualBalanceAt, site]
      using And.intro bounds.2 bounds.1.le

/-- A sync aggregate credits and debits at most the committee size times a reward and its share. -/
theorem sync_bounds_combined {fork : Fork} {s t : BeaconState preset fork}
    (during : .altair ≤ fork ∧ fork < .pq) (aggregate : SyncAggregate preset)
    (ok : processSyncAggregate config checks s during aggregate = .ok t) :
    ∃ reward proposer,
      syncParticipantReward s = .ok reward ∧
      liftAccessor (liftArith (do
        Uint64.divChecked (← Uint64.mulChecked reward PROPOSER_WEIGHT)
          (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT))) = Except.ok proposer ∧
      balanceCredits s t ≤
        preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) ∧
      balanceDebits s t ≤ preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat ∧
      balanceCredits s t + balanceDebits s t ≤
        preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have folded := run.nextOk
  refine ⟨run.reward, run.proposerReward, run.rewardOk, run.proposerRewardOk, ?_⟩
  have fold (xs : List (ValidatorIndex × Bool)) (s t : BeaconState preset fork)
      (proposerIndex : Except AccessorError ValidatorIndex)
      (ok : xs.foldlM (applySyncReward run.reward run.proposerReward proposerIndex) s = .ok t) :
      t.balances.data.size = s.balances.data.size ∧
      balanceCredits s t ≤ xs.length * (run.reward.toNat + run.proposerReward.toNat) ∧
      balanceDebits s t ≤ xs.length * run.reward.toNat ∧
      balanceCredits s t + balanceDebits s t ≤
        xs.length * (run.reward.toNat + run.proposerReward.toNat) := by
    induction xs generalizing s with
    | nil => cases ok; simp [balanceCredits, balanceDebits]
    | cons x xs ih =>
      obtain ⟨u, one, rest⟩ := bind_ok_iff.mp ok
      have bounds := sync_reward_bounds s u run.reward run.proposerReward proposerIndex x one
      have sizes : u.balances.data.size = s.balances.data.size :=
        (sameSizes_applySyncReward one).2
      have tail := ih u rest
      have triangle := And.intro (credits_triangle s u t tail.1) (debits_triangle s u t sizes.symm)
      refine ⟨tail.1.trans sizes, ?_, ?_, ?_⟩ <;>
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;>
        split_ifs at bounds <;> omega
  have bounds := fold _ s run.next _ (by simpa only [← Array.foldlM_toList] using folded)
  have length : (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList.length ≤
      preset.SYNC_COMMITTEE_SIZE.toNat := by
    simp only [Array.length_toList, Array.size_zip]
    exact (Nat.min_le_right _ _).trans (by simp)
  exact ⟨bounds.2.1.trans (Nat.mul_le_mul_right _ length),
    bounds.2.2.1.trans (Nat.mul_le_mul_right _ length),
    bounds.2.2.2.trans (Nat.mul_le_mul_right _ length)⟩

/-- A proposer slashing moves balances within the limits of its proposer. -/
theorem proposer_slashing_bounds {fork : Fork} {s t : BeaconState preset fork}
    (sl : ProposerSlashing fork) (ok : processProposerSlashing config checks s sl = .ok t) :
    ∃ credit debit,
      slashingLimits [sl.signedHeader1.message.proposerIndex] s = .ok (credit, debit) ∧
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  have slashed := slashValidator_of_processProposerSlashing ok
  have bounds := initial_slashing_bounds s t _ none _ run.proposerOk slashed
  refine ⟨_, _, ?_, bounds.2, bounds.1⟩
  simp [slashingLimits, run.proposerOk, run.slashable, List.mapM_cons, List.mapM_nil, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Slashing a validator keeps the record of every other validator. -/
private theorem getValidator_slashValidator_of_ne {fork : Fork} {s t : BeaconState preset fork}
    {index other : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) (distinct : other ≠ index) :
    getValidator t other = getValidator s other := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  -- The balance steps and the last step keep the registry in which the validator is marked.
  have same : t.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.lastOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  rw [getValidator_of_validators_eq same, getValidator_setValidator_of_ne run.markedOk distinct]
  obtain ⟨_, _, ⟨_, exited⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok run.exitedOk
  · rw [exited]
  · rw [getValidator_setValidator_of_ne set distinct,
      getValidator_of_validators_eq (exitQueue_validators_removed queue).1]

/-- The limits of a slashing read only the records of its indices and the current epoch. -/
private theorem slashingLimits_congr {fork : Fork} {s t : BeaconState preset fork}
    {indices : List ValidatorIndex} (same : ∀ j ∈ indices, getValidator t j = getValidator s j)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) :
    slashingLimits indices t = slashingLimits indices s := by
  have mapped : indices.mapM (getValidator t) = indices.mapM (getValidator s) := by
    induction indices with
    | nil => rfl
    | cons j js ih =>
      simp only [List.mapM_cons, same j List.mem_cons_self,
        ih fun k member => same k (List.mem_cons_of_mem j member)]
  simp only [slashingLimits, mapped, epoch]

/-- The limits of a slashing add the limits of its first index, if it is slashable. -/
private theorem slashingLimits_cons {fork : Fork} {s : BeaconState preset fork}
    {index : ValidatorIndex} {indices : List ValidatorIndex} {v : Validator}
    (read : getValidator s index = .ok v) {credit debit : Nat}
    (rest : slashingLimits indices s = .ok (credit, debit)) :
    slashingLimits (index :: indices) s = .ok
      ((if isSlashableValidator v (getCurrentEpoch s) then v.effectiveBalance.toNat /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
        else 0) + credit,
      (if isSlashableValidator v (getCurrentEpoch s) then v.effectiveBalance.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
        else 0) + debit) := by
  simp only [slashingLimits, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at rest ⊢
  obtain ⟨validators, found, rest⟩ := rest
  refine ⟨v :: validators, by simp [List.mapM_cons, read, found, bind, Except.bind, pure,
    Except.pure], ?_⟩
  simp only [Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  by_cases slashable : isSlashableValidator v (getCurrentEpoch s) = true <;>
    simp [slashable]

/-- An attester slashing moves balances within the limits of its indices.

It marks each slashable index slashed. -/
theorem attester_slashing_bounds {fork : Fork} {s t : BeaconState preset fork}
    (sl : AttesterSlashing preset fork)
    (ok : processAttesterSlashing config checks s sl = .ok t) :
    ∃ credit debit, slashingLimits (slashingIndices sl) s = .ok (credit, debit) ∧
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit ∧
      ∀ i ∈ slashingIndices sl, ∀ v, getValidator s i = .ok v →
        isSlashableValidator v (getCurrentEpoch s) = true → slashedFlag t i = .ok true := by
  -- The indices are distinct, so each step reads its own record as it was at the input.
  have fold (indices : List ValidatorIndex) (distinct : indices.Nodup)
      (s t : BeaconState preset fork) (flag last : Bool)
      (ok : indices.foldlM (slashIfSlashable config) (s, flag) = .ok (t, last)) :
      ∃ credit debit, slashingLimits indices s = .ok (credit, debit) ∧
        balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit ∧
        t.balances.data.size = s.balances.data.size ∧
        ∀ i ∈ indices, ∀ v, getValidator s i = .ok v →
          isSlashableValidator v (getCurrentEpoch s) = true → slashedFlag t i = .ok true := by
    induction indices generalizing s flag with
    | nil =>
      cases ok
      exact ⟨0, 0, by simp [slashingLimits, liftAccessor, Except.mapError, pure,
        Except.pure, bind, Except.bind], by simp [balanceCredits],
        by simp [balanceDebits], rfl, by simp⟩
    | cons i indices ih =>
      obtain ⟨absent, distinct⟩ := List.nodup_cons.mp distinct
      obtain ⟨⟨u, flag'⟩, one, rest⟩ := bind_ok_iff.mp ok
      obtain ⟨run, cases⟩ := slashIfSlashable_cases one
      have read := run.validatorOk
      -- One step pays at most the limits of its index, and keeps the other records.
      have oneFacts :
          balanceCredits s u ≤ (if isSlashableValidator run.validator (getCurrentEpoch s) then
            run.validator.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
            else 0) ∧
          balanceDebits s u ≤ (if isSlashableValidator run.validator (getCurrentEpoch s) then
            run.validator.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
            else 0) ∧
          u.balances.data.size = s.balances.data.size ∧
          (∀ j ∈ indices, getValidator u j = getValidator s j) ∧
          getCurrentEpoch u = getCurrentEpoch s ∧
          (isSlashableValidator run.validator (getCurrentEpoch s) = true →
            slashedFlag u i = .ok true) := by
        rcases cases with ⟨slashable, slashed, -⟩ | ⟨unslashable, rfl, -⟩
        · have bounds := initial_slashing_bounds s _ i none _ read slashed
          simp only [slashable, ↓reduceIte]
          refine ⟨bounds.2, bounds.1, (sameSizes_slashValidator slashed).2,
            fun j member => getValidator_slashValidator_of_ne slashed
              fun same => absent (same ▸ member), ?_, fun _ =>
                (slashValidator_slashedFlag slashed).1⟩
          unfold getCurrentEpoch
          rw [(frame_slashValidator slashed).slot]
        · exact ⟨by simp [balanceCredits], by simp [balanceDebits], rfl, fun _ _ => rfl,
            rfl, by simp [unslashable]⟩
      obtain ⟨credits₁, debits₁, sizes₁, same, epoch, marked⟩ := oneFacts
      obtain ⟨credit, debit, limits, credits, debits, sizes, support⟩ := ih distinct u flag' rest
      rw [slashingLimits_congr same epoch] at limits
      have triangle :=
        And.intro (credits_triangle s u t sizes) (debits_triangle s u t sizes₁.symm)
      refine ⟨_, _, slashingLimits_cons read limits, by omega, by omega, sizes.trans sizes₁, ?_⟩
      intro j member w found slashable
      rcases List.mem_cons.mp member with rfl | member
      · cases Except.ok.inj (read.symm.trans found)
        exact (foldlM_slashIfSlashable indices rest).2.1 j (marked slashable)
      · exact support j member w ((same j member).trans found) (by rwa [epoch])
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  have distinct : (slashingIndices sl).Nodup :=
    (sortedSet_sorted _).imp fun less => UInt64.ne_of_lt less
  obtain ⟨credit, debit, limits, credits, debits, _, support⟩ :=
    fold _ distinct s t false true folded
  exact ⟨credit, debit, limits, credits, debits, support⟩

private theorem slashingLimits_supported {fork : Fork} {s t : BeaconState preset fork}
    {indices : List ValidatorIndex} {credit debit : Nat} (distinct : indices.Nodup)
    (limits : slashingLimits indices s = .ok (credit, debit))
    (support : ∀ i ∈ indices, ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true → slashedFlag t i = .ok true) :
    credit ≤ ∑ i ∈ Finset.range s.validators.data.size,
      if !(s.validators.data[i]?.map (·.slashed)).getD true &&
          (t.validators.data[i]?.map (·.slashed)).getD false then
        effectiveAt ⟨fork, s⟩ i /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
  let weight (i : Nat) := if !(s.validators.data[i]?.map (·.slashed)).getD true &&
      (t.validators.data[i]?.map (·.slashed)).getD false then effectiveAt ⟨fork, s⟩ i /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0
  have bounded : credit ≤ (indices.map fun i => weight i.toNat).sum := by
    induction indices generalizing credit debit with
    | nil =>
      simp [slashingLimits, liftAccessor, Except.mapError, pure, Except.pure,
        bind, Except.bind] at limits
      simp [limits.1]
    | cons i rest ih =>
      have parsed := limits
      simp only [slashingLimits, List.mapM_cons, bind_ok_iff, liftAccessor_ok,
        pure, Except.pure, Except.ok.injEq] at parsed
      obtain ⟨validators, ⟨v, read, vs, reads, rfl⟩, value⟩ := parsed
      have tail : slashingLimits rest s = .ok
          (((vs.filter fun v => isSlashableValidator v (getCurrentEpoch s)).map fun v =>
            v.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat).sum,
           ((vs.filter fun v => isSlashableValidator v (getCurrentEpoch s)).map fun v =>
            v.effectiveBalance.toNat /
              (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat).sum)
          := by
        simp [slashingLimits, reads, liftAccessor, Except.mapError]
      have restBound := ih (List.nodup_cons.mp distinct).2 tail
        (fun j mem => support j (List.mem_cons_of_mem i mem))
      have computed := slashingLimits_cons read tail
      cases Except.ok.inj (limits.symm.trans computed)
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ restBound
      split
      · rename_i slashable
        have flag := support i List.mem_cons_self v read slashable
        have found := getValidator_eq_ok_iff.mp read
        have marked : (t.validators.data[i.toNat]?.map (·.slashed)).getD false = true := by
          unfold slashedFlag at flag
          cases located : getValidator t i with
          | error err => simp [located, Except.map] at flag
          | ok w =>
            have marked : w.slashed = true := by simpa [located, Except.map] using flag
            simp [getValidator_eq_ok_iff.mp located, marked]
        have unmarked : v.slashed = false := by
          simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
          exact slashable.1.1
        simp [weight, found, marked, unmarked, effectiveAt]
      · exact Nat.zero_le _
  have unique : (indices.map UInt64.toNat).Nodup :=
    distinct.map (fun _ _ equal => UInt64.toNat_inj.mp equal)
  have mapped : (indices.map fun i => weight i.toNat) =
      (indices.map UInt64.toNat).map weight := by simp
  rw [mapped, ← List.sum_toFinset _ unique] at bounded
  apply bounded.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i member
    obtain ⟨index, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have parsed := limits
    simp only [slashingLimits, bind_ok_iff, liftAccessor_ok] at parsed
    obtain ⟨validators, reads, _⟩ := parsed
    obtain ⟨v, read⟩ := mapM_ok_of_mem reads index mem
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  · intros; exact Nat.zero_le _

/-- A slashing's credit limit is supported by the indices it newly slashes. -/
theorem slashingLimits_support {fork : Fork} {s t : BeaconState preset fork}
    {indices : List ValidatorIndex} {credit debit : Nat}
    (site : (∃ sl : ProposerSlashing fork, indices = [sl.signedHeader1.message.proposerIndex] ∧
      processProposerSlashing config checks s sl = .ok t) ∨
      (∃ sl : AttesterSlashing preset fork, indices = slashingIndices sl ∧
        processAttesterSlashing config checks s sl = .ok t))
    (limits : slashingLimits indices s = .ok (credit, debit)) :
    credit ≤ ∑ i ∈ Finset.range s.validators.data.size,
      if !(s.validators.data[i]?.map (·.slashed)).getD true &&
          (t.validators.data[i]?.map (·.slashed)).getD false then effectiveAt ⟨fork, s⟩ i /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
  rcases site with ⟨sl, rfl, ok⟩ | ⟨sl, rfl, ok⟩
  · apply slashingLimits_supported (by simp) limits
    intro i member v read slashable
    obtain rfl := List.mem_singleton.mp member
    exact processProposerSlashing_slashed ok
  · apply slashingLimits_supported
      ((sortedSet_sorted _).imp fun less => UInt64.ne_of_lt less) limits
    exact (attester_slashing_bounds sl ok).choose_spec.choose_spec.2.2.2

private theorem consolidation_request_bounds {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (request : ConsolidationRequest)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    balanceCredits s t ≤ 0 ∧ balanceDebits s t ≤
      (match findValidatorByPubkey s request.sourcePubkey with
      | none => 0
      | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  have unchanged (same : t.balances = s.balances) : balanceCredits s t ≤ 0 ∧
      balanceDebits s t ≤ (match findValidatorByPubkey s request.sourcePubkey with
        | none => 0
        | some i => actualBalanceAt ⟨fork, s⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    simp [balanceCredits, balanceDebits, actualBalanceAt, same]
  rcases consolidationRequest_cases ok with rfl | ⟨index, _, switch, ok⟩ |
    ⟨_, _, _, _, _, queued⟩
  · exact unchanged rfl
  · obtain ⟨i, found, value⟩ := Option.map_eq_some_iff.mp switch.first
    rcases switchToCompoundingValidator_run_or_credentials ok with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr =>
      obtain ⟨_, switched⟩ := setValidator_ok rWrite
      exact unchanged (by rw [switched]; rfl)
    obtain ⟨queue, _⟩ := queueExcessActiveBalance_steps run.queuedOk
    have bounds := excess_queue_debit run.switched run.result electra index queue.balance
      queue.balanceOk run.queuedOk
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    -- The new credentials keep the balances.
    have kept : run.switched.balances = s.balances := by
      rw [switched]
      rfl
    have actual : actualBalanceAt ⟨fork, s⟩ i.val = queue.balance.toNat := by
      have read := getBalance_eq_ok_iff.mp queue.balanceOk
      rw [kept, ← value] at read
      simp [actualBalanceAt, read]
    rw [found]
    dsimp only
    rw [actual]
    simpa only [balanceCredits, balanceDebits, actualBalanceAt, kept] using
      And.intro bounds.1.le bounds.2
  · exact unchanged (queueConsolidation_balances queued)

/-- A withdrawal request keeps the balances. -/
theorem coverage_withdrawal_request {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t.balances = s.balances := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq exited).1
  · exact (requestPartialWithdrawal_kept withdrawn).2.1

/-- From Gloas, the withdrawals and the bid credit nothing and debit at most their limit. -/
private theorem gloas_execution_bounds {fork : Fork} {s t : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ debit, gloasWithdrawalLimits gloas s = .ok (0, debit) ∧
      balanceCredits s t ≤ 0 ∧ balanceDebits s t ≤ debit := by
  simp only [processBlockExecution, gloas, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨withdrawn, withdrawnOk, bidOk⟩ := ok
  -- The bid writes only the payments and the latest bid.
  obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bidOk
  unfold gloasWithdrawalLimits
  simp only [processWithdrawals, gloas, ↓reduceDIte] at withdrawnOk
  by_cases full : isParentBlockFull s gloas = true
  · simp only [full, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at withdrawnOk
    obtain ⟨expected, expectedOk, applied⟩ := withdrawnOk
    obtain ⟨v, appliedOk, balances, _⟩ := applyExpectedWithdrawals_balances applied
    have bounds := withdrawal_debit_bound s v expected.withdrawals appliedOk
    -- From Gloas a withdrawal to a builder debits nothing.
    simp only [gloas, decide_true, Bool.true_and] at bounds
    refine ⟨((expected.withdrawals.toList.filter fun w => !isBuilderIndex w.validatorIndex).map
      fun w => w.amount.toNat).sum, by simp only [full, ↓reduceIte, expectedOk, bind,
      Except.bind, pure, Except.pure], ?_, ?_⟩
    · simpa only [balanceCredits, actualBalanceAt, balances] using bounds.1.le
    · simpa only [balanceDebits, actualBalanceAt, balances] using bounds.2
  · -- After an empty parent no withdrawal runs.
    simp only [full, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at withdrawnOk
    subst withdrawnOk
    refine ⟨0, by simp [full, pure, Except.pure], ?_, ?_⟩ <;>
      simp [balanceCredits, balanceDebits, actualBalanceAt]

private def ReplayBounded {fork : Fork} (pre : BalanceReplay preset fork) : Prop :=
  BalancesMatch pre.1 ∧ EventsBounded pre.2

private theorem carryBalance_bounded {fork : Fork}
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
    {pre post : BalanceReplay preset fork} (initial : ReplayBounded pre)
    (ok : carryBalance action pre = .ok post) : ReplayBounded post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, afterOk, rfl⟩ := ok
  exact ⟨preserves pre.1 after afterOk initial.1, initial.2⟩

private theorem recordBalance_matched {fork : Fork} (source : BalanceSource)
    (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
    (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
    (bound : ∀ s t credit debit, BalancesMatch s →
      limits s = .ok (credit, debit) → action s = .ok t →
      balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
    {pre post : BalanceReplay preset fork} (initial : ReplayBounded pre)
    (ok : recordBalance source limits action pre = .ok post) : ReplayBounded post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := ok
  refine ⟨preserves pre.1 after actionOk initial.1, eventsBounded_append initial.2 ?_⟩
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact bound pre.1 after credit debit initial.1 limitOk actionOk

/-- From Gloas, the replay of a parent payload keeps a bounded replay bounded.

Each consolidation request credits nothing and debits at most the excess of its source. -/
private theorem parentBalanceReplay_bounded {fork : Fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (initial : ReplayBounded pre)
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    ReplayBounded post := by
  refine ⟨(frame_processParentExecutionPayload (parentBalanceReplay_parent ok)).balancesMatch
    initial.1, ?_⟩
  unfold parentBalanceReplay at ok
  obtain ⟨parented, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact initial.2
  -- The carries keep the events, and each request records one bounded event.
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at carriedOk last
  obtain ⟨middle, -, rfl⟩ := carriedOk
  obtain ⟨_, -, rfl⟩ := last
  refine foldlM_ok_invariant (b := (middle, pre.2)) (b' := recorded)
    (fun p : BalanceReplay preset fork => EventsBounded p.2)
    (fun _ request _ h step => ?_) initial.2 recordedOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨⟨credit, debit⟩, limitOk, after, actionOk, rfl⟩ := step
  refine eventsBounded_append h ?_
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  cases limitOk
  exact consolidation_request_bounds _ request actionOk

/-- A recorded proposer slashing keeps a bounded replay bounded. -/
private theorem replayBounded_proposer {fork : Fork} {pre post : BalanceReplay preset fork}
    (sl : ProposerSlashing fork) (initial : ReplayBounded pre)
    (ok : recordBalance .slashings (slashingLimits [sl.signedHeader1.message.proposerIndex])
      (processProposerSlashing config checks · sl) pre = .ok post) : ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processProposerSlashing ok).balancesMatch)
    _ initial ok
  intro s t credit debit _ limits action
  obtain ⟨credit', debit', limits', bounds⟩ := proposer_slashing_bounds sl action
  cases Except.ok.inj (limits.symm.trans limits')
  exact bounds

/-- A recorded attester slashing keeps a bounded replay bounded. -/
private theorem replayBounded_attester {fork : Fork} {pre post : BalanceReplay preset fork}
    (sl : AttesterSlashing preset fork) (initial : ReplayBounded pre)
    (ok : recordBalance .slashings (slashingLimits (slashingIndices sl))
      (processAttesterSlashing config checks · sl) pre = .ok post) : ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processAttesterSlashing ok).balancesMatch)
    _ initial ok
  intro s t credit debit _ limits action
  obtain ⟨credit', debit', limits', bounds⟩ := attester_slashing_bounds sl action
  cases Except.ok.inj (limits.symm.trans limits')
  exact ⟨bounds.1, bounds.2.1⟩

/-- A recorded attestation keeps a bounded replay bounded. -/
private theorem replayBounded_attestation {fork : Fork} {pre post : BalanceReplay preset fork}
    {parent : Slot} (att : Attestation preset fork) (initial : ReplayBounded pre)
    (ok : recordBalance .rewards (fun site => do
        return (← attestationCredit config site att parent, 0))
      (processAttestation config checks · parent att) pre = .ok post) :
    ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processAttestation ok).balancesMatch)
    _ initial ok
  intro site t credit debit _ limits action
  obtain ⟨credit', limits', debits, credits⟩ := attestation_proposer_bound site t att parent action
  simp only [limits', bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at limits
  rcases limits with ⟨rfl, rfl⟩
  exact ⟨credits, debits.le⟩

/-- A recorded sync aggregate keeps a bounded replay bounded. -/
private theorem replayBounded_sync {fork : Fork} {pre post : BalanceReplay preset fork}
    {during : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset}
    (initial : ReplayBounded pre)
    (ok : recordBalance .sync syncAggregateLimits
      (processSyncAggregate config checks · during aggregate) pre = .ok post) :
    ReplayBounded post := by
  apply recordBalance_matched _ _ _ (fun _ _ ok => (frame_processSyncAggregate ok).balancesMatch)
    _ initial ok
  intro site t credit debit _ limits action
  obtain ⟨reward, proposer, rewardOk, proposerOk, credits, debits, -⟩ :=
    sync_bounds_combined _ _ action
  rw [syncAggregateLimits, rewardOk] at limits
  dsimp only [bind, Except.bind] at limits
  have shared : syncProposerReward reward = .ok proposer := proposerOk
  rw [shared] at limits
  simp only [pure, Except.pure, Except.ok.injEq] at limits
  cases limits
  exact ⟨credits, debits⟩

/-- Every event of a block replay is bounded by its recorded limits. -/
theorem blockBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : EventsBounded post.2 := by
  have before : fork < .hegota := Nat.lt_trans early (by decide)
  have record {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
      (bound : ∀ s t credit debit, BalancesMatch s →
        limits s = .ok (credit, debit) → action s = .ok t →
        balanceCredits s t ≤ credit ∧ balanceDebits s t ≤ debit)
      (initial : ReplayBounded pre) (ok : recordBalance source limits action pre = .ok post) :
      ReplayBounded post := recordBalance_matched _ _ _ preserves bound initial ok
  have deposit {pre post : BalanceReplay preset fork} (dep : Deposit)
      (initial : ReplayBounded pre)
      (ok : recordBalance .deposits
        (fun _ => pure (if fork < .pectra then dep.data.amount.toNat else 0, 0))
        (processDeposit config checks before · dep) pre = .ok post) : ReplayBounded post := by
    apply record (fun _ _ ok => balancesMatch_processDeposit ok) _ initial ok
    intro site t credit debit matched limits action
    cases limits
    exact deposit_bounds matched before dep action
  have excess {pre post : BalanceReplay preset fork} (electra : .pectra ≤ fork)
      (request : ConsolidationRequest) (initial : ReplayBounded pre)
      (ok : recordBalance .excess (fun site => pure (0,
          match findValidatorByPubkey site request.sourcePubkey with
          | none => 0
          | some i => actualBalanceAt ⟨fork, site⟩ i.val - preset.MIN_ACTIVATION_BALANCE.toNat))
        (processConsolidationRequest config · electra request) pre = .ok post) :
      ReplayBounded post := by
    apply record (fun _ _ ok =>
      balancesMatch_of_sameSizes (sameSizes_processConsolidationRequest ok)) _ initial ok
    intro site t credit debit _ limits action
    cases limits
    exact consolidation_request_bounds electra request action
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedBound := carryBalance_bounded _
    (fun _ _ ok => (frame_processBlockHeader ok).balancesMatch)
    ⟨matched, by simp [EventsBounded]⟩ headerOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at ok
    obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
    have executedBound : ReplayBounded executed := by
      apply record (fun _ _ ok => (frame_processBlockExecution ok).balancesMatch) _
        headedBound executionOk
      intro site t credit debit _ limits action
      obtain ⟨debit', limits', credits, debits⟩ := execution_bounds early engine block.body
        bellatrix action
      cases Except.ok.inj (limits.symm.trans limits')
      exact ⟨credits, debits⟩
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at ok
    have rest := ok
    have executedBound := headedBound
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoBound := carryBalance_bounded _
      (fun _ _ ok => (frame_processRandao ok).balancesMatch) executedBound randaoOk
    have votedBound := carryBalance_bounded _
      (fun _ _ ok => (frame_processEth1Data ok).balancesMatch) randaoBound votedOk
    have proposedBound := foldlM_ok_invariant ReplayBounded
      (fun _ sl _ h ok => replayBounded_proposer sl h ok) votedBound proposedOk
    have attestedBound := foldlM_ok_invariant ReplayBounded
      (fun _ sl _ h ok => replayBounded_attester sl h ok) proposedBound attestedOk
    have rewardedBound := foldlM_ok_invariant ReplayBounded
      (fun _ att _ h ok => replayBounded_attestation att h ok) attestedBound rewardedOk
    have depositedBound := foldlM_ok_invariant ReplayBounded
      (fun _ dep _ h ok => deposit dep h ok) rewardedBound depositOk
    have exitedBound := carryBalance_bounded _ (fun _ _ ok h =>
      foldlM_ok_invariant BalancesMatch
        (fun _ _ _ h ok => (frame_processVoluntaryExit ok).balancesMatch h) h
        (by simpa only [← Array.foldlM_toList] using ok)) depositedBound exitOk
    have changedBound := carryBalance_bounded _ (fun _ _ ok h => by
      unfold processBlsToExecutionChanges at ok
      split at ok
      · exact foldlM_ok_invariant BalancesMatch
          (fun _ _ _ h ok => (frame_processBlsToExecutionChange ok).balancesMatch h) h
          (by simpa only [← Array.foldlM_toList] using ok)
      · cases ok; exact h) exitedBound changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have requestedBound : ReplayBounded requested := by
        have depositsBound := carryBalance_bounded _ (fun _ _ ok h =>
          foldlM_ok_invariant BalancesMatch
            (fun _ _ _ h ok => (frame_processDepositRequest ok).balancesMatch h) h
            (by simpa only [← Array.foldlM_toList] using ok)) changedBound depositRequestOk
        have withdrawalsBound := carryBalance_bounded _ (fun _ _ ok h =>
          foldlM_ok_invariant BalancesMatch
            (fun _ _ _ h ok => (frame_processWithdrawalRequest ok).balancesMatch h) h
            (by simpa only [← Array.foldlM_toList] using ok)) depositsBound withdrawalOk
        exact foldlM_ok_invariant ReplayBounded
          (fun _ request _ h ok => excess electra request h ok) withdrawalsBound consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedBound := changedBound
    all_goals
      split at rest
      · exact (replayBounded_sync requestedBound rest).2
      · cases rest
        exact requestedBound.2

/-- From Gloas, every event of a block replay stays within its recorded limits. -/
theorem gloasBlockBalanceReplay_bounded {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : EventsBounded post.2 := by
  have carry {pre post : BalanceReplay preset fork}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (preserves : ∀ s t, action s = .ok t → BalancesMatch s → BalancesMatch t)
      (initial : ReplayBounded pre) (ok : carryBalance action pre = .ok post) :
      ReplayBounded post := carryBalance_bounded _ preserves initial ok
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, ok⟩ := bind_ok_iff.mp ok
  -- Each consolidation request of the parent debits at most the excess of its source.
  have paidBound : ReplayBounded paid :=
    parentBalanceReplay_bounded ⟨matched, by simp [EventsBounded]⟩ paidOk
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedBound := carry (fun _ _ ok => (frame_processBlockHeader ok).balancesMatch)
    paidBound headerOk
  obtain ⟨executed, executionOk, ok⟩ := bind_ok_iff.mp ok
  -- The withdrawals debit at most the expected withdrawals of validators.
  have executedBound : ReplayBounded executed := by
    apply recordBalance_matched _ _ _
      (fun _ _ ok => (frame_processBlockExecution ok).balancesMatch) _ headedBound executionOk
    intro site t credit debit _ limits action
    obtain ⟨debit', limits', bounds⟩ := gloas_execution_bounds gloas action
    cases Except.ok.inj (limits.symm.trans limits')
    exact bounds
  obtain ⟨randao, randaoOk, ok⟩ := bind_ok_iff.mp ok
  have randaoBound := carry (fun _ _ ok => (frame_processRandao ok).balancesMatch)
    executedBound randaoOk
  obtain ⟨voted, votedOk, ok⟩ := bind_ok_iff.mp ok
  -- The vote runs only before Heze.
  have votedBound : ReplayBounded voted := by
    split at votedOk
    · exact carry (fun _ _ ok => (frame_processEth1Data ok).balancesMatch) randaoBound votedOk
    · cases votedOk
      exact randaoBound
  obtain ⟨proposed, proposedOk, ok⟩ := bind_ok_iff.mp ok
  have proposedBound := foldlM_ok_invariant ReplayBounded
    (fun _ sl _ h ok => replayBounded_proposer sl h ok) votedBound proposedOk
  obtain ⟨attested, attestedOk, ok⟩ := bind_ok_iff.mp ok
  have attestedBound := foldlM_ok_invariant ReplayBounded
    (fun _ sl _ h ok => replayBounded_attester sl h ok) proposedBound attestedOk
  obtain ⟨rewarded, rewardedOk, ok⟩ := bind_ok_iff.mp ok
  have rewardedBound := foldlM_ok_invariant ReplayBounded
    (fun _ att _ h ok => replayBounded_attestation att h ok) attestedBound rewardedOk
  -- From PQ the attestations end the block.
  split at ok
  · rename_i before
    obtain ⟨exited, exitOk, ok⟩ := bind_ok_iff.mp ok
    have exitedBound := carry (fun _ _ ok h =>
      foldlM_ok_invariant BalancesMatch
        (fun _ _ _ h ok => (frame_processVoluntaryExit ok).balancesMatch h) h
        (by simpa only [← Array.foldlM_toList] using ok)) rewardedBound exitOk
    obtain ⟨changed, changedOk, ok⟩ := bind_ok_iff.mp ok
    have changedBound := carry (fun _ _ ok h => by
      unfold processBlsToExecutionChanges at ok
      split at ok
      · exact foldlM_ok_invariant BalancesMatch
          (fun _ _ _ h ok => (frame_processBlsToExecutionChange ok).balancesMatch h) h
          (by simpa only [← Array.foldlM_toList] using ok)
      · cases ok; exact h) exitedBound changedOk
    obtain ⟨witnessed, witnessedOk, ok⟩ := bind_ok_iff.mp ok
    -- A payload attestation changes nothing in the state.
    have witnessedBound := carry (fun a b ok h => by
      have same : b = a := foldlM_ok_rel (fun a b : BeaconState preset fork => b = a)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ _ _ ok => processPayloadAttestation_eq ok)
        (by simpa only [← Array.foldlM_toList] using ok)
      exact same ▸ h) changedBound witnessedOk
    exact (replayBounded_sync witnessedBound ok).2
  · cases ok
    exact rewardedBound.2

/-- The fork upgrades of a slot have a replay, and its events are bounded. -/
theorem upgradeBalanceReplay_bounded {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) :
    ∃ events, upgradeBalanceReplay (config := config) (checks := checks) s = .ok events ∧
      EventsBounded events := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp ok
    obtain ⟨rest, replay, bounded⟩ := ih next restOk
    rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, nextOk, bind, Except.bind, replay]
    by_cases crossing : s.fork = .dencun
    · obtain ⟨fork, state⟩ := s
      dsimp only at crossing
      subst fork
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨after, upgraded, rfl⟩ := nextOk
      simp only [↓reduceIte, show Fork.pectra ≤ .pectra from Nat.le_refl _, ↓reduceDIte,
        pure, Except.pure, Except.ok.injEq, exists_eq_left']
      intro event member
      rcases List.mem_cons.mp member with rfl | member
      · have bound := electra_upgrade_debit state after upgraded
        exact ⟨bound.1.le, bound.2⟩
      · exact bounded event member
    · simpa only [crossing, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        exists_eq_left'] using bounded
  | case2 s due =>
    refine ⟨[], ?_, by simp [EventsBounded]⟩
    rw [upgradeBalanceReplay]
    simp [due, pure, Except.pure]

/-- The balance events of a slot, at every fork: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot_any_fork
    {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      advanceSlot config checks x.state = .ok advanced ∧
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      processSlot x.state = .ok cached ∧
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- At a slot that is not the last of its epoch, the slot keeps the balances.
      --
      -- The events are then those of the upgrades.
      ((advanced.balances = cached.balances ∧ events = crossings) ∨
        -- The epoch passes run only at the last slot of an epoch.
        --
        -- They run on the state after the slot processing.
        ∃ middle paid updated recorded,
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- The builder payments follow the replay; they keep the validators and the balances.
          --
          -- Before Gloas they keep the state.
          EpochStage.Edge config checks .payments middle paid ∧
          paid.validators = middle.validators ∧ paid.balances = middle.balances ∧
          (x.fork < .glamsterdam → paid = middle) ∧
          -- The effective-balance updates run on the state after the payments.
          --
          -- They give the validators after the slot.
          processEffectiveBalanceUpdates paid = .ok updated ∧
          advanced.validators = updated.validators ∧ advanced.balances = middle.balances ∧
          events = recorded ++ crossings ∧ ∃ next : Slot,
            next.toNat = x.state.slot.toNat + 1 ∧ advanced.slot = next ∧
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                epochBeforePayments config checks cached = .ok middle) := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨crossings, crossingOk, -⟩ := upgradeBalanceReplay_bounded upgrades
  obtain ⟨run, afterEq⟩ := advanceSlot_steps advanceOk
  have nextOk := run.liftedNextOk
  refine ⟨advanced, run.cached, crossings, advanceOk, upgrades, run.cachedOk, crossingOk, ?_⟩
  obtain ⟨last, epochOk⟩ | ⟨last, same⟩ := epochIfLast_cases run.epochedOk
  · -- The epoch is cut at the payments; the stages before them have a replay.
    obtain ⟨middle, paid, head, paidOk, tail⟩ := processEpoch_cut .payments epochOk
    rw [stagesBefore_payments] at head
    obtain ⟨recorded, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
    have recordOk : epochBalanceReplay (config := config) (checks := checks) run.cached =
        .ok (middle, recorded) := EpochTrace.run_ok_iff.mpr replay
    have cutOk : epochBeforePayments config checks run.cached = .ok middle :=
      (epochBeforePayments_eq_run config checks run.cached).trans (EpochTrace.run_ok_iff.mpr head)
    -- The payments change only the builder queues, and nothing before Gloas.
    have paidEdge := EpochStage.action_cases.mp paidOk
    have paidSame : paid.validators = middle.validators ∧ paid.balances = middle.balances ∧
        (x.fork < .glamsterdam → paid = middle) := by
      simp only [EpochStage.Edge] at paidEdge
      split at paidEdge
      · rename_i gloas
        rw [processBuilderPendingPayments_eq paidEdge]
        exact ⟨rfl, rfl, fun pre => absurd gloas (Nat.not_le_of_lt pre)⟩
      · subst paidEdge
        exact ⟨rfl, rfl, fun _ => rfl⟩
    -- No stage runs between the payments and the updates.
    obtain ⟨ready, updated, between, updatedOk, rest⟩ :=
      tail.cut_after (last := .effectiveBalances) (by decide)
    have readyEq : ready = paid := by
      rw [show EpochStage.stagesBetween .payments .effectiveBalances = [] from rfl] at between
      cases between
      rfl
    rw [readyEq] at updatedOk
    have updatedEdge := EpochStage.action_cases.mp updatedOk
    have kept := balanceDrift_late rest
    have validators : updated.validators = run.epoched.validators := kept.1.symm
    have balances : middle.balances = run.epoched.balances :=
      (paidSame.2.1.symm.trans (processEffectiveBalanceUpdates_balances updatedEdge).symm).trans
        kept.2.symm
    refine .inr ⟨middle, paid, updated, recorded, recordOk, paidEdge, paidSame.1, paidSame.2.1,
      paidSame.2.2, updatedEdge, ?_, ?_, Except.ok.inj
      (replayed.symm.trans (Step.balanceEvents_epoch_slot ok run.cachedOk nextOk last recordOk
        advanceOk crossingOk)), run.next, ?_, ?_, last, cutOk⟩
    · rw [afterEq]
      exact validators.symm
    · rw [afterEq]
      exact balances.symm
    · exact run.next_toNat
    · rw [afterEq]
  · refine .inl ⟨by rw [afterEq, AdvanceSlotRun.result, same], ?_⟩
    simpa [Step.balanceEvents, run.cachedOk, nextOk, last, advanceOk, crossingOk,
      pure, Except.pure, bind, Except.bind] using replayed.symm

/-- The balance events of a slot, before Heze: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot_of_lt_hegota
    {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (_early : y.fork < .hegota)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      advanceSlot config checks x.state = .ok advanced ∧
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      processSlot x.state = .ok cached ∧
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- At a slot that is not the last of its epoch, the slot keeps the balances.
      --
      -- The events are then those of the upgrades.
      ((advanced.balances = cached.balances ∧ events = crossings) ∨
        -- The epoch passes run only at the last slot of an epoch.
        --
        -- They run on the state after the slot processing.
        ∃ middle paid updated recorded,
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- The builder payments follow the replay; they keep the validators and the balances.
          --
          -- Before Gloas they keep the state.
          EpochStage.Edge config checks .payments middle paid ∧
          paid.validators = middle.validators ∧ paid.balances = middle.balances ∧
          (x.fork < .glamsterdam → paid = middle) ∧
          -- The effective-balance updates run on the state after the payments.
          --
          -- They give the validators after the slot.
          processEffectiveBalanceUpdates paid = .ok updated ∧
          advanced.validators = updated.validators ∧ advanced.balances = middle.balances ∧
          events = recorded ++ crossings ∧ ∃ next : Slot,
            next.toNat = x.state.slot.toNat + 1 ∧ advanced.slot = next ∧
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                epochBeforePayments config checks cached = .ok middle) :=
  Step.balanceEvents_slot_any_fork ok replayed

/-- The balance events of a slot, before Gloas: its epoch passes, then its fork upgrades. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    ∃ (advanced cached : BeaconState preset x.fork) (crossings : List (BalanceEvent preset)),
      advanceSlot config checks x.state = .ok advanced ∧
      processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y ∧
      processSlot x.state = .ok cached ∧
      upgradeBalanceReplay (config := config) (checks := checks) ⟨x.fork, advanced⟩ =
        .ok crossings ∧
      -- At a slot that is not the last of its epoch, the slot keeps the balances.
      --
      -- The events are then those of the upgrades.
      ((advanced.balances = cached.balances ∧ events = crossings) ∨
        -- The epoch passes run only at the last slot of an epoch.
        --
        -- They run on the state after the slot processing.
        ∃ middle updated recorded,
          epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, recorded) ∧
          -- They end at the input of the effective-balance updates.
          --
          -- That input holds the balances after the slot.
          --
          -- The updates give the validators after the slot.
          processEffectiveBalanceUpdates middle = .ok updated ∧
          advanced.validators = updated.validators ∧ advanced.balances = middle.balances ∧
          events = recorded ++ crossings ∧ ∃ next : Slot,
            next.toNat = x.state.slot.toNat + 1 ∧ advanced.slot = next ∧
              next % preset.SLOTS_PER_EPOCH = 0 ∧
                epochBeforePayments config checks cached = .ok middle) := by
  obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, kept |
      ⟨middle, paid, updated, recorded, recordOk, -, -, -, same, updatedOk, rest⟩⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  · exact ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, .inl kept⟩
  · have kept := same (Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le early)
    subst paid
    exact ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk,
      .inr ⟨middle, updated, recorded, recordOk, updatedOk, rest⟩⟩

private theorem stepBalanceEvents_bounded {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (matched : BalancesMatch x.state)
    (indexable : x.state.RegistryIndexable)
    (signers : .pq ≤ x.fork → (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot x.state = .ok cached → SignersWithinActive cached)
    (settled : .pq ≤ x.fork →
      0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧ ActiveNotWithdrawable x.state) :
    ∃ events, step.balanceEvents = .ok events ∧ EventsBounded events := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    by_cases pre : fork < .glamsterdam
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ :=
        blockBalanceReplay_result _ _ pre engine signed.message blockRun.processedOk
      refine ⟨events, ?_, blockBalanceReplay_bounded pre engine signed.message matched replay⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
    · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt pre
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
        signed.message blockRun.processedOk
      refine ⟨events, ?_,
        gloasBlockBalanceReplay_bounded gloas engine signed.message matched replay⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, crossingBound⟩ := upgradeBalanceReplay_bounded upgrades
    obtain ⟨run, -⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    have cachedMatch := (frame_processSlot run.cachedOk).balancesMatch matched
    have cachedIndexable := (frame_processSlot run.cachedOk).registryIndexable indexable
    obtain ⟨last, epochOk⟩ | ⟨last, _⟩ := epochIfLast_cases run.epochedOk
    · -- The stages before the payments run at every fork.
      obtain ⟨middle, paid, head, -, -⟩ := processEpoch_cut .payments epochOk
      rw [stagesBefore_payments] at head
      obtain ⟨events, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
      have replayOk : epochBalanceReplay (config := config) (checks := checks) run.cached =
          .ok (middle, events) := by
        simp only [epochBalanceReplay, EpochTrace.run_ok_iff.mpr replay]
      -- From PQ the reserve stage reads the signers of the cached state.
      have boundary : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        rw [← run.next_toNat, ← UInt64.toNat_mod, last]
        rfl
      -- The cached state has the registry and the slot of the step's start.
      have cachedSettled : .pq ≤ x.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
          ActiveNotWithdrawable run.cached := fun pq => by
        obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
        rw [cachedEq]
        exact settled pq
      refine ⟨events ++ crossings, ?_, eventsBounded_append
        (epochBalanceReplay_bounded cachedMatch cachedIndexable
          (fun pq total totalOk => (signers pq boundary run.cached run.cachedOk total totalOk).2)
          cachedSettled replayOk) crossingBound⟩
      simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte, replayOk, advanceOk,
        crossingOk, bind, Except.bind, pure, Except.pure]
    · refine ⟨crossings, ?_, crossingBound⟩
      simp [Step.balanceEvents, run.cachedOk, nextOk, last, advanceOk, crossingOk,
        pure, Except.pure, bind, Except.bind]

/-- The events of the epoch replay stay within their limits.

From PQ the signers of each flag of the previous epoch must hold at most the active balance.

From PQ no active, unslashed validator may withdraw in the next epoch, and the delay is positive.
-/
theorem epochBalanceReplay_eventsBounded {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork} (matched : BalancesMatch s)
    (indexable : s.RegistryIndexable) (signers : .pq ≤ fork → SignersWithinActive s)
    (settled : .pq ≤ fork →
      0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧ ActiveNotWithdrawable s)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    EventsBounded post.2 :=
  epochBalanceReplay_bounded matched indexable
    (fun pq total totalOk => (signers pq total totalOk).2) settled ok

/-- A step of a run starts at a fork no later than the end of the run. -/
private theorem fork_le_of_contains {x y a b : ForkedBeaconState preset}
    {tail : Run config checks x y} {step : Step config checks a b}
    (member : tail.Contains step) : a.fork ≤ y.fork := by
  induction member with
  | last _ step => exact step.chainStep.fork_le
  | earlier _ next ih => exact Nat.le_trans ih next.chainStep.fork_le

/-- From PQ, no active, unslashed validator of a run from genesis can withdraw in the next epoch.

An exit that waits the delay comes after the current epoch, so the withdrawal comes after the next.

An exit that PQ assigned outside the queue is of a validator never activated.

Or the upgrade to PQ assigned it at the PQ fork epoch, which the run has reached.

A validator with no exit has no withdrawable epoch, which is the far future epoch.

Two slots an epoch keep the next epoch below it. -/
theorem _root_.EthLib.Consensus.Run.activeNotWithdrawable {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (fits : config.UpgradeDelayFits)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ x.fork) :
    ActiveNotWithdrawable x.state := by
  intro v member _ active
  obtain ⟨i, inside, read⟩ := Array.mem_iff_getElem.mp member
  have found : x.state.validators.data[i]? = some v := by simp [← read, inside]
  have epochBound := getCurrentEpoch_succ_lt_farFuture twoSlots x.state
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have one : (1 : UInt64).toNat = 1 := rfl
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at active
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · rw [run.withdrawable_far_of_exit_far genesis v member exited]
    omega
  rcases run.exit_withdrawable_delay genesis fits i v found exited with wait | ⟨-, unq⟩
  · omega
  rcases unq with never | upgraded
  · rw [never] at active
    omega
  · have reached := UInt64.le_iff_toNat_le.mp (run.pqForkEpoch_le genesis pq)
    rw [upgraded] at active
    omega

/-- At every fork, a run from genesis has a replay, and every event stays within its own limits.

No caller supplies a credit or a debit cap.

From PQ, at each epoch boundary of the run, the reserve rewards read a bound.

Each flag of the previous epoch must have been set by at most the active balance. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded_any_fork
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (high : Nat)
    (signers : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pq ≤ a.fork →
      (a.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot a.state = .ok cached → SignersWithinActive cached)
    (pqConfig : .pq ≤ y.fork → config.UpgradeDelayFits ∧
      0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧ 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events := by
  induction tail with
  | nil => exact ⟨[], rfl, by simp [EventsBounded]⟩
  | @snoc middle last pre step ih =>
    have later : middle.fork ≤ last.fork := step.chainStep.fork_le
    obtain ⟨prior, priorOk, priorBound⟩ :=
      ih (fun inner member => signers inner (.earlier member step))
        (fun pq => pqConfig (Nat.le_trans pq later))
    by_cases selected : (getCurrentEpoch middle.state).toNat ≤ high + 1
    · obtain ⟨added, addedOk, addedBound⟩ := stepBalanceEvents_bounded step
        (run_justified_separated (shared.append pre) genesis).1.balancesMatch
        (run_justified_separated (shared.append pre) genesis).1.registryIndexable
        (signers step (.last pre step))
        (fun pq => by
          obtain ⟨fits, delay, twoSlots⟩ := pqConfig (Nat.le_trans pq later)
          exact ⟨delay, (shared.append pre).activeNotWithdrawable genesis fits delay twoSlots pq⟩)
      refine ⟨prior ++ added, ?_, eventsBounded_append priorBound addedBound⟩
      simp [Run.balanceEvents, priorOk, selected, addedOk, pure, Except.pure, bind, Except.bind]
    · refine ⟨prior, ?_, priorBound⟩
      simp [Run.balanceEvents, priorOk, selected, pure, Except.pure, bind, Except.bind]

/-- Before Heze, the replay of a run from genesis succeeds, and every event stays within its limits.

No caller supplies a credit or a debit cap. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded_of_lt_hegota
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .hegota) (high : Nat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events :=
  -- Before Heze no step of the run is at PQ.
  shared.balanceEvents_bounded_any_fork tail genesis high
    (fun step member pq =>
      absurd (Nat.lt_of_le_of_lt (Nat.le_trans pq (fork_le_of_contains member))
        (Nat.lt_trans early (by decide))) (Nat.lt_irrefl _))
    (fun pq => absurd (Nat.lt_of_le_of_lt pq (Nat.lt_trans early (by decide))) (Nat.lt_irrefl _))

/-- Before Gloas, a run from genesis has a replay, and every event stays within its own limits.

No caller supplies a credit or a debit cap. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_bounded {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .glamsterdam) (high : Nat) :
    ∃ events, tail.balanceEvents high = .ok events ∧ EventsBounded events :=
  shared.balanceEvents_bounded_of_lt_hegota tail genesis (Nat.lt_trans early (by decide)) high

/-- Every step has a replay of its balance events, at every fork.

A block uses the replay of its fork; a slot replays the epoch stages before the payments. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok_any_fork
    {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    ∃ events, step.balanceEvents = .ok events := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    by_cases pre : fork < .glamsterdam
    · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ :=
        blockBalanceReplay_result _ _ pre engine signed.message blockRun.processedOk
      refine ⟨events, ?_⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
    · have gloas : .glamsterdam ≤ fork := Nat.le_of_not_lt pre
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨events, replay⟩ := gloasBlockBalanceReplay_result _ _ gloas engine
        signed.message blockRun.processedOk
      refine ⟨events, ?_⟩
      simp only [Step.balanceEvents, pre, ↓reduceDIte, replay, bind, Except.bind, pure,
        Except.pure]
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
    obtain ⟨run, -⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    obtain ⟨last, epochOk⟩ | ⟨last, _⟩ := epochIfLast_cases run.epochedOk
    · -- The stages before the payments run at every fork.
      obtain ⟨middle, paid, head, -, -⟩ := processEpoch_cut .payments epochOk
      rw [stagesBefore_payments] at head
      obtain ⟨added, replay⟩ := epochReplay_of_trace head (fun _ member => member) []
      exact ⟨added ++ crossings, by simp only [Step.balanceEvents, run.cachedOk, nextOk, last,
        ↓reduceIte, epochBalanceReplay, EpochTrace.run_ok_iff.mpr replay, advanceOk, crossingOk,
        bind, Except.bind, pure, Except.pure]⟩
    · exact ⟨[] ++ crossings, by simp only [Step.balanceEvents, run.cachedOk, nextOk, last,
        ↓reduceIte, advanceOk, crossingOk, bind, Except.bind, pure, Except.pure]⟩

/-- Every step that ends before Heze has a replay of its balance events. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok_of_lt_hegota
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (_early : y.fork < .hegota) :
    ∃ events, step.balanceEvents = .ok events :=
  step.balanceEvents_ok_any_fork

/-- Every step that ends before Gloas has a replay of its balance events. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_ok {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam) :
    ∃ events, step.balanceEvents = .ok events :=
  step.balanceEvents_ok_of_lt_hegota (Nat.lt_trans early (by decide))

/-- Every run has a replay of its balance events, at every fork and for every horizon.

So a premise that names the replay of a run always holds for some list of events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok_any_fork
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (high : Nat) : ∃ events, run.balanceEvents high = .ok events := by
  induction run with
  | nil => exact ⟨[], rfl⟩
  | snoc pre step ih =>
    obtain ⟨prior, priorOk⟩ := ih
    obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
    simp only [Run.balanceEvents, priorOk, addedOk, bind, Except.bind, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩

/-- Every run that ends before Heze has a replay of its balance events, for every horizon.

So a premise that names the replay of such a run always holds for some list of events. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok_of_lt_hegota
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (_early : y.fork < .hegota)
    (high : Nat) : ∃ events, run.balanceEvents high = .ok events :=
  run.balanceEvents_ok_any_fork high

/-- Every run that ends before Gloas has a replay of its balance events, for every horizon. -/
theorem _root_.EthLib.Consensus.Run.balanceEvents_ok {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : y.fork < .glamsterdam) (high : Nat) :
    ∃ events, run.balanceEvents high = .ok events :=
  run.balanceEvents_ok_of_lt_hegota (Nat.lt_trans early (by decide)) high

/-- The credit or the debit of validator `i` between two states. -/
def coverageDelta (debit : Bool) (x y : ForkedBeaconState preset) (i : Nat) : Nat :=
  if debit then actualBalanceAt x i - actualBalanceAt y i
  else actualBalanceAt y i - actualBalanceAt x i

/-- The events cover each credit and each debit between two states, per validator. -/
def Coverage (x y : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) : Prop :=
  ∀ debit i, coverageDelta debit x y i ≤
    (events.map fun e => coverageDelta debit e.before e.after i).sum

/-- No events cover a state to itself. -/
theorem coverage_refl (x : ForkedBeaconState preset) : Coverage x x [] := by
  intro debit i
  cases debit <;> simp [coverageDelta]

/-- The events of a replay in order, from `x` to `y`.

The first event starts at the balances of `x`, and each later one where the one before ends.

The balances of `y` are those where the last event ends, or those of `x` without events. -/
private def BalanceChain (x y : ForkedBeaconState preset) : List (BalanceEvent preset) → Prop
  | [] => ∀ i, actualBalanceAt y i = actualBalanceAt x i
  | event :: rest => (∀ i, actualBalanceAt event.before i = actualBalanceAt x i) ∧
      BalanceChain event.after y rest

private theorem BalanceChain.refl (x : ForkedBeaconState preset) : BalanceChain x x [] :=
  fun _ => rfl

private theorem balanceChain_event (event : BalanceEvent preset) :
    BalanceChain event.before event.after [event] :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem balanceChain_append {x y z : ForkedBeaconState preset}
    {left right : List (BalanceEvent preset)} (first : BalanceChain x y left)
    (last : BalanceChain y z right) : BalanceChain x z (left ++ right) := by
  induction left generalizing x with
  | nil =>
    cases right with
    | nil => exact fun i => (last i).trans (first i)
    | cons event rest => exact ⟨fun i => (last.1 i).trans (first i), last.2⟩
  | cons event rest ih => exact ⟨first.1, ih first.2⟩

private theorem balanceChain_same {fork : Fork} {s t : BeaconState preset fork}
    (same : t.balances = s.balances) : BalanceChain ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  intro i
  simp [actualBalanceAt, same]

/-- Events in order cover each credit and each debit between their two ends. -/
private theorem BalanceChain.coverage {x y : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)} (chain : BalanceChain x y events) :
    Coverage x y events := by
  induction events generalizing x with
  | nil =>
    intro debit i
    cases debit <;> simp [coverageDelta, chain i]
  | cons event rest ih =>
    intro debit i
    have start := chain.1 i
    have later := ih chain.2 debit i
    simp only [List.map_cons, List.sum_cons]
    cases debit <;> simp only [coverageDelta, Bool.false_eq_true, ↓reduceIte] at later ⊢ <;>
      omega

/-- The events of a replay cover the balance changes from its start. -/
abbrev ReplayCoverage {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop := Coverage ⟨fork, start⟩ ⟨fork, pre.1⟩ pre.2

private abbrev ReplayChain {fork : Fork} (start : BeaconState preset fork)
    (pre : BalanceReplay preset fork) : Prop := BalanceChain ⟨fork, start⟩ ⟨fork, pre.1⟩ pre.2

private theorem balanceChain_record {fork : Fork} {start : BeaconState preset fork}
    {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : ReplayChain start pre)
    (ok : recordBalance source limits action pre = .ok post) : ReplayChain start post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, after, _, rfl⟩ := ok
  exact balanceChain_append initial (balanceChain_event _)

/-- The rewards replay appends its events in order, from the state where it starts. -/
private theorem replayRewards_chain {fork : Fork} {pre post : BalanceReplay preset fork}
    (ok : replayRewards (config := config) pre = .ok post) :
    ∃ added, post.2 = pre.2 ++ added ∧ ReplayChain pre.1 (post.1, added) := by
  refine replayRewards_induction
    (fun next => ∃ added, next.2 = pre.2 ++ added ∧ ReplayChain pre.1 (next.1, added))
    (fun prior ok => ?_) (fun _ prior ok => ?_) ⟨[], by simp, .refl _⟩ ok
  all_goals
    obtain ⟨added, events, chain⟩ := prior
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, after, _, rfl⟩ := ok
    exact ⟨added ++ [_], by rw [events, List.append_assoc],
      balanceChain_append chain (balanceChain_event _)⟩

/-- The rewards replay extends the coverage. -/
theorem coverage_rewards {fork : Fork} {start : BeaconState preset fork}
    {pre post : BalanceReplay preset fork} (initial : ReplayCoverage start pre)
    (ok : replayRewards (config := config) pre = .ok post) : ReplayCoverage start post := by
  obtain ⟨added, events, chain⟩ := replayRewards_chain ok
  intro debit i
  have one := initial debit i
  have two := chain.coverage debit i
  rw [events, List.map_append, List.sum_append]
  cases debit <;> simp only [coverageDelta, Bool.false_eq_true, ↓reduceIte] at one two ⊢ <;>
    omega
private theorem balanceChain_carry {fork : Fork} {start : BeaconState preset fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    (keeps : ∀ s t, action s = .ok t → t.balances = s.balances)
    {pre post : BalanceReplay preset fork} (initial : ReplayChain start pre)
    (ok : carryBalance action pre = .ok post) : ReplayChain start post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, actionOk, rfl⟩ := ok
  simpa only [List.append_nil] using
    balanceChain_append initial (balanceChain_same (keeps _ _ actionOk))

theorem coverage_exit {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    t.balances = s.balances := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    exact (exitQueue_validators_removed queue).2

private theorem coverage_fold_keeps {fork : Fork} {α ε : Type}
    {action : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, action s a = .ok t → t.balances = s.balances)
    {s t : BeaconState preset fork} {xs : List α} (ok : xs.foldlM action s = .ok t) :
    t.balances = s.balances :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
    (fun _ => rfl) (fun one two => two.trans one) keeps ok

/-- The events of an epoch replay cover every balance change from its start.

The replay trace carries the coverage, one replay step at a time. -/
private theorem coverage_epoch {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ReplayChain s post := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b => ReplayChain s a → ReplayChain s b) (fun _ => id)
    (fun one two => two ∘ one) ?_ (BalanceChain.refl ⟨fork, s⟩ : ReplayChain s (s, []))
  intro k member pre after step held
  -- Justification, inactivity and the eth1 reset keep the balances, as epoch stages.
  cases k <;> simp only [epochReplayAction] at step
  case justification =>
    exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (config := config)
      (checks := checks) (stage := .justification) ok
      ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
  case inactivity =>
    split at step
    · rename_i altair
      exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (checks := checks)
        (stage := .inactivity) (by simp only [EpochStage.Edge, altair, ↓reduceDIte]; exact ok)
        ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
    · cases step; exact held
  case rewards =>
    obtain ⟨added, events, chain⟩ := replayRewards_chain step
    rw [ReplayChain, events]
    exact balanceChain_append held chain
  case reserveRewards =>
    split at step
    · exact balanceChain_record held step
    · cases step; exact held
  case registry => exact balanceChain_carry (fun _ _ => processRegistryUpdates_balances) held step
  case slashings => exact balanceChain_record held step
  case eth1Reset =>
    split at step
    · rename_i before
      exact balanceChain_carry (fun _ _ ok => EpochStage.Edge.balances_eq (config := config)
        (checks := checks) (stage := .eth1Reset)
        (by simp only [EpochStage.Edge, before, ↓reduceDIte]; exact ok)
        ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩) held step
    · cases step; exact held
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, _, rfl⟩ := step
      exact balanceChain_append held (balanceChain_event
        ⟨.deposits, ⟨fork, pre.1⟩, ⟨fork, deposited⟩,
        consumedDeposits pre.1 deposited electra, 0⟩)
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, _, rfl⟩ := step
      exact balanceChain_append held (balanceChain_event ⟨.consolidations, ⟨fork, pre.1⟩,
        ⟨fork, consolidated⟩, consumedConsolidations pre.1 consolidated electra,
        consumedConsolidations pre.1 consolidated electra⟩)
    · cases step; exact held
  case seats =>
    exact balanceChain_carry (fun _ _ ok =>
      EpochStage.Edge.seats_balances (EpochStage.action_cases.mp ok)) held step
  all_goals simp [EpochStage.prefixStages] at member

/-- A voluntary exit keeps the balances. -/
private theorem coverage_voluntary {fork : Fork} {s t : BeaconState preset fork}
    {signed : SignedVoluntaryExit} (ok : processVoluntaryExit config checks s signed = .ok t) :
    t.balances = s.balances :=
  coverage_exit (processVoluntaryExit_initiates ok)

/-- A BLS-to-execution change keeps the balances. -/
theorem coverage_bls {fork : Fork} {s t : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    t.balances = s.balances := by
  rw [processBlsToExecutionChange_frame ok]

private theorem coverage_block {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : ReplayChain s post := by
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedCover := balanceChain_carry (fun a b action => by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq action
    rfl) (BalanceChain.refl ⟨fork, s⟩ : ReplayChain s (s, [])) headerOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at ok
    obtain ⟨executed, executionOk, rest⟩ := bind_ok_iff.mp ok
    have executedCover := balanceChain_record headedCover executionOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at ok
    have rest := ok
    have executedCover := headedCover
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoCover := balanceChain_carry (fun a b action => by
      simp only [processRandao, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at action
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := action
      rfl) executedCover randaoOk
    have votedCover := balanceChain_carry (fun a b action => by
      simp only [processEth1Data] at action
      split at action
      · obtain ⟨_, _, action⟩ := bind_ok_iff.mp action
        split at action <;> cases action <;> rfl
      · cases action) randaoCover votedOk
    have proposedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) votedCover proposedOk
    have attestedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) proposedCover attestedOk
    have rewardedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) attestedCover rewardedOk
    have depositedCover := foldlM_ok_invariant (ReplayChain s)
      (fun _ _ _ h ok => balanceChain_record h ok) rewardedCover depositOk
    have exitedCover := balanceChain_carry (fun _ _ ok =>
      coverage_fold_keeps (fun _ _ _ => coverage_voluntary)
        (by simpa only [← Array.foldlM_toList] using ok)) depositedCover exitOk
    have changedCover := balanceChain_carry (fun _ _ ok => by
      unfold processBlsToExecutionChanges at ok
      split at ok
      · exact coverage_fold_keeps (fun _ _ _ => coverage_bls)
          (by simpa only [← Array.foldlM_toList] using ok)
      · cases ok; rfl) exitedCover changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsCover := balanceChain_carry (fun _ _ ok =>
        coverage_fold_keeps (action := fun a req => processDepositRequest a electra req)
          (fun _ _ _ action => (processDepositRequest_registry_balances action).2)
          (by simpa only [← Array.foldlM_toList] using ok)) changedCover depositRequestOk
      have withdrawalsCover := balanceChain_carry (fun _ _ ok =>
        coverage_fold_keeps (fun _ _ _ => coverage_withdrawal_request)
          (by simpa only [← Array.foldlM_toList] using ok)) depositsCover withdrawalOk
      have requestedCover := foldlM_ok_invariant (ReplayChain s)
        (fun _ _ _ h ok => balanceChain_record h ok) withdrawalsCover consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedCover := changedCover
    all_goals
      split at rest
      · exact balanceChain_record requestedCover rest
      · cases rest; exact requestedCover

private theorem coverage_upgrade_kept {s : ForkedBeaconState preset}
    {next : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok next)
    (notElectra : s.fork ≠ .dencun) : BalanceChain s next.val [] := by
  have same (s t : ForkedBeaconState preset) (h : t.state.balances.data = s.state.balances.data) :
      BalanceChain s t [] := by
    intro i
    simp [actualBalanceAt, h]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToAltair_spec upgraded).2.1
  · subst ok; exact same _ _ rfl
  · subst ok; exact same _ _ rfl
  · subst ok; exact same _ _ rfl
  · exact False.elim (notElectra rfl)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToFulu_spec upgraded).2.1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToGloas_spec upgraded).2.1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact same _ _ rfl
  · -- The upgrade to PQ copies the balances.
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact same _ _ (upgradeToPq_balances upgraded)

private theorem coverage_upgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    BalanceChain s t events := by
  fun_induction processUpgrades config checks s generalizing t events with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    rw [upgradeBalanceReplay] at replayed
    simp only [due, ↓reduceIte, nextOk] at replayed
    dsimp only [bind, Except.bind] at replayed
    change (do
      let tail ← upgradeBalanceReplay (config := config) (checks := checks) next.val
      if s.fork = Fork.dencun then
        if electra : Fork.pectra ≤ next.val.fork then
          pure ((⟨.crossing, s, next.val, 0,
            ((next.val.state.pendingDeposits electra).data.toList.map
              fun (d : PendingDeposit) => d.amount.toNat).sum⟩ : BalanceEvent preset) :: tail)
        else pure tail
      else pure tail) = .ok events at replayed
    simp only [bind_ok_iff] at replayed
    obtain ⟨tail, tailOk, last⟩ := replayed
    have covered := ih next rest tailOk
    by_cases crossing : s.fork = .dencun
    · obtain ⟨fork, state⟩ := s
      dsimp only at crossing
      subst fork
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨after, upgraded, rfl⟩ := nextOk
      simp only [↓reduceIte, show Fork.pectra ≤ .pectra from Nat.le_refl _, ↓reduceDIte,
        pure, Except.pure, Except.ok.injEq] at last
      subst events
      exact balanceChain_append (balanceChain_event
        ⟨.crossing, ⟨.dencun, state⟩, ⟨.pectra, after⟩, 0,
          ((after.pendingDeposits (by decide)).data.toList.map
            fun d => d.amount.toNat).sum⟩) covered
    · simp only [crossing, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at last
      subst events
      simpa only [List.nil_append] using balanceChain_append
        (coverage_upgrade_kept nextOk crossing) covered
  | case2 s due =>
    cases ok
    rw [upgradeBalanceReplay] at replayed
    simp [due, pure, Except.pure] at replayed
    subst events
    exact .refl _

def coveragePath (debit : Bool) (i : Nat) (path : List (ForkedBeaconState preset)) : Nat :=
  if debit then pathDebits i path else pathCredits i path

/-- Every event of the upgrade replay is a fork crossing. -/
theorem upgradeBalanceReplay_crossing {s : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)}
    (ok : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    ∀ e ∈ events, e.source = .crossing := by
  fun_induction upgradeBalanceReplay (config := config) (checks := checks) s
    generalizing events with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨prior, priorOk, last⟩ := bind_ok_iff.mp rest
    have crossing := ih next priorOk
    repeat' split at last
    all_goals
      cases last
      first
        | exact crossing
        | intro e mem
          rcases List.mem_cons.mp mem with rfl | mem
          · rfl
          · exact crossing e mem
  | case2 =>
    cases ok
    exact fun _ mem => by cases mem

private theorem step_balanceChain {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∃ p first second, (step.balancePath = [x, y] ∧ p = x ∨ step.balancePath = [x, p, y]) ∧
      events = first ++ second ∧ BalanceChain x p first ∧ BalanceChain p y second ∧
      (step.balancePath = [x, p, y] → ∀ e ∈ second, e.source = .crossing) := by
  have before : x.fork < .glamsterdam := Nat.lt_of_le_of_lt step.chainStep.fork_le early
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨recorded, replay⟩ := blockBalanceReplay_result _ _ before engine signed.message
      run.processedOk
    simp only [Step.balanceEvents, before, ↓reduceDIte, replay, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at replayed
    subst events
    exact ⟨_, [], _, .inl ⟨rfl, rfl⟩, rfl, .refl _,
      coverage_block before engine signed.message replay, by simp [Step.balancePath]⟩
  | slot ok =>
    obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, split⟩ :=
      Step.balanceEvents_slot ok early replayed
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have path : (Step.slot ok).balancePath = [x, ⟨x.fork, advanced⟩, y] := by
      simp [Step.balancePath, advanceOk, Except.toOption]
    have crossed := coverage_upgrades upgrades crossingOk
    rcases split with ⟨kept, rfl⟩ | ⟨middle, -, recorded, recordOk, -, -, balances, rfl, _⟩
    · exact ⟨_, [], _, .inr path, rfl, balanceChain_same (by rw [kept, cachedEq]),
        crossed, fun _ => upgradeBalanceReplay_crossing crossingOk⟩
    · have cachedChain : BalanceChain x ⟨x.fork, cached⟩ [] :=
        balanceChain_same (by rw [cachedEq])
      refine ⟨_, recorded, crossings, .inr path, rfl, ?_, crossed,
        fun _ => upgradeBalanceReplay_crossing crossingOk⟩
      simpa only [List.nil_append, List.append_nil] using
        balanceChain_append (balanceChain_append cachedChain (coverage_epoch recordOk))
          (balanceChain_same balances)

/-- A chain of events, in terms of its ends and of each pair of consecutive events. -/
private theorem BalanceChain.plain :
    ∀ {x y : ForkedBeaconState preset} {events : List (BalanceEvent preset)},
    BalanceChain x y events →
      (events = [] → ∀ i, actualBalanceAt y i = actualBalanceAt x i) ∧
      (∀ e ∈ events.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt x i) ∧
      (∀ e ∈ events.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt y i) ∧
      events.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i)
  | _, _, [], chain => ⟨fun _ => chain, by simp, by simp, .nil⟩
  | _, _, [e], chain => ⟨nofun, by simpa using chain.1, by simpa using fun i => (chain.2 i).symm,
      .singleton e⟩
  | _, _, e :: e' :: rest, chain => by
    obtain ⟨_, head, last, linked⟩ := BalanceChain.plain chain.2
    refine ⟨nofun, by simpa using chain.1, by simpa using last, ?_⟩
    exact .cons_cons (fun i => (head e' (by simp) i).symm) linked

/-- The events of a step in order, around the state at which effective balances update. -/
theorem _root_.EthLib.Consensus.Step.balanceChain {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : y.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    -- The events of a block run from its start to its end.
    --
    -- A slot runs its epoch events up to the state after the slot, then those of its upgrades.
    ∃ p first second, (step.balancePath = [x, y] ∧ p = x ∨ step.balancePath = [x, p, y]) ∧
      events = first ++ second ∧
      (first = [] → ∀ i, actualBalanceAt p i = actualBalanceAt x i) ∧
      -- Each event starts at the balances where the one before it ends, from the start of its part.
      (∀ e ∈ first.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt x i) ∧
      -- The last event of a part ends at the balances of the end of that part.
      (∀ e ∈ first.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt p i) ∧
      first.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i) ∧
      (second = [] → ∀ i, actualBalanceAt y i = actualBalanceAt p i) ∧
      (∀ e ∈ second.head?, ∀ i, actualBalanceAt e.before i = actualBalanceAt p i) ∧
      (∀ e ∈ second.getLast?, ∀ i, actualBalanceAt e.after i = actualBalanceAt y i) ∧
      second.IsChain (fun e e' => ∀ i, actualBalanceAt e.after i = actualBalanceAt e'.before i) ∧
      (step.balancePath = [x, p, y] → ∀ e ∈ second, e.source = .crossing) :=
  let ⟨p, first, second, path, split, one, two, crossings⟩ := step_balanceChain step early replayed
  ⟨p, first, second, path, split, one.plain.1, one.plain.2.1, one.plain.2.2.1,
    one.plain.2.2.2, two.plain.1, two.plain.2.1, two.plain.2.2.1, two.plain.2.2.2, crossings⟩

/-- The events of a replay cover the balance changes from its start. -/
private theorem coverage_step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (early : y.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) :
    ∀ debit i, coveragePath debit i step.balancePath ≤
      (events.map fun e => coverageDelta debit e.before e.after i).sum := by
  obtain ⟨p, first, second, path, rfl, one, two, _⟩ := step_balanceChain step early replayed
  intro debit i
  rw [List.map_append, List.sum_append]
  rcases path with ⟨path, rfl⟩ | path <;> rw [path]
  · have both := (balanceChain_append one two).coverage debit i
    rw [List.map_append, List.sum_append] at both
    cases debit <;> simpa [coveragePath, pathCredits, pathDebits, coverageDelta] using both
  · have both := Nat.add_le_add (one.coverage debit i) (two.coverage debit i)
    cases debit <;> simpa [coveragePath, pathCredits, pathDebits, coverageDelta] using both

private theorem coverage_path_append (debit : Bool) (i : Nat)
    (a b : List (ForkedBeaconState preset)) (x : ForkedBeaconState preset) :
    coveragePath debit i (a ++ x :: b) =
      coveragePath debit i (a ++ [x]) + coveragePath debit i (x :: b) := by
  cases debit <;> simp only [coveragePath, ↓reduceIte]
  all_goals
    induction a with
    | nil => simp [pathCredits, pathDebits]
    | cons first rest ih =>
      cases rest with
      | nil => simp [pathCredits, pathDebits]
      | cons second rest => simpa [pathCredits, pathDebits, Nat.add_assoc] using ih

theorem coverage_run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : y.fork < .glamsterdam) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∀ debit i, coveragePath debit i run.balancePath ≤
      (events.map fun e => coverageDelta debit e.before e.after i).sum := by
  induction run generalizing events with
  | nil =>
    cases replayed
    intro debit i
    cases debit <;> simp [coveragePath, Run.balancePath, pathCredits, pathDebits]
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have priorCover := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early) selected priorOk
    have addedCover := coverage_step step early addedOk
    obtain ⟨initialPath, prefixEq⟩ := Run.balancePath_last pre
    have stepStarts : ∃ rest, step.balancePath = middle :: rest :=
      List.head?_eq_some_iff.mp (Step.balancePath_ends step).1
    obtain ⟨suffix, suffixEq⟩ := stepStarts
    intro debit i
    have splitPath : coveragePath debit i (pre.snoc step).balancePath =
        coveragePath debit i pre.balancePath + coveragePath debit i step.balancePath := by
      rw [Run.balancePath, suffixEq, coverage_path_append]
      congr 1
      rw [prefixEq]
      rw [List.append_assoc]
      change coveragePath debit i (initialPath ++ middle :: [middle]) = _
      rw [coverage_path_append]
      cases debit <;> simp [coveragePath, pathCredits, pathDebits]
    rw [splitPath, List.map_append, List.sum_append]
    exact Nat.add_le_add (priorCover debit i) (addedCover debit i)

/-- The largest fall of a balance below its start, over the prefixes of a list of events.

Each event falls by its debit and rises by its credit; a credit offsets only later debits. -/
def runningDrop (debit credit : BalanceEvent preset → Nat) : List (BalanceEvent preset) → Nat
  | [] => 0
  | event :: rest => runningDrop debit credit rest + debit event - credit event

/-- The running drop grows with the debits and shrinks with the credits. -/
theorem runningDrop_mono {debit credit debit' credit' : BalanceEvent preset → Nat}
    {events : List (BalanceEvent preset)}
    (each : ∀ e ∈ events, debit e ≤ debit' e ∧ credit' e ≤ credit e) :
    runningDrop debit credit events ≤ runningDrop debit' credit' events := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons event rest ih =>
    have later := ih fun e member => each e (List.mem_cons_of_mem _ member)
    have first := each event List.mem_cons_self
    simp only [runningDrop]
    omega

/-- The running drop of a prefix is at most that of the whole list. -/
theorem runningDrop_le_append (debit credit : BalanceEvent preset → Nat)
    (first second : List (BalanceEvent preset)) :
    runningDrop debit credit first ≤ runningDrop debit credit (first ++ second) := by
  induction first with
  | nil => exact Nat.zero_le _
  | cons event rest ih =>
    simp only [List.cons_append, runningDrop]
    omega

/-- The running drop of validator `i`, from the balance changes that the events record. -/
abbrev balanceDrop (i : Nat) : List (BalanceEvent preset) → Nat :=
  runningDrop (fun e => coverageDelta true e.before e.after i)
    (fun e => coverageDelta false e.before e.after i)

/-- Events in order from `x` to `y`, then any events: the drop from `x` covers the fall to `y`. -/
private theorem BalanceChain.drop {x y : ForkedBeaconState preset}
    {first : List (BalanceEvent preset)} (chain : BalanceChain x y first)
    (second : List (BalanceEvent preset)) (i : Nat) :
    actualBalanceAt x i + balanceDrop i second ≤
      actualBalanceAt y i + balanceDrop i (first ++ second) := by
  induction first generalizing x with
  | nil =>
    have same : actualBalanceAt y i = actualBalanceAt x i := chain i
    simp only [List.nil_append]
    omega
  | cons event rest ih =>
    have start := chain.1 i
    have later := ih chain.2
    simp only [List.cons_append, balanceDrop, runningDrop, coverageDelta, ↓reduceIte,
      Bool.false_eq_true] at later ⊢
    omega

/-- The running rise of validator `i`, from the balance changes that the events record. -/
abbrev balanceRise (i : Nat) : List (BalanceEvent preset) → Nat :=
  runningDrop (fun e => coverageDelta false e.before e.after i)
    (fun e => coverageDelta true e.before e.after i)

/-- Events in order from `x` to `y`, then any events: the rise from `x` covers the gain to `y`. -/
private theorem BalanceChain.rise {x y : ForkedBeaconState preset}
    {first : List (BalanceEvent preset)} (chain : BalanceChain x y first)
    (second : List (BalanceEvent preset)) (i : Nat) :
    actualBalanceAt y i + balanceRise i second ≤
      actualBalanceAt x i + balanceRise i (first ++ second) := by
  induction first generalizing x with
  | nil =>
    have same : actualBalanceAt y i = actualBalanceAt x i := chain i
    simp only [List.nil_append]
    omega
  | cons event rest ih =>
    have start := chain.1 i
    have later := ih chain.2
    simp only [List.cons_append, balanceRise, runningDrop, coverageDelta, ↓reduceIte,
      Bool.false_eq_true] at later ⊢
    omega

private theorem run_balanceChain_prefixes {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : y.fork < .glamsterdam) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    BalanceChain x y events ∧ ∀ p ∈ run.balancePath, ∃ first second,
      events = first ++ second ∧ BalanceChain x p first := by
  induction run generalizing events with
  | nil =>
    cases replayed
    refine ⟨.refl _, fun p member => ⟨[], [], rfl, ?_⟩⟩
    simp only [Run.balancePath, List.mem_singleton] at member
    subst p
    exact .refl _
  | @snoc middle last pre step ih =>
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    obtain ⟨whole, prefixes⟩ := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early) selected
      priorOk
    obtain ⟨p, first, second, path, rfl, one, two, _⟩ := step_balanceChain step early addedOk
    have toMid := balanceChain_append whole one
    refine ⟨by simpa only [List.append_assoc] using balanceChain_append toMid two, ?_⟩
    intro q member
    simp only [Run.balancePath, List.mem_append] at member
    rcases member with member | member
    · obtain ⟨a, b, split, chain⟩ := prefixes q member
      exact ⟨a, b ++ (first ++ second), by rw [split, List.append_assoc], chain⟩
    · have atMiddle : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x middle a :=
        ⟨prior, first ++ second, rfl, whole⟩
      have atP : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x p a :=
        ⟨prior ++ first, second, by rw [List.append_assoc], toMid⟩
      have atLast : ∃ a b, prior ++ (first ++ second) = a ++ b ∧ BalanceChain x last a :=
        ⟨prior ++ (first ++ second), [], by rw [List.append_nil],
          by simpa only [List.append_assoc] using balanceChain_append toMid two⟩
      rcases path with ⟨path, rfl⟩ | path <;> rw [path] at member <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      · rcases member with rfl | rfl
        · exact atMiddle
        · exact atLast
      · rcases member with rfl | rfl | rfl
        · exact atMiddle
        · exact atP
        · exact atLast

/-- At each state that an update of the effective balances reads, the balance is within the drop.

That is, it has fallen from its value at `x` by at most the running drop of the events. -/
theorem balance_le_add_balanceDrop {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : y.fork < .glamsterdam) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    ∀ p ∈ run.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + balanceDrop i events := by
  intro p member
  obtain ⟨first, second, split, chain⟩ :=
    (run_balanceChain_prefixes run early high endEpoch replayed).2 p member
  have bound := chain.drop second i
  rw [← split] at bound
  omega

/-- At each state that an update of the effective balances reads, the balance is within the rise.

That is, it has grown from its value at `x` by at most the running rise of the events. -/
theorem balance_le_add_balanceRise {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : y.fork < .glamsterdam) (high : Nat)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    ∀ p ∈ run.balancePath, actualBalanceAt p i ≤ actualBalanceAt x i + balanceRise i events := by
  intro p member
  obtain ⟨first, second, split, chain⟩ :=
    (run_balanceChain_prefixes run early high endEpoch replayed).2 p member
  have bound := chain.rise second i
  rw [← split] at bound
  omega

/-- The coverage of one event, summed over validators, is at most its credits or debits. -/
theorem coverage_event_sum (event : BalanceEvent preset) (n : Nat) (debit : Bool) :
    (∑ i ∈ Finset.range n, coverageDelta debit event.before event.after i) ≤
      if debit then event.debits else event.credits := by
  have bound (a b : ForkedBeaconState preset) :
      (∑ i ∈ Finset.range n, (actualBalanceAt a i - actualBalanceAt b i)) ≤
        ∑ i ∈ Finset.range a.state.balances.data.size,
          (actualBalanceAt a i - actualBalanceAt b i) := by
    by_cases small : n ≤ a.state.balances.data.size
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (by intros; omega)
    · have le : a.state.balances.data.size ≤ n := by omega
      apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono le)
      intro i _ outside
      have ge : a.state.balances.data.size ≤ i := by simpa using outside
      simp [actualBalanceAt, Array.getElem?_eq_none (by omega)]
  cases debit <;> exact bound _ _

/-- The coverage of a list of events, summed over validators, is at most its totals. -/
theorem coverage_sum_events (events : List (BalanceEvent preset)) (n : Nat) (debit : Bool) :
    (∑ i ∈ Finset.range n,
      (events.map fun e => coverageDelta debit e.before e.after i).sum) ≤
      (events.map fun e => if debit then e.debits else e.credits).sum := by
  induction events with
  | nil => simp
  | cons event rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact Nat.add_le_add (coverage_event_sum event n debit) ih

def queueCarry (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  if electra : .pectra ≤ x.fork then
    (if (x.state.earliestExitEpoch electra).toNat ≤ high + 1 then
      (x.state.exitBalanceToConsume electra).toNat else 0) +
    (if (x.state.earliestConsolidationEpoch electra).toNat ≤ high + 1 then
      (x.state.consolidationBalanceToConsume electra).toNat else 0)
  else 0

def initialExcess (x : ForkedBeaconState preset) : Nat :=
  ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
    actualBalanceAt x i.toNat - effectiveAt x i.toNat).sum

/-- Count future activations and previous-epoch voters, not validators that exited long ago. -/
def activationCarry (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    if isActiveValidator v (getCurrentEpoch x.state) then 0
    else if isActiveValidator v (getPreviousEpoch x.state) ||
        getCurrentEpoch x.state < v.activationEpoch then max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

def scheduledExitCarry (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (x.state.validators.data.toList.filter fun v =>
    isActiveValidator v (getCurrentEpoch x.state) && v.exitEpoch != FAR_FUTURE_EPOCH &&
      v.exitEpoch.toNat ≤ high + 1).foldl
      (fun total v => total + v.effectiveBalance.toNat) 0

/-- A bound on the consolidation churn before Gloas, for an active balance of at most `stake`.

It skips the rounding to an increment, so it is at least the churn that the transition computes. -/
def consolidationRate (stake : Nat) : Nat :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat stake / config.CHURN_LIMIT_QUOTIENT.toNat) -
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- The number of epochs from the current epoch of `x` to `high + 1`, both included. -/
def driftHorizon (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 2 - (getCurrentEpoch x.state).toNat

/-- New registry entries come from block deposits or the bounded pending-deposit pass. -/
def registryWindow (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  x.state.validators.data.size + driftHorizon x high *
    (preset.SLOTS_PER_EPOCH.toNat * preset.MAX_DEPOSITS.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)

/-- Electra deposit churn includes active top-ups, but not credits to already withdrawn keys. -/
def depositWindow (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    driftHorizon x high * config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- Funding that can still support active stake, including queued consolidation sources.

A future activation counts only while the validator has not exited.

From PQ an entrant that loses admission keeps activation `FAR_FUTURE_EPOCH` and exits at once.

The maximum retains effective stake above actual balance without counting all registry entries. -/
def fundedStake (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    let pending := if electra : .pectra ≤ x.fork then
      (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
      else false
    if isActiveValidator v (getCurrentEpoch x.state) ||
        (getCurrentEpoch x.state < v.activationEpoch &&
          getCurrentEpoch x.state < v.exitEpoch) || pending then
      max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

/-- Consolidation credits whose source has already withdrawn stay explicit in the bound.

They do not consume deposit churn. -/
def withdrawnConsolidationCredit (event : BalanceEvent preset) : Nat :=
  if electra : .pectra ≤ event.before.fork then
    (event.before.state.validators.data.toList.zipIdx.map fun (v, i) =>
      if v.withdrawableEpoch.toNat ≤ (getCurrentEpoch event.before.state).toNat &&
          (event.before.state.pendingConsolidations electra).data.any
            (fun c => c.sourceIndex.toNat == i) then
        actualBalanceAt event.after i - actualBalanceAt event.before i
      else 0).sum
  else 0

/-- Consolidations move existing funding; deposits have churn and a withdrawn-source exception.

Before Electra a deposit credits its balance at once, with no churn, so it is a credit. -/
def fundingCredit (event : BalanceEvent preset) : Nat :=
  match event.source with
  | .consolidations => 0
  | .deposits =>
    if .pectra ≤ event.before.fork then withdrawnConsolidationCredit event
    else event.creditLimit
  | _ => event.creditLimit

/-- Active stake is funded initially, by deposit churn, or by non-transfer credits.

With a withdrawal delay below two epochs, it is the registry window times the largest balance. -/
def activeStakeWindow (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
    fundedStake x + depositWindow (config := config) x high + (events.map fundingCredit).sum
  else registryWindow x high * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- A sum over the indexed registry is a sum over the index range. -/
theorem funding_sum_zipIdx (vs : List Validator) (f : Validator → Nat → Nat) :
    (vs.zipIdx.map fun (v, i) => f v i).sum =
      ∑ i ∈ Finset.range vs.length, (vs[i]?.map (fun v => f v i)).getD 0 := by
  let weight := fun i => (vs[i]?.map (fun v => f v i)).getD 0
  have same : vs.zipIdx.map (fun (v, i) => f v i) =
      (vs.zipIdx.map Prod.snd).map weight := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v, i⟩ member
    have found := List.mem_zipIdx_iff_getElem?.mp member
    simp [weight, found]
  rw [same, List.zipIdx_map_snd]
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range,
    Multiset.map_coe, Multiset.sum_coe, List.range_eq_range']

/-- The active stake of a state is at most its funded stake.

The keys of the registry must be distinct, so each active key weighs its own validator.

Each position of the registry must fit 64 bits.

That validator is active, and the funded stake counts it at its effective balance or more. -/
theorem funding_active_le (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable) (unique : PubkeysDistinct x.state) :
    Models.stake (effectiveWeight x.state) (activeKeys x.state) ≤ fundedStake x := by
  have foundActive {i : ValidatorIndex}
      (member : i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state)) :=
    (mem_getActiveValidatorIndices_of_indexable indexable).mp member
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := by
    intro i member
    obtain ⟨v, found, _⟩ := foundActive member
    exact (Array.getElem?_eq_some_iff.mp found).1
  rw [activeKeys, keys_weight _ _ unique inside]
  unfold fundedStake
  rw [funding_sum_zipIdx x.state.validators.data.toList (fun v i =>
    if isActiveValidator v (getCurrentEpoch x.state) ||
        (decide (getCurrentEpoch x.state < v.activationEpoch) &&
          decide (getCurrentEpoch x.state < v.exitEpoch)) ||
        (if electra : .pectra ≤ x.fork then
          (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
          else false) then max (effectiveAt x i) (actualBalanceAt x i) else 0)]
  simp only [Array.length_toList, Array.getElem?_toList]
  apply Finset.sum_le_sum_of_injOn (fun i => i.toNat)
  · intro i _ j _ eq
    exact UInt64.toNat_inj.mp eq
  · intro i member
    obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr (inside j (List.mem_toFinset.mp chosen))
  · intro i member
    obtain ⟨v, found, attesting⟩ := foundActive (List.mem_toFinset.mp member)
    have active := isActiveValidator_of_isAttestingAtFork found attesting
    simp only [found, Option.map_some, Option.getD_some, active, Bool.true_or, ↓reduceIte]
    exact (by simp [effectiveAt, found] : v.effectiveBalance.toNat ≤
      max (effectiveAt x i.toNat) (actualBalanceAt x i.toNat))
  · intro _ _ _
    exact Nat.zero_le _

/-- Lifecycle preservation carries active-or-future support back to an earlier epoch. -/
theorem funding_lifecycle_support {v w : Validator} {before after : Epoch}
    (life : ValidatorLifecycle v w) (epochs : before.toNat ≤ after.toNat)
    (active : isActiveValidator w after = true ∨ after < w.activationEpoch) :
    isActiveValidator v before = true ∨ before < v.activationEpoch := by
  have farValue : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
  by_cases future : before < v.activationEpoch
  · exact Or.inr future
  have activation : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have maxEpoch : after.toNat ≤ FAR_FUTURE_EPOCH.toNat := by
      have := after.toNat_lt
      simp only [FAR_FUTURE_EPOCH]
      omega
    have old : before = FAR_FUTURE_EPOCH := by
      apply UInt64.toNat_inj.mp
      have bound := before.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, far] at future
      simp only [FAR_FUTURE_EPOCH] at *
      omega
    have later : after = FAR_FUTURE_EPOCH := by
      apply UInt64.toNat_inj.mp
      rw [old] at epochs
      omega
    rcases active with active | active
    · have bound := w.exitEpoch.toNat_lt
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt, later, FAR_FUTURE_EPOCH] at active
      omega
    · have bound := w.activationEpoch.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, later] at active
      simp only [FAR_FUTURE_EPOCH] at active
      omega
  have sameActivation := life.activationEpoch activation
  have oldActivation : v.activationEpoch ≤ before := UInt64.not_lt.mp future
  rcases active with active | futureAfter
  · have bounds : w.activationEpoch ≤ after ∧ after < w.exitEpoch := by
      simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using active
    have exits := bounds.2
    have exit : before < v.exitEpoch := by
      by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
      · have beyond := UInt64.lt_iff_toNat_lt.mp exits
        have bound := w.exitEpoch.toNat_lt
        rw [UInt64.lt_iff_toNat_lt, assigned]
        simp only [FAR_FUTURE_EPOCH]
        omega
      · rw [life.exitEpoch assigned] at exits
        exact UInt64.lt_iff_toNat_lt.mpr (lt_of_le_of_lt epochs
          (UInt64.lt_iff_toNat_lt.mp exits))
    exact Or.inl (by simp [isActiveValidator, oldActivation, exit])
  · rw [sameActivation, UInt64.lt_iff_toNat_lt] at futureAfter
    have old := UInt64.le_iff_toNat_le.mp oldActivation
    omega

/-- `funding_lifecycle_support` for a future activation that has not exited. -/
theorem funding_lifecycle_support_unexited {v w : Validator} {before after : Epoch}
    (life : ValidatorLifecycle v w) (epochs : before.toNat ≤ after.toNat)
    (active : isActiveValidator w after = true ∨
      (after < w.activationEpoch ∧ after < w.exitEpoch)) :
    isActiveValidator v before = true ∨
      (before < v.activationEpoch ∧ before < v.exitEpoch) := by
  have exits : after < w.exitEpoch := by
    rcases active with active | future
    · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.2
    · exact future.2
  have farValue : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
  have exit : before < v.exitEpoch := by
    by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
    · have beyond := UInt64.lt_iff_toNat_lt.mp exits
      have bound := w.exitEpoch.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, assigned]
      simp only [FAR_FUTURE_EPOCH]
      omega
    · rw [life.exitEpoch assigned] at exits
      exact UInt64.lt_iff_toNat_lt.mpr (lt_of_le_of_lt epochs
        (UInt64.lt_iff_toNat_lt.mp exits))
  rcases funding_lifecycle_support life epochs (active.imp id And.left) with old | future
  · exact Or.inl old
  · exact Or.inr ⟨future, exit⟩

/-- Under `ActivationExitOrder`, every future activation is unexited.

So before PQ the funded stake counts the same validators as without the exit test. -/
theorem funding_future_unexited {fork : Fork} {s : BeaconState preset fork}
    (order : ∀ v ∈ s.validators.data, v.activationEpoch ≤ v.exitEpoch) {v : Validator}
    (member : v ∈ s.validators.data) {epoch : Epoch} (future : epoch < v.activationEpoch) :
    epoch < v.exitEpoch :=
  UInt64.lt_of_lt_of_le future (order v member)

private theorem funding_source_inactive (v : Validator) (current next : Epoch)
    (nextEq : next.toNat = current.toNat + 1)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ordered : v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat)
    (eligible : v.withdrawableEpoch ≤ next) : isActiveValidator v current = false := by
  have withdrawable := UInt64.le_iff_toNat_le.mp eligible
  have exited : v.exitEpoch ≤ current := UInt64.le_iff_toNat_le.mpr (by omega)
  simp [isActiveValidator, UInt64.not_lt.mpr exited]

/-- The funded stake with an explicit queue of pending consolidations.

During the pass, only the unprocessed suffix supplies pending-source support. -/
def fundingPotential {fork : Fork} (s : BeaconState preset fork)
    (queue : List PendingConsolidation) : Nat :=
  ∑ i ∈ Finset.range s.validators.data.size,
    (s.validators.data[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch s) ||
          (decide (getCurrentEpoch s < v.activationEpoch) &&
            decide (getCurrentEpoch s < v.exitEpoch)) ||
          queue.any (fun c => c.sourceIndex.toNat == i) then
        max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
      else 0).getD 0

/-- The pending consolidations of a state, and none before Electra. -/
def fundingSources {fork : Fork} (s : BeaconState preset fork) : List PendingConsolidation :=
  if electra : .pectra ≤ fork then (s.pendingConsolidations electra).data.toList else []

/-- With the state's own queue, the potential is the funded stake. -/
theorem fundingPotential_eq {fork : Fork} (s : BeaconState preset fork) :
    fundingPotential s (fundingSources s) = fundedStake ⟨fork, s⟩ := by
  unfold fundedStake fundingSources
  rw [funding_sum_zipIdx s.validators.data.toList (fun v i =>
    if isActiveValidator v (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < v.activationEpoch) &&
          decide (getCurrentEpoch s < v.exitEpoch)) ||
        (if electra : .pectra ≤ fork then
          (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
          else false)
      then max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) else 0)]
  by_cases electra : .pectra ≤ fork
  · simp only [fundingPotential, electra, ↓reduceDIte, Array.length_toList,
      Array.getElem?_toList, Array.any_toList]
  · simp [fundingPotential, electra]

/-- Adding pending-consolidation supports cannot lower the funding potential. -/
theorem fundingPotential_mono {fork : Fork} (s : BeaconState preset fork)
    {one two : List PendingConsolidation} (included : ∀ c ∈ one, c ∈ two) :
    fundingPotential s one ≤ fundingPotential s two := by
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    have pending : one.any (fun c => c.sourceIndex.toNat == i) = true →
        two.any (fun c => c.sourceIndex.toNat == i) = true := by
      intro present
      obtain ⟨c, member, eq⟩ := List.any_eq_true.mp present
      exact List.any_eq_true.mpr ⟨c, included c member, eq⟩
    cases active : isActiveValidator v (getCurrentEpoch s) <;>
      cases future : decide (getCurrentEpoch s < v.activationEpoch) <;>
      cases exit : decide (getCurrentEpoch s < v.exitEpoch) <;>
      cases queued : one.any (fun c => c.sourceIndex.toNat == i) <;>
      simp_all

/-- A step that keeps the registry size raises the potential by at most its credits.

Each validator that supports funding after the step supports it before the step.

Each validator's funding must rise by at most its credit.

Each pending source in the later queue is pending, active or not yet activated before the step. -/
theorem fundingPotential_change_of_support {fork : Fork} {s t : BeaconState preset fork}
    (queue beforeQueue : List PendingConsolidation) (credits : Nat → Nat)
    (size : t.validators.data.size = s.validators.data.size)
    (support : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
      t.validators.data[i]? = some w →
      (isActiveValidator w (getCurrentEpoch t) = true ∨
        (getCurrentEpoch t < w.activationEpoch ∧ getCurrentEpoch t < w.exitEpoch)) →
      isActiveValidator v (getCurrentEpoch s) = true ∨
        (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch))
    (pending : ∀ i, queue.any (fun c => c.sourceIndex.toNat == i) = true →
      beforeQueue.any (fun c => c.sourceIndex.toNat == i) = true ∨
        ∃ v, s.validators.data[i]? = some v ∧
          (isActiveValidator v (getCurrentEpoch s) = true ∨
            (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)))
    (funding : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) + credits i) :
    fundingPotential t queue ≤ fundingPotential s beforeQueue +
      ∑ i ∈ Finset.range s.validators.data.size, credits i := by
  unfold fundingPotential
  rw [size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i member
  have inside := Finset.mem_range.mp member
  have found : s.validators.data[i]? = some s.validators.data[i] := by simp [inside]
  have read : t.validators.data[i]? = some t.validators.data[i] := by simp [size, inside]
  simp only [found, read, Option.map_some, Option.getD_some]
  by_cases chosen : (isActiveValidator t.validators.data[i] (getCurrentEpoch t) ||
      (decide (getCurrentEpoch t < t.validators.data[i].activationEpoch) &&
        decide (getCurrentEpoch t < t.validators.data[i].exitEpoch)) ||
      queue.any (fun c => c.sourceIndex.toNat == i)) = true
  · have prior : (isActiveValidator s.validators.data[i] (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < s.validators.data[i].activationEpoch) &&
          decide (getCurrentEpoch s < s.validators.data[i].exitEpoch)) ||
        beforeQueue.any (fun c => c.sourceIndex.toNat == i)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at chosen ⊢
      rcases chosen with recent | queued
      · exact Or.inl (support i _ _ found read recent)
      · rcases pending i queued with queued | ⟨v, same, recent⟩
        · exact Or.inr queued
        · have equal := Option.some.inj (found.symm.trans same)
          exact Or.inl (equal ▸ recent)
    simpa only [chosen, prior, ↓reduceIte] using funding i
  · split <;> simp_all

/-- A step that keeps the registry size and lifecycle raises the potential by at most its credits.

The epoch must not decrease, and each validator's funding must rise by at most its credit.

Each pending source in the later queue is pending, active or not yet activated before the step. -/
theorem fundingPotential_change {fork : Fork} {s t : BeaconState preset fork}
    (queue beforeQueue : List PendingConsolidation) (credits : Nat → Nat)
    (size : t.validators.data.size = s.validators.data.size)
    (life : RegistryLifecycle s t)
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (pending : ∀ i, queue.any (fun c => c.sourceIndex.toNat == i) = true →
      beforeQueue.any (fun c => c.sourceIndex.toNat == i) = true ∨
        ∃ v, s.validators.data[i]? = some v ∧
          (isActiveValidator v (getCurrentEpoch s) = true ∨
            (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)))
    (funding : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) + credits i) :
    fundingPotential t queue ≤ fundingPotential s beforeQueue +
      ∑ i ∈ Finset.range s.validators.data.size, credits i := by
  apply fundingPotential_change_of_support queue beforeQueue credits size _ pending funding
  intro i v w found read recent
  obtain ⟨later, laterRead, lifecycle⟩ := life.validators i v found
  obtain rfl : later = w := Option.some.inj (laterRead.symm.trans read)
  exact funding_lifecycle_support_unexited lifecycle epochs recent

/-- A validator unexited at a later epoch was unexited at an earlier one.

That needs its exit epoch, once assigned, to stay.

Under the funded-stake test, that is all its support needs. -/
theorem funding_support_of_exit {v w : Validator} {before after : Epoch}
    (epochs : before.toNat ≤ after.toNat)
    (exit : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch)
    (active : isActiveValidator w after = true ∨
      (after < w.activationEpoch ∧ after < w.exitEpoch)) :
    isActiveValidator v before = true ∨
      (before < v.activationEpoch ∧ before < v.exitEpoch) := by
  have exits : after < w.exitEpoch := by
    rcases active with active | future
    · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.2
    · exact future.2
  have farValue : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
  have unexited : before < v.exitEpoch := by
    by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
    · have beyond := UInt64.lt_iff_toNat_lt.mp exits
      have bound := w.exitEpoch.toNat_lt
      rw [UInt64.lt_iff_toNat_lt, assigned]
      simp only [FAR_FUTURE_EPOCH]
      omega
    · rw [exit assigned] at exits
      exact UInt64.lt_iff_toNat_lt.mpr (lt_of_le_of_lt epochs
        (UInt64.lt_iff_toNat_lt.mp exits))
  by_cases activated : v.activationEpoch ≤ before
  · exact .inl (by simp [isActiveValidator, activated, unexited])
  · exact .inr ⟨UInt64.not_le.mp activated, unexited⟩

/-- `fundingPotential_change` for a step that keeps each assigned exit.

Every epoch stage keeps each assigned exit, at every fork. -/
theorem fundingPotential_change_of_finiteExit {fork : Fork} {s t : BeaconState preset fork}
    (queue beforeQueue : List PendingConsolidation) (credits : Nat → Nat)
    (size : t.validators.data.size = s.validators.data.size)
    (life : FiniteExitLifecycle s t)
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (pending : ∀ i, queue.any (fun c => c.sourceIndex.toNat == i) = true →
      beforeQueue.any (fun c => c.sourceIndex.toNat == i) = true ∨
        ∃ v, s.validators.data[i]? = some v ∧
          (isActiveValidator v (getCurrentEpoch s) = true ∨
            (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)))
    (funding : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) + credits i) :
    fundingPotential t queue ≤ fundingPotential s beforeQueue +
      ∑ i ∈ Finset.range s.validators.data.size, credits i := by
  apply fundingPotential_change_of_support queue beforeQueue credits size _ pending funding
  intro i v w found read recent
  refine funding_support_of_exit epochs (fun assigned => ?_) recent
  obtain ⟨later, laterRead, lifecycle⟩ := life.validators i v found assigned
  obtain rfl : later = w := Option.some.inj (laterRead.symm.trans read)
  exact lifecycle.exitEpoch assigned

private theorem funding_balance_change {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (registry : t.validators = s.validators)
    (slot : t.slot = s.slot) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  apply fundingPotential_change queue queue _ (congrArg (·.data.size) registry)
    (.of_data (congrArg (·.data) registry)) (by rw [epoch]) (fun _ h => Or.inl h)
  intro i
  have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
    simp [effectiveAt, registry]
  rw [effective]
  omega

private theorem funding_append {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (v : Validator) (amount : Gwei)
    (registry : t.validators.data = s.validators.data.push v)
    (balances : t.balances.data = s.balances.data.push amount)
    (matched : BalancesMatch s) (slot : t.slot = s.slot) :
    fundingPotential t queue ≤ fundingPotential s queue +
      max v.effectiveBalance.toNat amount.toNat := by
  change s.balances.data.size = s.validators.data.size at matched
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  unfold fundingPotential
  rw [registry, Array.size_push, Finset.sum_range_succ]
  have old : (∑ i ∈ Finset.range s.validators.data.size,
      ((s.validators.data.push v)[i]?.map fun w =>
        if isActiveValidator w (getCurrentEpoch t) ||
            (decide (getCurrentEpoch t < w.activationEpoch) &&
              decide (getCurrentEpoch t < w.exitEpoch)) ||
            queue.any (fun c => c.sourceIndex.toNat == i) then
          max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i)
        else 0).getD 0) =
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun w =>
          if isActiveValidator w (getCurrentEpoch s) ||
              (decide (getCurrentEpoch s < w.activationEpoch) &&
                decide (getCurrentEpoch s < w.exitEpoch)) ||
              queue.any (fun c => c.sourceIndex.toNat == i) then
            max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
          else 0).getD 0 := by
    apply Finset.sum_congr rfl
    intro i member
    have inside := Finset.mem_range.mp member
    have balanceInside : i < s.balances.data.size := by simpa [matched] using inside
    simp only [effectiveAt, actualBalanceAt, registry, balances,
      Array.getElem?_push_lt inside, Array.getElem?_push_lt balanceInside,
      getElem?_pos s.validators.data i inside, getElem?_pos s.balances.data i balanceInside,
      epoch]
  rw [old]
  apply Nat.add_le_add_left
  have lastBalance : (s.balances.data.push amount)[s.validators.data.size]? = some amount := by
    rw [← matched, Array.getElem?_push_size]
  simp only [effectiveAt, actualBalanceAt, registry, balances, lastBalance,
    Array.getElem?_push_size, Option.map_some, Option.getD_some]
  split <;> omega

/-- Adding a validator raises the potential by at most its amount. -/
theorem funding_registration {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue + amount.toNat := by
  obtain ⟨registry, balances⟩ := addValidatorToRegistry_push ok matched
  have cap := UInt64.le_iff_toNat_le.mp
    (getValidatorFromDeposit_effectiveBalance_le (preset := preset) (fork := fork) key credentials
      amount)
  simpa only [Nat.max_eq_right cap] using
    funding_append queue _ amount registry balances matched (addValidatorToRegistry_slot ok)

/-- Effective-balance updates do not raise the potential. -/
theorem funding_effective_updates {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (ok : processEffectiveBalanceUpdates s = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue := by
  have slot := (frame_processEffectiveBalanceUpdates ok).slot
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  have bound := fundingPotential_change queue queue (fun _ => 0)
    (sameSizes_processEffectiveBalanceUpdates ok).1
    (registryLifecycle_processEffectiveBalanceUpdates ok)
    (by rw [epoch]) (fun _ h => Or.inl h)
    (fun i => by simpa using processEffectiveBalanceUpdates_max_le ok i)
  simpa using bound

/-- The potential's view of a validator reads only its activation and exit epochs. -/
private theorem funding_support_eq {w w' : Validator}
    (same : withoutEffective w' = withoutEffective w) (epoch : Epoch) :
    (isActiveValidator w' epoch ||
        (decide (epoch < w'.activationEpoch) && decide (epoch < w'.exitEpoch))) =
      (isActiveValidator w epoch ||
        (decide (epoch < w.activationEpoch) && decide (epoch < w.exitEpoch))) := by
  have activation : w'.activationEpoch = w.activationEpoch := congrArg (·.activationEpoch) same
  have exit : w'.exitEpoch = w.exitEpoch := congrArg (·.exitEpoch) same
  simp only [isActiveValidator, activation, exit]

/-- Moving `moved` from an inactive source to a target does not raise the potential.

The registry may change only in the effective balance of the target, by at most `moved`. -/
private theorem fundingPotential_transfer {fork : Fork} {s t : BeaconState preset fork}
    (c : PendingConsolidation) (rest : List PendingConsolidation) (v : Validator) (moved : Nat)
    (size : t.validators.data.size = s.validators.data.size)
    (same : ∀ i : Nat, (t.validators.data[i]?).map withoutEffective =
      (s.validators.data[i]?).map withoutEffective)
    (raised : ∀ i, effectiveAt ⟨fork, t⟩ i ≤ effectiveAt ⟨fork, s⟩ i +
      if i = c.targetIndex.toNat then moved else 0)
    (slot : t.slot = s.slot)
    (found : s.validators.data[c.sourceIndex.toNat]? = some v)
    (inactive : isActiveValidator v (getCurrentEpoch s) = false)
    (activated : v.activationEpoch ≤ getCurrentEpoch s)
    (absent : ∀ d ∈ rest, d.sourceIndex ≠ c.sourceIndex)
    (funded : moved ≤ v.effectiveBalance.toNat)
    (balances : ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
      if i = c.targetIndex.toNat then moved else 0) :
    fundingPotential t rest ≤ fundingPotential s (c :: rest) := by
  let before := fun i => (s.validators.data[i]?.map fun w =>
    if isActiveValidator w (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < w.activationEpoch) &&
          decide (getCurrentEpoch s < w.exitEpoch)) ||
        (c :: rest).any (fun d => d.sourceIndex.toNat == i) then
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) else 0).getD 0
  let after := fun i => (t.validators.data[i]?.map fun w =>
    if isActiveValidator w (getCurrentEpoch t) ||
        (decide (getCurrentEpoch t < w.activationEpoch) &&
          decide (getCurrentEpoch t < w.exitEpoch)) ||
        rest.any (fun d => d.sourceIndex.toNat == i) then
      max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) else 0).getD 0
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  -- Each position of `t` holds the validator of `s` up to its effective balance.
  have lookup : ∀ (i : Nat) (w : Validator), s.validators.data[i]? = some w →
      ∃ w', t.validators.data[i]? = some w' ∧ withoutEffective w' = withoutEffective w := by
    intro i w read
    have view := same i
    rw [read] at view
    cases later : t.validators.data[i]? with
    | none => simp [later] at view
    | some w' =>
      simp only [later, Option.map_some, Option.some.injEq] at view
      exact ⟨w', rfl, view⟩
  have point : ∀ i, after i + (if i = c.sourceIndex.toNat then moved else 0) ≤
      before i + (if i = c.targetIndex.toNat then moved else 0) := by
    intro i
    have credit := balances i
    have raise := raised i
    cases read : s.validators.data[i]? with
    | none =>
      have gone : t.validators.data[i]? = none := by
        have view := same i
        rw [read] at view
        simpa using view
      have away : i ≠ c.sourceIndex.toNat := by
        rintro rfl
        rw [found] at read
        cases read
      simp [after, before, read, gone, away]
    | some w =>
      obtain ⟨w', later, kept⟩ := lookup i w read
      have support := funding_support_eq kept (getCurrentEpoch s)
      by_cases source : i = c.sourceIndex.toNat
      · subst i
        rw [found, Option.some.injEq] at read
        subst w
        have noSource :
            rest.any (fun d => d.sourceIndex.toNat == c.sourceIndex.toNat) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨d, member, eq⟩ := List.any_eq_true.mp yes
          exact absent d member (UInt64.toNat_inj.mp (by simpa using eq))
        have eff : effectiveAt ⟨fork, s⟩ c.sourceIndex.toNat = v.effectiveBalance.toNat := by
          simp [effectiveAt, found]
        simp only [inactive, UInt64.not_lt.mpr activated, decide_false, Bool.false_and,
          Bool.false_or] at support
        simp only [after, before, later, found, epoch, support, Option.map_some,
          Option.getD_some, noSource, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          List.any_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, Nat.zero_add]
        have := Nat.le_max_left (effectiveAt ⟨fork, s⟩ c.sourceIndex.toNat)
          (actualBalanceAt ⟨fork, s⟩ c.sourceIndex.toNat)
        split <;> omega
      · simp only [after, before, later, read, epoch, support, Option.map_some, Option.getD_some,
          source, ↓reduceIte, Nat.add_zero, List.any_cons,
          show (c.sourceIndex.toNat == i) = false by simp [Ne.symm source], Bool.false_or]
        split
        · by_cases target : i = c.targetIndex.toNat <;>
            simp only [target, ↓reduceIte, Nat.add_zero] at raise credit ⊢ <;> omega
        · exact Nat.zero_le _
  have total := Finset.sum_le_sum (s := Finset.range s.validators.data.size)
    (fun i _ => point i)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    inside, ↓reduceIte] at total
  change (∑ i ∈ Finset.range t.validators.data.size, after i) ≤
    ∑ i ∈ Finset.range s.validators.data.size, before i
  rw [size]
  split at total <;> omega

/-- From PQ the frozen raise keeps the balances, the slot and the other fields of each validator.

It raises the effective balance of its target by at most its amount. -/
private theorem funding_frozen_raise {fork : Fork} {pq : .pq ≤ fork} {u t : BeaconState preset fork}
    {target : ValidatorIndex} {amount : Gwei}
    (frozen : increaseFrozenEffectiveBalance u pq target amount = .ok t) :
    t.balances = u.balances ∧ t.slot = u.slot ∧
      t.validators.data.size = u.validators.data.size ∧
      (∀ i : Nat, (t.validators.data[i]?).map withoutEffective =
        (u.validators.data[i]?).map withoutEffective) ∧
      ∀ i, effectiveAt ⟨fork, t⟩ i ≤ effectiveAt ⟨fork, u⟩ i +
        if i = target.toNat then amount.toNat else 0 := by
  unfold increaseFrozenEffectiveBalance at frozen
  obtain ⟨x, read, rest⟩ := bind_ok_iff.mp frozen
  split at rest
  · cases rest
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => Nat.le_add_right _ _⟩
  split at rest
  · cases rest
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => Nat.le_add_right _ _⟩
  obtain ⟨sum, summed, set⟩ := bind_ok_iff.mp rest
  simp only [liftArith, mapError_ok_iff] at summed
  have sumNat := (Base.Uint64.addChecked_ok_iff.mp summed).2
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have readAt : u.validators.data[target.toNat]? = some x := getValidator_eq_ok_iff.mp read
  refine ⟨rfl, rfl, by simp [BeaconState.putValidator], fun i => ?_, fun i => ?_⟩
  · by_cases at_ : i = target.toNat
    · subst i
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self inside, readAt, Option.map_some]
    · simp [BeaconState.putValidator, Ne.symm at_]
  · by_cases at_ : i = target.toNat
    · subst i
      -- The target gains at most the amount: `min (e + a - a mod i) m ≤ e + a`.
      have modLe := Nat.mod_le amount.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      have subNat : (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
          sum.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
        rw [UInt64.toNat_sub_of_le, UInt64.toNat_mod]
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
        omega
      have minLe : (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
          (withdrawalMaxEffectiveBalance preset fork x)).toNat ≤
          (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat :=
        UInt64.le_iff_toNat_le.mp Std.min_le_left
      simp only [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self inside, readAt, Option.map_some, Option.getD_some, ↓reduceIte]
      omega
    · simp [effectiveAt, BeaconState.putValidator, Ne.symm at_]

private theorem funding_transfer_balances {fork : Fork} {s lowered t : BeaconState preset fork}
    {source target : ValidatorIndex} {amount : Gwei}
    (debit : decreaseBalance s source amount = .ok lowered)
    (credit : increaseBalance lowered target amount = .ok t) :
    ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
      if i = target.toNat then amount.toNat else 0 := by
  intro i
  cases found : s.balances.data[i]? with
  | some balance =>
    obtain ⟨low, lowFound, lowEq⟩ := balance_decreaseBalance debit found
    obtain ⟨high, highFound, highEq⟩ := balance_increaseBalance credit lowFound
    simp only [actualBalanceAt, found, highFound, Option.map_some, Option.getD_some]
    by_cases hs : source.toNat = i <;> by_cases ht : target.toNat = i <;>
      simp_all
    omega
  | none =>
    have size := (sameSizes_increaseBalance credit).2.trans (sameSizes_decreaseBalance debit).2
    have outside := Array.getElem?_eq_none_iff.mp found
    have final : t.balances.data[i]? = none := Array.getElem?_eq_none (by omega)
    simp [actualBalanceAt, found, final]

/-- The pass of pending consolidations does not raise the potential.

The potential may also count `extra` supports, kept by every source that cannot withdraw at `next`.

The pass moves only sources that can withdraw at `next`, so it never moves an extra support. -/
theorem funding_pass_consolidations_extra {fork : Fork} {next : Epoch}
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (extra : List PendingConsolidation) :
    ∀ {queue : List PendingConsolidation} {s : BeaconState preset fork} {result},
      passPendingConsolidations next s queue = .ok result →
      next.toNat = (getCurrentEpoch s).toNat + 1 →
      (queue.map (·.sourceIndex)).Nodup →
      (∀ c ∈ queue, ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat) →
      (∀ d ∈ extra, ∃ w, s.validators.data[d.sourceIndex.toNat]? = some w ∧
        next < w.withdrawableEpoch) →
      fundingPotential result.1 (queue.drop result.2 ++ extra) ≤ fundingPotential s (queue ++ extra)
  | [], s, result, ok, _, _, _, _ => by
    cases ok
    exact Nat.le_refl _
  | c :: rest, s, result, ok, nextEq, distinct, sources, kept => by
    have distinct' := List.nodup_cons.mp distinct
    obtain ⟨v, found, activated, ordered⟩ := sources c (by simp)
    have read : getValidator s c.sourceIndex = .ok v := by simp [getValidator, found]
    unfold passPendingConsolidations at ok
    rw [show liftAccessor (getValidator s c.sourceIndex) =
      (Except.ok v : Except TransitionError _) by simp [read, liftAccessor, Except.mapError]] at ok
    simp only [bind_ok_iff, Except.ok.injEq, exists_eq_left'] at ok
    by_cases slashed : v.slashed = true
    · simp only [slashed, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨result', passed, rfl⟩ := ok
      have ih := funding_pass_consolidations_extra delay extra passed nextEq distinct'.2
        (fun d member => sources d (List.mem_cons_of_mem c member)) kept
      exact ih.trans (fundingPotential_mono s (fun d member => List.mem_cons_of_mem c member))
    · simp only [slashed] at ok
      by_cases waits : next < v.withdrawableEpoch
      · simp only [waits, ↓reduceIte, pure, Except.pure] at ok
        cases ok
        exact Nat.le_refl _
      · simp only [waits, ↓reduceIte, pure, Except.pure] at ok
        obtain ⟨balance, balanceOk, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨lowered, loweredOk, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨raised, raisedOk, ok⟩ := bind_ok_iff.mp ok
        have debit := liftAccessor_ok.mp loweredOk
        have credit := liftAccessor_ok.mp raisedOk
        let moved := min balance v.effectiveBalance
        -- From PQ the target may also gain effective balance, at most the amount it receives.
        obtain ⟨frozen, raise, ok⟩ : ∃ frozen : BeaconState preset fork,
            (frozen.balances = raised.balances ∧ frozen.slot = raised.slot ∧
              frozen.validators.data.size = raised.validators.data.size ∧
              (∀ i : Nat, (frozen.validators.data[i]?).map withoutEffective =
                (raised.validators.data[i]?).map withoutEffective) ∧
              ∀ i, effectiveAt ⟨fork, frozen⟩ i ≤ effectiveAt ⟨fork, raised⟩ i +
                if i = c.targetIndex.toNat then moved.toNat else 0) ∧
            (passPendingConsolidations next frozen rest >>= fun x => Except.ok (x.1, x.2 + 1)) =
              Except.ok result := by
          split at ok
          · obtain ⟨frozen, frozenOk, ok⟩ := bind_ok_iff.mp ok
            exact ⟨frozen, funding_frozen_raise (liftAccessor_ok.mp frozenOk), ok⟩
          · obtain ⟨frozen, frozenOk, ok⟩ := bind_ok_iff.mp ok
            cases frozenOk
            exact ⟨raised, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => Nat.le_add_right _ _⟩, ok⟩
        obtain ⟨result', passed, ok⟩ := bind_ok_iff.mp ok
        cases ok
        have registry := (increaseBalance_validators credit).trans
          (decreaseBalance_validators debit)
        have slot : frozen.slot = s.slot := raise.2.1.trans
          ((frame_increaseBalance credit).slot.trans (frame_decreaseBalance debit).slot)
        have epoch : getCurrentEpoch frozen = getCurrentEpoch s := by
          simp [getCurrentEpoch, slot]
        -- Each source keeps its epochs, which the frozen raise does not write.
        have lookup : ∀ (i : Nat) (w : Validator), s.validators.data[i]? = some w → ∃ w',
            frozen.validators.data[i]? = some w' ∧ withoutEffective w' = withoutEffective w := by
          intro i w read
          have view := raise.2.2.2.1 i
          rw [registry, read] at view
          cases later : frozen.validators.data[i]? with
          | none => simp [later] at view
          | some w' =>
            simp only [later, Option.map_some, Option.some.injEq] at view
            exact ⟨w', rfl, view⟩
        have ih := funding_pass_consolidations_extra delay extra passed (epoch ▸ nextEq)
          distinct'.2 (by
            intro d member
            obtain ⟨w, found, activated, ordered⟩ := sources d (List.mem_cons_of_mem c member)
            obtain ⟨w', read, same⟩ := lookup _ w found
            have activation : w'.activationEpoch = w.activationEpoch :=
              congrArg (·.activationEpoch) same
            have exit : w'.exitEpoch = w.exitEpoch := congrArg (·.exitEpoch) same
            have withdrawable : w'.withdrawableEpoch = w.withdrawableEpoch :=
              congrArg (·.withdrawableEpoch) same
            exact ⟨w', read, by rw [activation, epoch]; exact activated,
              by rw [exit, withdrawable]; exact ordered⟩)
          (fun d member => by
            obtain ⟨w, found, later⟩ := kept d member
            obtain ⟨w', read, same⟩ := lookup _ w found
            have withdrawable : w'.withdrawableEpoch = w.withdrawableEpoch :=
              congrArg (·.withdrawableEpoch) same
            exact ⟨w', read, by rw [withdrawable]; exact later⟩)
        have one := fundingPotential_transfer c (rest ++ extra) v moved.toNat
          (raise.2.2.1.trans (by rw [registry])) (fun i => by rw [raise.2.2.2.1 i, registry])
          (fun i => by
            have bound := raise.2.2.2.2 i
            simp only [effectiveAt, registry] at bound ⊢
            exact bound)
          slot found
          (funding_source_inactive v _ _ nextEq delay ordered (UInt64.not_lt.mp waits))
          activated (by
            intro d member equal
            rcases List.mem_append.mp member with old | added
            · exact distinct'.1 (List.mem_map.mpr ⟨d, old, equal⟩)
            -- An extra support cannot withdraw at `next`, and the source can.
            · obtain ⟨w, read, later⟩ := kept d added
              rw [equal, found] at read
              cases read
              exact waits later)
          (UInt64.le_iff_toNat_le.mp Std.min_le_right) (fun i => by
            have transfer := funding_transfer_balances debit credit i
            simp only [actualBalanceAt, raise.1] at transfer ⊢
            exact transfer)
        exact ih.trans one

/-- The pass of pending consolidations does not raise the potential of its own queue. -/
private theorem funding_pass_consolidations {fork : Fork} {next : Epoch}
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {queue : List PendingConsolidation} {s : BeaconState preset fork} {result}
    (ok : passPendingConsolidations next s queue = .ok result)
    (nextEq : next.toNat = (getCurrentEpoch s).toNat + 1)
    (distinct : (queue.map (·.sourceIndex)).Nodup)
    (sources : ∀ c ∈ queue, ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
      v.activationEpoch ≤ getCurrentEpoch s ∧
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        v.withdrawableEpoch.toNat) :
    fundingPotential result.1 (queue.drop result.2) ≤ fundingPotential s queue := by
  simpa only [List.append_nil] using
    funding_pass_consolidations_extra delay [] ok nextEq distinct sources (by simp)

private theorem funding_consolidations {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (distinct : ((s.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup)
    (sources : ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    (ok : processPendingConsolidations s electra = .ok t) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨next, nextOk, result, passed, rfl⟩ := ok
  have nextEq := (Uint64.addChecked_ok_iff.mp
    (mapError_ok_iff.mp (liftAccessor_ok.mp nextOk))).2
  simp only [UInt64.toNat_one] at nextEq
  have bound := funding_pass_consolidations delay passed nextEq distinct sources
  rw [← fundingPotential_eq, ← fundingPotential_eq]
  simp only [fundingSources, electra, ↓reduceDIte]
  have takeEq : ((s.pendingConsolidations electra).data.toList.drop result.2).take
      ((s.pendingConsolidations electra).data.size - result.2) =
      (s.pendingConsolidations electra).data.toList.drop result.2 :=
    List.take_of_length_le (by simp)
  convert bound using 1
  simp only [fundingPotential, Array.toList_extract, takeEq, effectiveAt, actualBalanceAt,
    getCurrentEpoch]
  congr 3

private theorem funding_consolidations_invariant {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (holds : PendingConsolidationInvariant config s)
    (ok : processPendingConsolidations s electra = .ok t) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  obtain ⟨distinct, sources⟩ := holds electra
  apply funding_consolidations electra delay distinct ?_ ok
  intro c member
  obtain ⟨v, found, activated, ordered, _⟩ := sources c member
  exact ⟨v, found, activated, ordered⟩

/-- Before Gloas, the deposit churn is at most the activation and exit churn cap. -/
private theorem depositChurnLimit_le_max {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) {churn : Gwei}
    (churnOk : depositChurnLimit config s = .ok churn) :
    churn.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat :=
  Apriori.depositChurnLimit_le_depositCapFor (gloas := false) (fun _ => early) churnOk

/-! ### PQ pending deposits, as the funding fold reads them -/

/-- A write that keeps the slot, the balances, the queue and each validator's funding fields.

The fields are the exit and withdrawable epochs and the effective balance. -/
private structure PqKeep {fork : Fork} (u t : BeaconState preset fork) : Prop where
  slot : t.slot = u.slot
  balances : t.balances = u.balances
  queue : t.pendingConsolidations = u.pendingConsolidations
  size : t.validators.data.size = u.validators.data.size
  fields : ∀ (i : Nat) (v : Validator), u.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch

private theorem PqKeep.refl {fork : Fork} (u : BeaconState preset fork) : PqKeep u u :=
  ⟨rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, rfl⟩⟩

private theorem PqKeep.trans {fork : Fork} {u m t : BeaconState preset fork}
    (one : PqKeep u m) (two : PqKeep m t) : PqKeep u t := by
  refine ⟨two.slot.trans one.slot, two.balances.trans one.balances, two.queue.trans one.queue,
    two.size.trans one.size, fun i v found => ?_⟩
  obtain ⟨w, read, e1, x1, d1⟩ := one.fields i v found
  obtain ⟨z, read', e2, x2, d2⟩ := two.fields i w read
  exact ⟨z, read', e2.trans e1, x2.trans x1, d2.trans d1⟩

/-- A write of one validator that keeps its funding fields. -/
private theorem PqKeep.setValidatorAt {fork : Fork} {u t : BeaconState preset fork} {i : Nat}
    {v' : Validator} (set : u.setValidatorAt i v' = .ok t)
    (keep : ∀ v, u.validators.data[i]? = some v → v'.effectiveBalance = v.effectiveBalance ∧
      v'.exitEpoch = v.exitEpoch ∧ v'.withdrawableEpoch = v.withdrawableEpoch) :
    PqKeep u t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, rfl, by simp [BeaconState.putValidator], fun j v found => ?_⟩
  by_cases same : i = j
  · subst same
    exact ⟨v', by simp [BeaconState.putValidator, inside], keep v found⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using found,
      rfl, rfl, rfl⟩

private theorem PqKeep.setValidator {fork : Fork} {u t : BeaconState preset fork}
    {i : ValidatorIndex} {v' : Validator} (set : u.setValidator i v' = .ok t)
    (keep : ∀ v, u.validators.data[i.toNat]? = some v → v'.effectiveBalance = v.effectiveBalance ∧
      v'.exitEpoch = v.exitEpoch ∧ v'.withdrawableEpoch = v.withdrawableEpoch) :
    PqKeep u t :=
  PqKeep.setValidatorAt (by rwa [← setValidator_eq_setValidatorAt]) keep

/-- Joining the attesting set writes the churn, the records and perhaps the activation epoch. -/
private theorem PqKeep.moveToAttestingSet {fork : Fork} {u t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (moved : Consensus.moveToAttestingSet config u pq index balance = .ok (t, epoch)) :
    PqKeep u t := by
  unfold Consensus.moveToAttestingSet at moved
  simp only [bind_ok_iff] at moved
  obtain ⟨⟨churned, booked⟩, churnOk, moved⟩ := moved
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, moved⟩ := moved
  dsimp only at moved
  split at moved
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨_, set, rfl, rfl⟩ := moved
    have read := getValidator_eq_ok_iff.mp found
    have second := PqKeep.setValidator set fun w atI => by
      rw [read] at atI
      cases atI
      exact ⟨rfl, rfl, rfl⟩
    refine PqKeep.trans ?_ second
    exact ⟨rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, rfl⟩⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨rfl, rfl⟩ := moved
    exact ⟨rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, rfl⟩⟩

/-- A replacement moves the entrant to the attesting set and ends a record of the replaced one. -/
private theorem PqKeep.replaceSmallest {fork : Fork} {u t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {won : Bool}
    (run : replaceSmallestAttestingValidator config u pq index balance = .ok (t, won)) :
    PqKeep u t := by
  rcases replaceSmallestAttestingValidator_cases run with ⟨-, rfl⟩ | ⟨-, _, replaced⟩
  · exact PqKeep.refl _
  unfold replaceAttestingValidator at replaced
  simp only [bind_ok_iff] at replaced
  obtain ⟨⟨moved, _⟩, movedOk, replaced⟩ := replaced
  have first := PqKeep.moveToAttestingSet movedOk
  dsimp only at replaced
  repeat' split at replaced
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at replaced)
    | (simp only [pure, Except.pure, Except.ok.injEq] at replaced
       subst replaced
       exact first.trans ⟨rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, rfl⟩⟩)

/-- A write after the balance step of a PQ deposit.

It keeps the slot, the balances, the queue and the registry size.

Each validator keeps its effective balance.

Each validator keeps its exit and withdrawable epochs, or starts to exit now.

A validator that starts to exit is withdrawable after the withdrawal delay. -/
private structure PqTail {fork : Fork} (u t : BeaconState preset fork) : Prop where
  slot : t.slot = u.slot
  balances : t.balances = u.balances
  queue : t.pendingConsolidations = u.pendingConsolidations
  size : t.validators.data.size = u.validators.data.size
  fields : ∀ (i : Nat) (v : Validator), u.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      w.effectiveBalance = v.effectiveBalance ∧
      ((w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
        (w.exitEpoch = getCurrentEpoch u ∧ w.withdrawableEpoch.toNat =
          (getCurrentEpoch u).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))

private theorem PqKeep.tail {fork : Fork} {u t : BeaconState preset fork} (kept : PqKeep u t) :
    PqTail (config := config) u t := by
  refine ⟨kept.slot, kept.balances, kept.queue, kept.size, fun i v found => ?_⟩
  obtain ⟨w, read, e, x, d⟩ := kept.fields i v found
  exact ⟨w, read, e, .inl ⟨x, d⟩⟩

/-- From PQ, a pending deposit leaves the funding fields, credits a known key, or adds a validator.

A known key whose exit is assigned gets only the credit, since it cannot return through refill.

After a new validator, a write keeps the fields or starts its exit. -/
private theorem applyPendingDepositPq_steps {fork : Fork} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {d : PendingDeposit}
    (computed : applyPendingDepositPq config checks s pq d = .ok t) :
    (s.validators.data.findIdx? (·.pubkey == d.pubkey) = none ∧ PqKeep s t) ∨
      (∃ (position : Nat) (index : ValidatorIndex) (u : BeaconState preset fork),
        s.validators.data.findIdx? (·.pubkey == d.pubkey) = some position ∧
        index.toNat = position ∧ increaseBalance s index d.amount = .ok u ∧ PqKeep u t ∧
        ((∀ v, s.validators.data[position]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH) →
          t = u)) ∨
      ∃ u, s.validators.data.findIdx? (·.pubkey == d.pubkey) = none ∧
        addValidatorToRegistry s d.pubkey d.withdrawalCredentials d.amount = .ok u ∧
        PqTail (config := config) u t := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · rename_i position located
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨index, converted, top⟩ := computed
    have indexEq := (Uint64.ofNatChecked_ok_iff.mp converted).2
    unfold applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    refine .inr (.inl ⟨position, index, credited, located, indexEq, credit, ?_, ?_⟩)
    · split at rest
      · obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
        obtain ⟨⟨_, _⟩, replace, rest⟩ := bind_ok_iff.mp rest
        cases rest
        exact PqKeep.replaceSmallest replace
      · cases rest; exact PqKeep.refl _
    · intro exited
      -- A validator with an assigned exit is no refill candidate.
      have same : credited.validators = s.validators := increaseBalance_validators credit
      have notCandidate : isRefillCandidate credited pq index = false := by
        unfold isRefillCandidate
        cases read : credited.validators.data[index.toNat]? with
        | none => rfl
        | some v =>
          have assigned := exited v (by rwa [same, indexEq] at read)
          simp [assigned]
      split at rest
      · rename_i candidate
        simp [notCandidate] at candidate
      · cases rest; rfl
  rename_i unknown
  have none : s.validators.data.findIdx? (·.pubkey == d.pubkey) = none := by
    cases found : s.validators.data.findIdx? (·.pubkey == d.pubkey) with
    | none => rfl
    | some position => exact absurd found (unknown position)
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest; exact .inl ⟨none, PqKeep.refl _⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, vFound, branch⟩ := rest
  refine .inr (.inr ⟨added, none, add, ?_⟩)
  have slot : added.slot = s.slot := addValidatorToRegistry_slot add
  have epoch : getCurrentEpoch added = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  have refund {u : BeaconState preset fork} (fast : (do
      let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      PqTail (config := config) added u := by
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at fast
    obtain ⟨w, wOk, set⟩ := fast
    have wEq := (Uint64.addChecked_ok_iff.mp wOk).2
    have read := getValidator_eq_ok_iff.mp vFound
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨rfl, rfl, rfl, by simp [BeaconState.putValidator], fun j z found => ?_⟩
    by_cases hit : index.toNat = j
    · subst hit
      rw [read] at found
      cases found
      refine ⟨{ v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w },
        by simp [BeaconState.putValidator, inside], rfl, .inr ⟨by rw [epoch], ?_⟩⟩
      rw [epoch]
      exact wEq
    · exact ⟨z, by simpa [BeaconState.putValidator, Array.getElem?_set, hit] using found,
        rfl, .inl ⟨rfl, rfl⟩⟩
  split at branch
  · -- A registered XMSS validator gets only a registration.
    cases branch
    exact PqKeep.tail ⟨rfl, rfl, rfl, rfl, fun _ v found => ⟨v, found, rfl, rfl, rfl⟩⟩
  · exact refund branch

/-- The pending deposits of an epoch, with any applicator, end with one pass from the front. -/
private theorem funding_process_writes {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {applyOne}
    (computed : processPendingDeposits config checks s electra applyOne = .ok t) :
    ∃ nextEpoch churn available finalizedSlot pass pending carried,
      liftArith (Uint64.addChecked (getCurrentEpoch s) 1) = .ok nextEpoch ∧
      depositChurnLimit config s = .ok churn ∧
      liftArith (Uint64.addChecked (s.depositBalanceToConsume electra) churn) = .ok available ∧
      liftArith (computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      passPendingDeposits config checks (depositWaits s finalizedSlot) nextEpoch available
          s 0 0 #[] (s.pendingDeposits electra).data.toList applyOne = .ok pass ∧
        t = { pass.1.state with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => carried } ∧
        carried.toNat =
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat else 0 := by
  unfold processPendingDeposits at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  all_goals refine ⟨_, _, _, _, _, _, _, liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›,
    liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›, ‹_›, rfl, ?_⟩
  · rename_i reached _ _ subtracted
    rw [ite_eq_left_of_eq_true _ _ (eq_true reached)]
    exact (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp subtracted))).2
  · rename_i unreached
    rw [ite_eq_right_of_eq_false _ _ (eq_false unreached)]
    rfl

/-- The pending deposits spend at most the carry plus the churn that they read. -/
private theorem funding_deposit_spending_churn {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {applyOne}
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    ∃ nextEpoch churn available finalizedSlot pass,
      liftArith (Uint64.addChecked (getCurrentEpoch s) 1) = .ok nextEpoch ∧
      depositChurnLimit config s = .ok churn ∧
      passPendingDeposits config checks (depositWaits s finalizedSlot) nextEpoch available
        s 0 0 #[] (s.pendingDeposits electra).data.toList applyOne = .ok pass ∧
      t.validators = pass.1.state.validators ∧ t.balances = pass.1.state.balances ∧
      t.slot = pass.1.state.slot ∧
      pass.1.processed.toNat + (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, _, carried, nextOk, churnOk,
    availableOk, _, passed, rfl, carriedEq⟩ := funding_process_writes ok
  refine ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    rfl, rfl, rfl, ?_⟩
  have processed := UInt64.le_iff_toNat_le.mp
    (passPendingDeposits_processed_le passed (by simp))
  have availableEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  change pass.1.processed.toNat + carried.toNat ≤ _
  rw [carriedEq]
  split <;> omega

private theorem funding_deposit_spending {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    {applyOne} (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    ∃ nextEpoch churn available finalizedSlot pass,
      liftArith (Uint64.addChecked (getCurrentEpoch s) 1) = .ok nextEpoch ∧
      depositChurnLimit config s = .ok churn ∧
      passPendingDeposits config checks (depositWaits s finalizedSlot) nextEpoch available
        s 0 0 #[] (s.pendingDeposits electra).data.toList applyOne = .ok pass ∧
      t.validators = pass.1.state.validators ∧ t.balances = pass.1.state.balances ∧
      t.slot = pass.1.state.slot ∧
      pass.1.processed.toNat + (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + Apriori.depositCapFor config gloas := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    validators, balances, slot, bound⟩ := funding_deposit_spending_churn electra ok
  have churnBound := Apriori.depositChurnLimit_le_depositCapFor flag churnOk
  exact ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    validators, balances, slot, by omega⟩

private theorem funding_deposit_selection {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} {nextEpoch : Epoch}
    (ok : applyPendingDeposit config checks s deposit = .ok t)
    (i : Nat) (selected : ∀ v, s.validators.data[i]? = some v →
      ¬ v.withdrawableEpoch < nextEpoch) :
    ∀ v, t.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch := by
  intro v found
  have fresh (v : Validator)
      (same : v.withdrawableEpoch = FAR_FUTURE_EPOCH) : ¬ v.withdrawableEpoch < nextEpoch := by
    rw [same, UInt64.lt_iff_toNat_lt]
    have := nextEpoch.toNat_lt
    change ¬ (2 ^ 64 - 1 < nextEpoch.toNat)
    omega
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact selected v found
  · rw [increaseBalance_validators raised] at found
    exact selected v found
  · rcases addValidatorToRegistry_validator added found with old | rfl
    · exact selected v old
    · exact fresh _ rfl

private theorem funding_withdrawn_deposit {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} {nextEpoch : Epoch} {exited : Bool}
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    (ok : applyPendingDeposit config checks s deposit = .ok t)
    (i : Nat) (selected : ∀ v, s.validators.data[i]? = some v →
      ¬ v.withdrawableEpoch < nextEpoch) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
  unfold depositTargetStatus at status
  split at status
  · rename_i position found
    simp only [bind_ok_iff] at status
    obtain ⟨index, converted, validator, read, status⟩ := status
    have indexEq := (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    replace read := getValidator_eq_ok_iff.mp read
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at status
    have withdrawn : validator.withdrawableEpoch < nextEpoch := by
      exact of_decide_eq_true status.2
    have other : i ≠ position := by
      intro same
      subst i
      rw [indexEq] at read
      exact selected validator read withdrawn
    have kept := (applyPendingDeposit_known_balances found ok).2 i other
    simp only [actualBalanceAt, kept]
  · cases status

private theorem funding_selected_credit {fork : Fork} (s t : BeaconState preset fork)
    (indices : Finset Nat) :
    (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
      balanceCredits s t := by
  have restrict : (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      ∑ i ∈ indices ∩ Finset.range t.balances.data.size,
        (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i inside outside
    have beyond : t.balances.data.size ≤ i := by simpa [inside] using outside
    simp [actualBalanceAt, Array.getElem?_eq_none beyond]
  rw [restrict]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; omega)

private theorem funding_supported_balance_change {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (registry : t.validators = s.validators)
    (slot : t.slot = s.slot) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun v =>
          if isActiveValidator v (getCurrentEpoch s) ||
              (decide (getCurrentEpoch s < v.activationEpoch) &&
                decide (getCurrentEpoch s < v.exitEpoch)) ||
              queue.any (fun c => c.sourceIndex.toNat == i) then
            actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
          else 0).getD 0 := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  unfold fundingPotential
  rw [registry, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
    simp [effectiveAt, registry]
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some, epoch, effective]
    split <;> omega

private theorem funding_withdrawn_support (v : Validator) (epoch : Epoch)
    (ordered : v.exitEpoch ≤ v.withdrawableEpoch) (withdrawn : v.withdrawableEpoch ≤ epoch) :
    isActiveValidator v epoch = false ∧ ¬ epoch < v.exitEpoch := by
  have exited : v.exitEpoch ≤ epoch := UInt64.le_trans ordered withdrawn
  exact ⟨by simp [isActiveValidator, UInt64.not_lt.mpr exited], UInt64.not_lt.mpr exited⟩

private theorem funding_balance_selection {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (registry : t.validators = s.validators)
    (slot : t.slot = s.slot) (ordered : ExitsOrdered s) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun v =>
          if v.withdrawableEpoch ≤ getCurrentEpoch s then
            if queue.any (fun c => c.sourceIndex.toNat == i) then
              actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
            else 0
          else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i).getD 0 := by
  apply (funding_supported_balance_change queue registry slot).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    by_cases withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s
    · have member := Array.mem_of_getElem? found
      obtain ⟨inactive, exited⟩ := funding_withdrawn_support v _ (ordered v member) withdrawn
      simp [withdrawn, inactive, exited]
    · simp only [withdrawn, ↓reduceIte]
      split <;> omega

private theorem funding_pending_deposit {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (matched : BalancesMatch s) {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    fundingPotential t queue ≤ fundingPotential s queue + deposit.amount.toNat := by
  have credit := (deposit_credit_bound s t matched deposit ok).2
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · omega
  · have bound := funding_balance_change queue (increaseBalance_validators ok)
      (frame_increaseBalance ok).slot
    have selected := funding_selected_credit s t (Finset.range s.validators.data.size)
    omega
  · exact funding_registration queue matched ok

private theorem funding_deposit_monotone {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch s) {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) (i : Nat) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  have zero := (deposit_credit_bound s t matched deposit ok).1
  by_cases inside : i < s.balances.data.size
  · have point := Finset.single_le_sum (f := fun j =>
      actualBalanceAt ⟨fork, s⟩ j - actualBalanceAt ⟨fork, t⟩ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inside)
    change _ ≤ balanceDebits s t at point
    omega
  · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- What the funding fold reads of one deposit that a pass applies, at the pass's next epoch.

Both applicators, before and from PQ, give these facts. -/
private structure FundingStep {fork : Fork} (nextEpoch : Epoch) (s : BeaconState preset fork)
    (deposit : PendingDeposit) (t : BeaconState preset fork) : Prop where
  slot : t.slot = s.slot
  queue : t.pendingConsolidations = s.pendingConsolidations
  matched : BalancesMatch s → BalancesMatch t
  ordered : ExitsOrdered s → ExitsOrdered t
  -- A key that is not withdrawable at the next epoch stays so.
  selection : nextEpoch.toNat = (getCurrentEpoch s).toNat + 1 → ∀ i : Nat,
    (∀ v : Validator, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) →
    ∀ v : Validator, t.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch
  monotone : BalancesMatch s → ∀ i, actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i
  credit : BalancesMatch s → balanceCredits s t ≤ deposit.amount.toNat
  potential : BalancesMatch s → ∀ queue : List PendingConsolidation,
    fundingPotential t queue ≤ fundingPotential s queue + deposit.amount.toNat
  -- A deposit to a withdrawn key credits no key that is not withdrawable.
  withdrawnBalances : ∀ {exited : Bool},
    depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true) → ∀ i : Nat,
      (∀ v : Validator, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) →
      actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i
  -- With ordered exits, it also keeps the registry.
  withdrawnRegistry : ∀ {exited : Bool},
    depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true) → ExitsOrdered s →
      t.validators = s.validators

/-- A withdrawn target of a deposit is a validator of the registry, withdrawn at the next epoch. -/
private theorem depositTargetStatus_withdrawn {fork : Fork} {s : BeaconState preset fork}
    {nextEpoch : Epoch} {pubkey : Cryptography.Bls.BLSPubkey} {exited : Bool}
    (status : depositTargetStatus s nextEpoch pubkey = .ok (exited, true)) :
    ∃ position v, s.validators.data.findIdx? (·.pubkey == pubkey) = some position ∧
      s.validators.data[position]? = some v ∧ v.withdrawableEpoch < nextEpoch := by
  unfold depositTargetStatus at status
  split at status
  · rename_i position found
    simp only [bind_ok_iff] at status
    obtain ⟨index, converted, validator, read, status⟩ := status
    have indexEq := (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    replace read := getValidator_eq_ok_iff.mp read
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at status
    exact ⟨position, validator, found, indexEq ▸ read, of_decide_eq_true status.2⟩
  · cases status

/-- A state without debits keeps every balance or raises it. -/
private theorem funding_monotone_of_debits {fork : Fork} {s t : BeaconState preset fork}
    (zero : balanceDebits s t = 0) (i : Nat) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  by_cases inside : i < s.balances.data.size
  · have point := Finset.single_le_sum (f := fun j =>
      actualBalanceAt ⟨fork, s⟩ j - actualBalanceAt ⟨fork, t⟩ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inside)
    change _ ≤ balanceDebits s t at point
    omega
  · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- Before PQ, the original applicator gives the facts of the funding fold. -/
private theorem fundingStep_applyPendingDeposit {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} (nextEpoch : Epoch)
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    FundingStep nextEpoch s deposit t where
  slot := (frame_applyPendingDeposit ok).slot
  queue := applyPendingDeposit_pendingConsolidations ok
  matched := (frame_applyPendingDeposit ok).balancesMatch
  ordered := (frame_applyPendingDeposit ok).exitsOrdered
  selection := fun _ i selected => funding_deposit_selection ok i selected
  monotone := fun matched i => funding_deposit_monotone matched ok i
  credit := fun matched => (deposit_credit_bound s t matched deposit ok).2
  potential := fun matched queue => funding_pending_deposit queue matched ok
  withdrawnBalances := fun status i selected => funding_withdrawn_deposit status ok i selected
  withdrawnRegistry := fun status _ => by
    obtain ⟨position, _, found, _⟩ := depositTargetStatus_withdrawn status
    exact (applyPendingDeposit_known found ok).2

/-- A tail of a PQ deposit does not raise the potential.

It keeps the balances and the effective balances.

A validator that it touches keeps its exit or starts to exit now. -/
private theorem PqTail.potential {fork : Fork} {u t : BeaconState preset fork}
    (tail : PqTail (config := config) u t) (queue : List PendingConsolidation) :
    fundingPotential t queue ≤ fundingPotential u queue := by
  have epoch : getCurrentEpoch t = getCurrentEpoch u := by simp [getCurrentEpoch, tail.slot]
  have bound := fundingPotential_change_of_support queue queue (fun _ => 0) tail.size ?_
    (fun _ h => Or.inl h) ?_
  · simpa using bound
  · intro i v w found read recent
    obtain ⟨z, read', _, fields⟩ := tail.fields i v found
    obtain rfl : w = z := (Option.some.inj (read'.symm.trans read)).symm
    have exits : getCurrentEpoch t < w.exitEpoch := by
      rcases recent with active | future
      · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
        exact active.2
      · exact future.2
    rcases fields with ⟨same, -⟩ | ⟨now, -⟩
    · exact funding_support_of_exit (le_of_eq (congrArg UInt64.toNat epoch.symm))
        (fun _ => same) recent
    · rw [now, ← epoch] at exits
      exact absurd exits (UInt64.lt_irrefl _)
  · intro i
    have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, u⟩ i := by
      cases found : u.validators.data[i]? with
      | none =>
        have beyond : t.validators.data.size ≤ i := by
          rw [tail.size]; exact (Array.getElem?_eq_none_iff.mp found)
        simp [effectiveAt, found, Array.getElem?_eq_none beyond]
      | some v =>
        obtain ⟨w, read, same, -⟩ := tail.fields i v found
        simp [effectiveAt, found, read, same]
    have actual : actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, u⟩ i := by
      simp [actualBalanceAt, tail.balances]
    rw [effective, actual]
    omega

/-- A tail of a PQ deposit keeps exits before withdrawals. -/
private theorem PqTail.ordered {fork : Fork} {u t : BeaconState preset fork}
    (tail : PqTail (config := config) u t) (ordered : ExitsOrdered u) : ExitsOrdered t := by
  intro w member
  obtain ⟨j, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have insideU : j < u.validators.data.size := by rw [← tail.size]; exact inside
  obtain ⟨z, read, _, fields⟩ := tail.fields j u.validators.data[j] (by simp [insideU])
  obtain rfl : z = t.validators.data[j] := Option.some.inj (read.symm.trans (by simp [inside]))
  rcases fields with ⟨exit, withdrawable⟩ | ⟨exit, withdrawable⟩
  · rw [exit, withdrawable]
    exact ordered _ (Array.getElem_mem insideU)
  · rw [exit, UInt64.le_iff_toNat_le, withdrawable]
    omega

/-- A tail of a PQ deposit keeps a key that is not withdrawable, given a positive delay. -/
private theorem PqTail.selection {fork : Fork} {u t : BeaconState preset fork}
    (tail : PqTail (config := config) u t) {nextEpoch : Epoch}
    (nextEq : nextEpoch.toNat = (getCurrentEpoch u).toNat + 1)
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (i : Nat)
    (selected : ∀ v, u.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) :
    ∀ w, t.validators.data[i]? = some w → ¬ w.withdrawableEpoch < nextEpoch := by
  intro w read
  have inside : i < u.validators.data.size := by
    rw [← tail.size]; exact (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨z, read', _, fields⟩ := tail.fields i u.validators.data[i] (by simp [inside])
  obtain rfl : w = z := (Option.some.inj (read'.symm.trans read)).symm
  rcases fields with ⟨-, withdrawable⟩ | ⟨-, withdrawable⟩
  · rw [withdrawable]
    exact selected _ (by simp [inside])
  · rw [UInt64.lt_iff_toNat_lt, withdrawable]
    omega

/-- A validator that a deposit creates is not withdrawable. -/
private theorem funding_fresh_not_withdrawn (v : Validator)
    (same : v.withdrawableEpoch = FAR_FUTURE_EPOCH) (nextEpoch : Epoch) :
    ¬ v.withdrawableEpoch < nextEpoch := by
  rw [same, UInt64.lt_iff_toNat_lt]
  have := nextEpoch.toNat_lt
  change ¬ (2 ^ 64 - 1 < nextEpoch.toNat)
  omega

/-- From PQ, with a positive withdrawal delay, a pending deposit gives the facts of the fold.

The balance cases come from `applyPendingDepositPq_cases_balances`. -/
private theorem fundingStep_applyPendingDepositPq {fork : Fork} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {deposit : PendingDeposit} (nextEpoch : Epoch)
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : applyPendingDepositPq config checks s pq deposit = .ok t) :
    FundingStep nextEpoch s deposit t := by
  have steps := applyPendingDepositPq_steps ok
  -- The balances: no debit, and a credit of at most the amount.
  have bounds (matched : BalancesMatch s) :
      BalancesMatch t ∧ balanceDebits s t = 0 ∧ balanceCredits s t ≤ deposit.amount.toNat := by
    rcases applyPendingDepositPq_cases_balances ok with frame | ⟨index, u, raised, frame⟩ |
      ⟨u, added, frame⟩
    · refine ⟨?_, by simp [balanceDebits, actualBalanceAt, frame.1],
        by simp [balanceCredits, actualBalanceAt, frame.1]⟩
      unfold BalancesMatch at matched ⊢
      rw [frame.1, frame.2]; exact matched
    · have increase := credits_increase raised
      have sizes := sameSizes_increaseBalance raised
      refine ⟨?_, ?_, ?_⟩
      · unfold BalancesMatch at matched ⊢
        rw [frame.1, frame.2, sizes.1, sizes.2]; exact matched
      · simpa [balanceDebits, actualBalanceAt, frame.1] using increase.2
      · simpa [balanceCredits, actualBalanceAt, frame.1] using increase.1.le
    · have pushed := addValidatorToRegistry_push added matched
      have old (j : Nat) (hj : j < s.balances.data.size) :
          actualBalanceAt ⟨fork, u⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
        simp [actualBalanceAt, pushed.2, Array.getElem?_push, hj, Nat.ne_of_lt hj]
      have readT (j : Nat) : actualBalanceAt ⟨fork, t⟩ j = actualBalanceAt ⟨fork, u⟩ j := by
        simp [actualBalanceAt, frame.1]
      refine ⟨?_, ?_, ?_⟩
      · unfold BalancesMatch at matched ⊢
        rw [frame.1, frame.2, pushed.1, pushed.2, Array.size_push, Array.size_push, matched]
      · apply Finset.sum_eq_zero
        intro j hj
        simp [readT, old j (Finset.mem_range.mp hj)]
      · unfold balanceCredits
        have size : t.balances.data.size = s.balances.data.size + 1 := by
          rw [frame.1]; simp [pushed.2]
        rw [size, Finset.sum_range_succ]
        have zero : (∑ j ∈ Finset.range s.balances.data.size,
            (actualBalanceAt ⟨fork, t⟩ j - actualBalanceAt ⟨fork, s⟩ j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp [readT, old j (Finset.mem_range.mp hj)]
        rw [zero, readT]
        simp [actualBalanceAt, pushed.2]
  -- The first validator with the key of a withdrawn target is credited, and only it.
  have withdrawnCase {exited : Bool}
      (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true)) :
      ∃ (index : ValidatorIndex) (u : BeaconState preset fork),
        increaseBalance s index deposit.amount = .ok u ∧ PqKeep u t ∧
        (∃ v, s.validators.data[index.toNat]? = some v ∧ v.withdrawableEpoch < nextEpoch) ∧
        (ExitsOrdered s → t = u) := by
    obtain ⟨position, v, found, read, withdrawn⟩ := depositTargetStatus_withdrawn status
    rcases steps with ⟨none, -⟩ | ⟨position', index, u, found', indexEq, raised, kept, exited'⟩ |
      ⟨u, none, -⟩
    · rw [found] at none; cases none
    · rw [found] at found'
      obtain rfl := Option.some.inj found'
      refine ⟨index, u, raised, kept, ⟨v, by rw [indexEq]; exact read, withdrawn⟩,
        fun ordered => exited' fun w same => ?_⟩
      · rw [read] at same
        cases same
        intro far
        have bound := ordered v (Array.mem_of_getElem? read)
        rw [far, UInt64.le_iff_toNat_le] at bound
        have := nextEpoch.toNat_lt
        change 2 ^ 64 - 1 ≤ v.withdrawableEpoch.toNat at bound
        have small := UInt64.lt_iff_toNat_lt.mp withdrawn
        omega
    · rw [found] at none; cases none
  -- Up to the tail, the deposit keeps the state, credits a key, or adds a validator.
  have headFacts : ∃ u, PqTail (config := config) u t ∧ u.slot = s.slot ∧
      u.pendingConsolidations = s.pendingConsolidations ∧
      (ExitsOrdered s → ExitsOrdered u) ∧
      (∀ i : Nat, (∀ v : Validator, s.validators.data[i]? = some v →
          ¬ v.withdrawableEpoch < nextEpoch) →
        ∀ v : Validator, u.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) ∧
      (BalancesMatch s → ∀ queue : List PendingConsolidation,
        fundingPotential u queue ≤ fundingPotential s queue + deposit.amount.toNat) := by
    rcases steps with ⟨-, kept⟩ | ⟨_, index, u, -, -, raised, kept, -⟩ | ⟨u, -, added, tail⟩
    · exact ⟨s, kept.tail, rfl, rfl, id, fun _ selected => selected,
        fun _ _ => Nat.le_add_right _ _⟩
    · have registry := increaseBalance_validators raised
      refine ⟨u, kept.tail, (frame_increaseBalance raised).slot, ?_, ?_, ?_, ?_⟩
      · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised; rfl
      · intro ordered; simpa only [ExitsOrdered, registry] using ordered
      · intro i selected v found
        rw [registry] at found
        exact selected v found
      · intro matched queue
        have bound := funding_balance_change queue registry (frame_increaseBalance raised).slot
        have selected := funding_selected_credit s u (Finset.range s.validators.data.size)
        have credit := (credits_increase raised).1
        omega
    · refine ⟨u, tail, addValidatorToRegistry_slot added,
        addValidatorToRegistry_pendingConsolidations added, ?_, ?_, ?_⟩
      · intro ordered w member
        obtain ⟨j, inside, rfl⟩ := Array.mem_iff_getElem.mp member
        rcases addValidatorToRegistry_validator added (i := j)
            (validator := u.validators.data[j]) (by simp [inside]) with old | fresh
        · exact ordered _ (Array.mem_of_getElem? old)
        · rw [fresh]; exact UInt64.le_refl _
      · intro i selected v found
        rcases addValidatorToRegistry_validator added found with old | rfl
        · exact selected v old
        · exact funding_fresh_not_withdrawn _ rfl nextEpoch
      · intro matched queue
        exact funding_registration queue matched added
  obtain ⟨u, tail, slotU, queueU, orderedU, selectionU, potentialU⟩ := headFacts
  have epochU : getCurrentEpoch u = getCurrentEpoch s := by simp [getCurrentEpoch, slotU]
  exact {
    slot := tail.slot.trans slotU
    queue := tail.queue.trans queueU
    matched := fun matched => (bounds matched).1
    ordered := fun ordered => tail.ordered (orderedU ordered)
    selection := fun nextEq i selected =>
      tail.selection (by rw [epochU]; exact nextEq) positive i (selectionU i selected)
    monotone := fun matched i => funding_monotone_of_debits (bounds matched).2.1 i
    credit := fun matched => (bounds matched).2.2
    potential := fun matched queue => (tail.potential queue).trans (potentialU matched queue)
    withdrawnBalances := fun status i selected => by
      obtain ⟨index, w, raised, kept, ⟨v, found, withdrawn⟩, -⟩ := withdrawnCase status
      have apart : index.toNat ≠ i := by
        rintro rfl
        exact selected v found withdrawn
      have point := actualBalanceAt_increaseBalance raised i
      simp only [apart, ↓reduceIte, Nat.add_zero] at point
      rw [← point]
      simp [actualBalanceAt, kept.balances]
    withdrawnRegistry := fun status ordered => by
      obtain ⟨index, w, raised, -, -, same⟩ := withdrawnCase status
      rw [same ordered]
      exact increaseBalance_validators raised }

private theorem funding_withdrawn_change {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) {deposit : PendingDeposit} {nextEpoch : Epoch}
    {exited : Bool}
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    (nextEq : nextEpoch.toNat = (getCurrentEpoch s).toNat + 1)
    (ordered : ExitsOrdered s) (one : FundingStep nextEpoch s deposit t) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ Finset.range s.validators.data.size,
        (s.validators.data[i]?.map fun v =>
          if v.withdrawableEpoch ≤ getCurrentEpoch s ∧
              queue.any (fun c => c.sourceIndex.toNat == i) = true then
            actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
          else 0).getD 0 := by
  apply (funding_balance_selection queue (one.withdrawnRegistry status ordered) one.slot
    ordered).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  cases read : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    by_cases withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s
    · simp [withdrawn]
    · have unchanged := one.withdrawnBalances status i (by
        intro w same
        have equal := Option.some.inj (read.symm.trans same)
        subst w
        rw [UInt64.lt_iff_toNat_lt]
        have after := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp withdrawn)
        omega)
      simp [withdrawn, unchanged]

private theorem funding_withdrawn_selected {fork : Fork} {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (indices : Finset Nat)
    {deposit : PendingDeposit} {nextEpoch : Epoch} {exited : Bool}
    (status : depositTargetStatus s nextEpoch deposit.pubkey = .ok (exited, true))
    (nextEq : nextEpoch.toNat = (getCurrentEpoch s).toNat + 1)
    (ordered : ExitsOrdered s)
    (selected : ∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
      ∀ v, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch)
    (one : FundingStep nextEpoch s deposit t) :
    fundingPotential t queue ≤ fundingPotential s queue +
      ∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  apply (funding_withdrawn_change queue status nextEq ordered one).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ Finset.range s.validators.data.size,
        if i ∈ indices then actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
        else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases inside : i ∈ indices
      · simp only [inside, ↓reduceIte]
        cases read : s.validators.data[i]? with
        | none => simp
        | some v => simp only [Option.map_some, Option.getD_some]; split <;> omega
      simp only [inside, ↓reduceIte]
      cases read : s.validators.data[i]? with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.getD_some]
        split
        · rename_i supported
          have notWithdrawn := selected i inside supported.2 v read
          have withdrawn := UInt64.le_iff_toNat_le.mp supported.1
          rw [UInt64.lt_iff_toNat_lt] at notWithdrawn
          omega
        · omega
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.mp hi).2) (by intros; omega)

/-- A relation that each applied deposit keeps holds across a pass. -/
private theorem funding_pass_rel {fork : Fork} {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ a d b, applyOne a d = .ok b → R a b) :
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits applyOne = .ok pass → R s pass.1.state
  | [], s, _, _, _, _, ok => by cases ok; exact refl s
  | deposit :: rest, s, processed, count, postponed, pass, ok => by
    unfold passPendingDeposits at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; exact refl s
    split at ok
    · cases ok
    split at ok
    · split at ok
      · cases ok
      rename_i t credited
      split at ok
      · cases ok
      rename_i result passed
      cases ok
      exact trans (step _ _ _ credited)
        (funding_pass_rel R refl trans step (deposits := rest) passed)
    split at ok
    · split at ok
      · cases ok
      rename_i passed
      cases ok
      exact funding_pass_rel R refl trans step (deposits := rest) passed
    split at ok
    · cases ok
    split at ok
    · cases ok; exact refl s
    split at ok
    · cases ok
    rename_i t credited
    split at ok
    · cases ok
    rename_i result passed
    cases ok
    exact trans (step _ _ _ credited)
      (funding_pass_rel R refl trans step (deposits := rest) passed)

private theorem funding_pass_monotone {fork : Fork} {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei} {deposits : List PendingDeposit}
    {s : BeaconState preset fork} {processed : Gwei} {count : Nat}
    {postponed : Array PendingDeposit} {pass} {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : passPendingDeposits config checks stop nextEpoch available s processed count
      postponed deposits applyOne = .ok pass) (matched : BalancesMatch s) :
    ∀ i, actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, pass.1.state⟩ i :=
  (funding_pass_rel (fun a b => BalancesMatch a → BalancesMatch b ∧
      ∀ i, actualBalanceAt ⟨fork, a⟩ i ≤ actualBalanceAt ⟨fork, b⟩ i)
    (fun _ kept => ⟨kept, fun _ => le_rfl⟩)
    (fun one two kept => ⟨(two (one kept).1).1,
      fun i => ((one kept).2 i).trans ((two (one kept).1).2 i)⟩)
    (fun a d b computed kept => ⟨(step nextEpoch a d b computed).matched kept,
      (step nextEpoch a d b computed).monotone kept⟩) ok matched).2

/-- A pass keeps the slot and the queue of consolidations. -/
private theorem funding_process_frame {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    t.slot = s.slot ∧ t.pendingConsolidations = s.pendingConsolidations := by
  obtain ⟨_, _, _, _, pass, _, _, _, _, _, _, passed, rfl, _⟩ := funding_process_writes ok
  exact funding_pass_rel (fun a b => b.slot = a.slot ∧
      b.pendingConsolidations = a.pendingConsolidations)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    (fun a d b computed => ⟨(step 0 a d b computed).slot, (step 0 a d b computed).queue⟩)
    passed

private theorem funding_pass_potential {fork : Fork} {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei} {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (queue : List PendingConsolidation) (indices : Finset Nat) :
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits applyOne = .ok pass → BalancesMatch s → ExitsOrdered s →
      nextEpoch.toNat = (getCurrentEpoch s).toNat + 1 →
      (∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
        ∀ v, s.validators.data[i]? = some v → ¬ v.withdrawableEpoch < nextEpoch) →
      fundingPotential pass.1.state queue + processed.toNat ≤
        fundingPotential s queue + pass.1.processed.toNat +
          ∑ i ∈ indices,
            (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)
  | [], _, _, _, _, _, ok, _, _, _, _ => by cases ok; simp
  | deposit :: rest, s, processed, count, postponed, pass, ok, matched, ordered,
      nextEq, selected => by
    unfold passPendingDeposits at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i status statusOk
    split at ok
    · rename_i withdrawn
      split at ok
      · cases ok
      rename_i t credited
      split at ok
      · cases ok
      rename_i result passed
      cases ok
      have frame := step nextEpoch _ _ _ credited
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
      have ih := funding_pass_potential step queue indices (deposits := rest) passed
        (frame.matched matched) (frame.ordered ordered) (epoch ▸ nextEq)
        (fun i outside pending => frame.selection nextEq i (selected i outside pending))
      have one := funding_withdrawn_selected queue indices (exited := status.1)
        (by
          have equal : status = (status.1, true) := by cases status; simp_all
          exact equal ▸ (liftAccessor_ok.mp statusOk)) nextEq ordered selected frame
      have sums : (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
          (∑ i ∈ indices,
            (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i)) =
          ∑ i ∈ indices,
            (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have := frame.monotone matched i
        have := funding_pass_monotone step passed (frame.matched matched) i
        omega
      dsimp only at ⊢
      omega
    split at ok
    · split at ok
      · cases ok
      rename_i passed
      cases ok
      exact funding_pass_potential step queue indices (deposits := rest) passed
        matched ordered nextEq selected
    split at ok
    · cases ok
    rename_i total totalOk
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i t credited
    split at ok
    · cases ok
    rename_i result passed
    cases ok
    have frame := step nextEpoch _ _ _ credited
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
    have ih := funding_pass_potential step queue indices (deposits := rest) passed
      (frame.matched matched) (frame.ordered ordered) (epoch ▸ nextEq)
      (fun i outside pending => frame.selection nextEq i (selected i outside pending))
    have one := frame.potential matched queue
    have spent := (Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp totalOk))).2
    have sums : (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤
        ∑ i ∈ indices,
          (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
      apply Finset.sum_le_sum
      intro i _
      have := frame.monotone matched i
      omega
    dsimp only at ⊢
    omega

private theorem funding_pending_potential {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (queue : List PendingConsolidation) (indices : Finset Nat)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (selected : ∀ i, i ∉ indices → queue.any (fun c => c.sourceIndex.toNat == i) = true →
      ∀ v, s.validators.data[i]? = some v →
        (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    fundingPotential t queue + (t.depositBalanceToConsume electra).toNat ≤
      fundingPotential s queue + (s.depositBalanceToConsume electra).toNat +
        Apriori.depositCapFor config gloas +
        ∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  obtain ⟨next, churn, available, finalized, pass, nextOk, _, passed, registry, balances,
    finalSlot, spent⟩ := funding_deposit_spending electra gloas flag ok
  have nextEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  have bound := funding_pass_potential step queue indices passed matched ordered
    nextEq (by
      intro i outside pending v read
      have later := selected i outside pending v read
      rw [UInt64.lt_iff_toNat_lt]
      omega)
  have potential : fundingPotential t queue = fundingPotential pass.1.state queue := by
    simp only [fundingPotential, registry, balances, effectiveAt, actualBalanceAt,
      getCurrentEpoch, finalSlot]
    congr 3
  have credits : (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      ∑ i ∈ indices,
        (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
    simp only [actualBalanceAt, balances]
  simp only [UInt64.toNat_zero, Nat.add_zero] at bound
  rw [potential, credits]
  omega

private theorem funding_pending_funded_with {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (extra : List PendingConsolidation)
    (later : ∀ d ∈ extra, ∀ v, s.validators.data[d.sourceIndex.toNat]? = some v →
      (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t) :
    fundingPotential t (fundingSources t ++ extra) + (t.depositBalanceToConsume electra).toNat ≤
      fundingPotential s (fundingSources s ++ extra) + (s.depositBalanceToConsume electra).toNat +
        Apriori.depositCapFor config gloas +
        withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ := by
  let indices := (Finset.range s.validators.data.size).filter fun i =>
    (s.validators.data[i]?.map fun v =>
      v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat ∧
        (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)).getD false
  have bound := funding_pending_potential electra gloas flag
    ((s.pendingConsolidations electra).data.toList ++ extra) indices matched ordered
    (by
      intro i outside pending v read
      rw [List.any_append, Bool.or_eq_true] at pending
      rcases pending with pending | added
      · have inside := (Array.getElem?_eq_some_iff.mp read).1
        have notWithdrawn : ¬ v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat := by
          intro withdrawn
          apply outside
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr inside, ?_⟩
          simpa only [read, Option.map_some, Option.getD_some, ← Array.any_toList] using
            And.intro withdrawn pending
        omega
      · obtain ⟨d, member, same⟩ := List.any_eq_true.mp added
        have index : d.sourceIndex.toNat = i := by simpa using same
        exact later d member v (index ▸ read))
    step ok
  have credit : (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) =
      withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ := by
    unfold withdrawnConsolidationCredit
    simp only [electra, ↓reduceDIte]
    rw [funding_sum_zipIdx s.validators.data.toList (fun v i =>
      if decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat) &&
          (s.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i) then
        actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i else 0)]
    simp only [indices, Finset.sum_filter, Array.length_toList, Array.getElem?_toList]
    apply Finset.sum_congr rfl
    intro i _
    cases read : s.validators.data[i]? with
    | none => simp
    | some v => simp [Bool.and_eq_true]
  have queue := (funding_process_frame step ok).2
  rw [credit] at bound
  simpa only [fundingSources, electra, ↓reduceDIte, queue] using bound

/-- The pending deposits raise the potential by at most one epoch of churn and the withdrawn credit.

The potential may also count `extra` supports, each of a key that cannot withdraw yet.

Deposits to such a key are applied, not postponed, and stay within the churn.

The withdrawn credit is still that of the sources of the state's own queue.

The churn is at most the deposit cap, whose flag must be set from Gloas on. -/
theorem funding_pending_funded_extra {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (extra : List PendingConsolidation)
    (later : ∀ d ∈ extra, ∀ v, s.validators.data[d.sourceIndex.toNat]? = some v →
      (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    (ok : processPendingDeposits config checks s electra = .ok t) :
    fundingPotential t (fundingSources t ++ extra) + (t.depositBalanceToConsume electra).toNat ≤
      fundingPotential s (fundingSources s ++ extra) + (s.depositBalanceToConsume electra).toNat +
        Apriori.depositCapFor config gloas +
        withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ :=
  funding_pending_funded_with electra gloas flag matched ordered extra later
    (fun e _ _ _ computed => fundingStep_applyPendingDeposit e computed) ok

private theorem funding_pending_funded {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (positive : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    fundedStake ⟨fork, t⟩ + (t.depositBalanceToConsume electra).toNat ≤
      fundedStake ⟨fork, s⟩ + (s.depositBalanceToConsume electra).toNat +
        Apriori.depositCapFor config gloas +
        withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ := by
  rw [← fundingPotential_eq s, ← fundingPotential_eq t]
  unfold processPendingDepositsAtFork at ok
  split at ok
  · rename_i pq
    simpa only [List.append_nil] using funding_pending_funded_with electra gloas flag matched
      ordered [] (by simp)
      (fun e _ _ _ computed => fundingStep_applyPendingDepositPq e (positive pq) computed) ok
  · simpa only [List.append_nil] using funding_pending_funded_with electra gloas flag matched
      ordered [] (by simp) (fun e _ _ _ computed => fundingStep_applyPendingDeposit e computed) ok

/-- The pending deposits and consolidations raise the funding by at most one epoch of churn.

The deposit credit of withdrawn validators is the only other credit.

The churn is at most the deposit cap, whose flag must be set from Gloas on. -/
theorem funding_pending_balances {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (pending : PendingConsolidationInvariant config s)
    (ok : processPendingBalances config checks s = .ok t) :
    ∃ deposited, processPendingDepositsAtFork config checks s electra = .ok deposited ∧
      processPendingConsolidations deposited electra = .ok t ∧
      fundedStake ⟨fork, t⟩ + (t.depositBalanceToConsume electra).toNat ≤
        fundedStake ⟨fork, s⟩ + (s.depositBalanceToConsume electra).toNat +
          Apriori.depositCapFor config gloas +
          withdrawnConsolidationCredit ⟨.deposits, ⟨fork, s⟩, ⟨fork, deposited⟩, 0, 0⟩ := by
  simp only [processPendingBalances, electra, ↓reduceDIte, bind_ok_iff] at ok
  obtain ⟨deposited, depositedOk, consolidatedOk⟩ := ok
  have deposit := funding_pending_funded electra gloas flag (fun _ => by omega) matched ordered
    depositedOk
  have consolidate := funding_consolidations_invariant electra delay
    (EpochStage.Edge.pendingConsolidationInvariant (stage := .pendingDeposits)
      (by simpa only [EpochStage.Edge, electra, ↓reduceDIte] using depositedOk) pending)
    consolidatedOk
  have carry := depositCarryLaws.processPendingConsolidations consolidatedOk
  refine ⟨deposited, depositedOk, consolidatedOk, ?_⟩
  rw [carry]
  omega

private theorem funding_pass_selected {fork : Fork} {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei} {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b) (indices : Finset Nat) :
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits applyOne = .ok pass → BalancesMatch s →
      nextEpoch.toNat = (getCurrentEpoch s).toNat + 1 →
      (∀ i ∈ indices, ∀ v, s.validators.data[i]? = some v →
        ¬ v.withdrawableEpoch < nextEpoch) →
      (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, pass.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
          processed.toNat ≤ pass.1.processed.toNat
  | [], _, _, _, _, _, ok, _, _, _ => by cases ok; simp
  | deposit :: rest, s, processed, count, postponed, pass, ok, matched, nextEq, selected => by
    unfold passPendingDeposits at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i status statusOk
    split at ok
    · rename_i withdrawn
      split at ok
      · cases ok
      rename_i t credited
      split at ok
      · cases ok
      rename_i result passed
      cases ok
      have frame := step nextEpoch _ _ _ credited
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
      have chosen := fun i hi => frame.selection nextEq i (selected i hi)
      have ih := funding_pass_selected step indices (deposits := rest) passed
        (frame.matched matched) (epoch ▸ nextEq) chosen
      have unchanged : ∀ i ∈ indices,
          actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
        intro i hi
        apply frame.withdrawnBalances (exited := status.1) _ i (selected i hi)
        have eq : status = (status.1, true) := by cases status; simp_all
        exact eq ▸ (liftAccessor_ok.mp statusOk)
      simpa only [Finset.sum_congr rfl (fun i hi => congrArg
        (fun n => actualBalanceAt ⟨fork, result.1.state⟩ i - n) (unchanged i hi))] using ih
    split at ok
    · split at ok
      · cases ok
      rename_i passed
      cases ok
      exact funding_pass_selected step indices (deposits := rest) passed matched nextEq selected
    split at ok
    · cases ok
    rename_i total totalOk
    split at ok
    · cases ok; simp
    split at ok
    · cases ok
    rename_i t credited
    split at ok
    · cases ok
    rename_i result passed
    cases ok
    have frame := step nextEpoch _ _ _ credited
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, frame.slot]
    have ih := funding_pass_selected step indices (deposits := rest) passed
      (frame.matched matched) (epoch ▸ nextEq)
      (fun i hi => frame.selection nextEq i (selected i hi))
    have spent := (Uint64.addChecked_ok_iff.mp
      (mapError_ok_iff.mp (liftAccessor_ok.mp totalOk))).2
    have credit := (funding_selected_credit s t indices).trans (frame.credit matched)
    have triangle : (∑ i ∈ indices,
        (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
        (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
        ∑ i ∈ indices,
          (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, t⟩ i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      omega
    change (∑ i ∈ indices,
      (actualBalanceAt ⟨fork, result.1.state⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
        processed.toNat ≤ result.1.processed.toNat
    omega

/-- The pending deposits credit the selected keys, which are not yet withdrawable.

They also keep a carry.

The credits and the carry together are at most the starting carry plus `cap`.

`cap` is any bound on the churn that the deposits read. -/
private theorem funding_pending_selected_le {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t)
    (matched : BalancesMatch s) (indices : Finset Nat)
    (selected : ∀ i ∈ indices, ∀ v, s.validators.data[i]? = some v →
      (getCurrentEpoch s).toNat < v.withdrawableEpoch.toNat)
    (cap : Nat) (capOk : ∀ churn, depositChurnLimit config s = .ok churn → churn.toNat ≤ cap) :
    (∑ i ∈ indices, (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) +
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + cap := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, passed,
    _, balances, _, budget⟩ := funding_deposit_spending_churn electra ok
  have churnCap := capOk churn churnOk
  have nextEq := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  have used := funding_pass_selected step indices passed matched nextEq (by
    intro i member v found
    have bound := selected i member v found
    rw [UInt64.lt_iff_toNat_lt]
    omega)
  have same : ∀ i, actualBalanceAt ⟨fork, t⟩ i =
      actualBalanceAt ⟨fork, pass.1.state⟩ i := by
    intro i
    simp only [actualBalanceAt, balances]
  simp only [same, UInt64.toNat_zero, Nat.add_zero] at *
  omega

/-- `funding_pending_capacity`, with any bound `cap` on the churn that the deposits read. -/
private theorem funding_pending_capacity_le {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {applyOne}
    (step : ∀ (e : Epoch) (a : BeaconState preset fork) (d : PendingDeposit) b,
      applyOne a d = .ok b → FundingStep e a d b)
    (ok : processPendingDeposits config checks s electra applyOne = .ok t)
    (matched : BalancesMatch s)
    (cap : Nat) (capOk : ∀ churn, depositChurnLimit config s = .ok churn → churn.toNat ≤ cap) :
    (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + cap := by
  let selected := (Finset.range t.validators.data.size).filter fun i =>
    ¬ (s.validators.data[i]?.map (fun v =>
      decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false
  have bound := funding_pending_selected_le electra step ok matched selected (by
    intro i member v found
    have chosen := (Finset.mem_filter.mp member).2
    simp only [found, Option.map_some, Option.getD_some, Bool.not_eq_true,
      decide_eq_false_iff_not, not_le] at chosen
    exact chosen) cap capOk
  simpa only [selected, Finset.sum_filter, ite_not] using bound

private theorem funding_pending_capacity {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (early : fork < .glamsterdam)
    (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat +
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat :=
  funding_pending_capacity_le electra
    (fun e _ _ _ computed => fundingStep_applyPendingDeposit e computed) ok matched _
    (fun _ churnOk => depositChurnLimit_le_max early churnOk)

/-- `funding_pending_capacity_le` for the applicator of the state's fork.

From PQ it needs a positive withdrawal delay.

With none, a rejected entrant becomes withdrawable in the same pass.

A later deposit to it is then credited outside the churn. -/
private theorem funding_pending_capacity_atFork {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (withdrawal : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processPendingDepositsAtFork config checks s electra = .ok t)
    (matched : BalancesMatch s)
    (cap : Nat) (capOk : ∀ churn, depositChurnLimit config s = .ok churn → churn.toNat ≤ cap) :
    (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + cap := by
  unfold processPendingDepositsAtFork at ok
  split at ok
  · rename_i pq
    exact funding_pending_capacity_le electra
      (fun e _ _ _ computed => fundingStep_applyPendingDepositPq e (withdrawal pq) computed)
      ok matched cap capOk
  · exact funding_pending_capacity_le electra
      (fun e _ _ _ computed => fundingStep_applyPendingDeposit e computed) ok matched cap capOk

/-- Assignment charges and remaining resources consume one initial pot and deposit allowance. -/
theorem _root_.EthLib.Consensus.Run.unassigned_assignment_resources
    {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (head : Run config checks x u)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (early : u.fork < .glamsterdam) :
    let candidate := fun i : Nat =>
      (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
        FAR_FUTURE_EPOCH
    let assigned := fun i : Nat =>
      (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
        FAR_FUTURE_EPOCH
    let value := fun (s : ForkedBeaconState preset) (i : Nat) =>
      ((s.state.validators.data[i]?).map fun v =>
        max v.effectiveBalance.toNat
          (min ((s.state.balances.data[i]?.map UInt64.toNat).getD 0)
            (withdrawalMaxEffectiveBalance preset s.fork v).toNat)).getD 0
    preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((Finset.range u.state.validators.data.size).filter fun i =>
          candidate i ∧ assigned i).card +
      (∑ i ∈ Finset.range u.state.validators.data.size,
        if candidate i ∧ ¬ assigned i then value u i else 0) +
      ((if h : .pectra ≤ u.fork then
        (u.state.depositBalanceToConsume h).toNat else 0) : Nat) ≤
      (∑ i ∈ Finset.range x.state.validators.data.size,
        if candidate i then value x i else 0) +
      (x.state.depositBalanceToConsume electra).toNat +
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat *
        ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1) := by
  apply shared.unassigned_assignment_resources_of_pending_law genesis head caps aligned electra
    early
  · intro f a b e before ok matched
    simpa only [actualBalanceAt] using funding_pending_capacity e before ok matched
  · intro f a b engine block before ok
    exact depositCarry_processBlock ok

/-- Unspent deposit capacity retained across post-Electra operations. -/
def fundingCarry (x : ForkedBeaconState preset) : Nat :=
  if h : .pectra ≤ x.fork then (x.state.depositBalanceToConsume h).toNat else 0

/-- Post-Electra deposit balance gains, excluding validators already withdrawable. -/
def funding_deposit_credit (e : BalanceEvent preset) : Nat :=
  if e.source = .deposits ∧ .pectra ≤ e.before.fork then
    ∑ i ∈ Finset.range e.after.state.validators.data.size,
      if (e.before.state.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
          false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
  else 0

private theorem funding_upgrade_credit {s : ForkedBeaconState preset}
    {events : List (BalanceEvent preset)}
    (ok : upgradeBalanceReplay (config := config) (checks := checks) s = .ok events) :
    (events.map funding_deposit_credit).sum = 0 := by
  apply List.sum_eq_zero
  intro n member
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
  simp [funding_deposit_credit, upgradeBalanceReplay_crossing ok e mem]

def funding_no_deposits (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source = .deposits → .pectra ≤ e.before.fork → e.creditLimit = 0

private theorem funding_carry_events {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : funding_no_deposits pre.2)
    (ok : carryBalance action pre = .ok post) : funding_no_deposits post.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact initial

private theorem funding_record_events {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : funding_no_deposits pre.2)
    (zero : ∀ credit debit, limits pre.1 = .ok (credit, debit) →
      source = .deposits → .pectra ≤ fork → credit = 0)
    (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, limitOk, _, _, rfl⟩ := ok
  intro e member sourceEq electra
  rcases List.mem_append.mp member with old | new
  · exact initial e old sourceEq electra
  · obtain rfl := List.mem_singleton.mp new
    exact zero credit debit limitOk sourceEq electra

/-- Before Gloas, the deposit events of a block from Electra carry no credit. -/
theorem funding_block_events {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : funding_no_deposits post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notDeposit : source ≠ .deposits) (initial : funding_no_deposits pre.2)
      (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 :=
    funding_record_events initial (fun _ _ _ eq _ => False.elim (notDeposit eq)) ok
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedZero := funding_carry_events (by simp [funding_no_deposits]) headedOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at rest
    obtain ⟨executed, executedOk, rest⟩ := bind_ok_iff.mp rest
    have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .deposits)
      headedZero executedOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at rest
    have executedZero := headedZero
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoZero := funding_carry_events executedZero randaoOk
    have votedZero := funding_carry_events randaoZero votedOk
    have proposedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
      votedZero proposedOk
    have attestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
      proposedZero attestedOk
    have rewardedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .deposits) h ok)
      attestedZero rewardedOk
    have depositedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
      (fun pre dep post h ok => funding_record_events h (by
        intro credit debit limitOk _ electra
        have notEarly : ¬ fork < .pectra := Nat.not_lt.mpr electra
        have eq := congrArg Prod.fst (Except.ok.inj limitOk)
        simpa only [notEarly, ↓reduceIte] using eq.symm) ok)
      rewardedZero depositOk
    have exitedZero := funding_carry_events depositedZero exitOk
    have changedZero := funding_carry_events exitedZero changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsZero := funding_carry_events changedZero depositRequestOk
      have withdrawalsZero := funding_carry_events depositsZero withdrawalOk
      have requestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
        (fun _ _ _ h ok => ordinary (by decide : BalanceSource.excess ≠ .deposits) h ok)
        withdrawalsZero consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedZero := changedZero
    all_goals
      split at rest
      · exact ordinary (by decide : BalanceSource.sync ≠ .deposits) requestedZero rest
      · cases rest; exact requestedZero

/-- From Gloas, the deposit events of a block carry no credit. -/
theorem funding_block_events_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : funding_no_deposits post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notDeposit : source ≠ .deposits) (initial : funding_no_deposits pre.2)
      (ok : recordBalance source limits action pre = .ok post) : funding_no_deposits post.2 :=
    funding_record_events initial (fun _ _ _ eq _ => False.elim (notDeposit eq)) ok
  unfold gloasBlockBalanceReplay at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted, votedOk,
    proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, ok⟩ := ok
  -- The parent records only events of the excess source.
  have paidZero : funding_no_deposits paid.2 := fun event member selected =>
    ((parentBalanceReplay_sources paidOk event member).elim (by simp) fun excess =>
      absurd (excess.symm.trans selected) (by decide))
  have headedZero := funding_carry_events paidZero headedOk
  have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .deposits)
    headedZero executedOk
  have randaoZero := funding_carry_events executedZero randaoOk
  have votedZero : funding_no_deposits voted.2 := by
    split at votedOk
    · exact funding_carry_events randaoZero votedOk
    · cases votedOk; exact randaoZero
  have proposedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
    votedZero proposedOk
  have attestedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .deposits) h ok)
    proposedZero attestedOk
  have rewardedZero := foldlM_ok_invariant (fun p => funding_no_deposits p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .deposits) h ok)
    attestedZero rewardedOk
  -- From PQ the attestations end the block.
  split at ok
  · simp only [bind_ok_iff] at ok
    obtain ⟨exited, exitOk, changed, changedOk, witnessed, witnessedOk, ok⟩ := ok
    have exitedZero := funding_carry_events rewardedZero exitOk
    have changedZero := funding_carry_events exitedZero changedOk
    have witnessedZero := funding_carry_events changedZero witnessedOk
    exact ordinary (by decide : BalanceSource.sync ≠ .deposits) witnessedZero ok
  · cases ok
    exact rewardedZero

/-- No event of a replay comes from the reserve. -/
private def NoReserveEvents (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source ≠ .reserve

private theorem noReserve_carry {fork : Fork}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (initial : NoReserveEvents pre.2)
    (ok : carryBalance action pre = .ok post) : NoReserveEvents post.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  exact initial

private theorem noReserve_record {fork : Fork} {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (notReserve : source ≠ .reserve)
    (initial : NoReserveEvents pre.2)
    (ok : recordBalance source limits action pre = .ok post) : NoReserveEvents post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact initial e old
  · obtain rfl := List.mem_singleton.mp new
    exact notReserve

/-- Before Gloas, a block records no reserve event. -/
private theorem noReserve_block_events {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : NoReserveEvents post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notReserve : source ≠ .reserve) (initial : NoReserveEvents pre.2)
      (ok : recordBalance source limits action pre = .ok post) : NoReserveEvents post.2 :=
    noReserve_record notReserve initial ok
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp ok
  have headedZero := noReserve_carry (by simp [NoReserveEvents]) headedOk
  by_cases bellatrix : .bellatrix ≤ fork
  case' pos =>
    simp only [bellatrix, ↓reduceDIte] at rest
    obtain ⟨executed, executedOk, rest⟩ := bind_ok_iff.mp rest
    have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .reserve)
      headedZero executedOk
  case' neg =>
    simp only [bellatrix, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
      Except.ok.injEq, exists_eq_left'] at rest
    have executedZero := headedZero
  all_goals
    try simp only [bind_ok_iff] at rest
    obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _,
      proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, deposited, depositOk,
      exited, exitOk, changed, changedOk, rest⟩ := rest
    have randaoZero := noReserve_carry executedZero randaoOk
    have votedZero := noReserve_carry randaoZero votedOk
    have proposedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .reserve) h ok)
      votedZero proposedOk
    have attestedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .reserve) h ok)
      proposedZero attestedOk
    have rewardedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .reserve) h ok)
      attestedZero rewardedOk
    have depositedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
      (fun _ _ _ h ok => ordinary (by decide : BalanceSource.deposits ≠ .reserve) h ok)
      rewardedZero depositOk
    have exitedZero := noReserve_carry depositedZero exitOk
    have changedZero := noReserve_carry exitedZero changedOk
    by_cases electra : .pectra ≤ fork
    case' pos =>
      simp only [electra, ↓reduceDIte, bind_ok_iff] at rest
      obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk,
        requested, consolidations, rest⟩ := rest
      have depositsZero := noReserve_carry changedZero depositRequestOk
      have withdrawalsZero := noReserve_carry depositsZero withdrawalOk
      have requestedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
        (fun _ _ _ h ok => ordinary (by decide : BalanceSource.excess ≠ .reserve) h ok)
        withdrawalsZero consolidations
    case' neg =>
      simp only [electra, ↓reduceDIte, pure, Except.pure, bind_ok_iff,
        Except.ok.injEq, exists_eq_left'] at rest
      have requestedZero := changedZero
    all_goals
      split at rest
      · exact ordinary (by decide : BalanceSource.sync ≠ .reserve) requestedZero rest
      · cases rest; exact requestedZero

/-- From Gloas, a block records no reserve event. -/
private theorem noReserve_block_events_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : NoReserveEvents post.2 := by
  have ordinary {pre post : BalanceReplay preset fork} {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (notReserve : source ≠ .reserve) (initial : NoReserveEvents pre.2)
      (ok : recordBalance source limits action pre = .ok post) : NoReserveEvents post.2 :=
    noReserve_record notReserve initial ok
  unfold gloasBlockBalanceReplay at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted, votedOk,
    proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, ok⟩ := ok
  -- The parent records only events of the excess source.
  have paidZero : NoReserveEvents paid.2 := fun event member selected =>
    ((parentBalanceReplay_sources paidOk event member).elim (by simp) fun excess =>
      absurd (excess.symm.trans selected) (by decide))
  have headedZero := noReserve_carry paidZero headedOk
  have executedZero := ordinary (by decide : BalanceSource.withdrawals ≠ .reserve)
    headedZero executedOk
  have randaoZero := noReserve_carry executedZero randaoOk
  have votedZero : NoReserveEvents voted.2 := by
    split at votedOk
    · exact noReserve_carry randaoZero votedOk
    · cases votedOk; exact randaoZero
  have proposedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .reserve) h ok)
    votedZero proposedOk
  have attestedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.slashings ≠ .reserve) h ok)
    proposedZero attestedOk
  have rewardedZero := foldlM_ok_invariant (fun p => NoReserveEvents p.2)
    (fun _ _ _ h ok => ordinary (by decide : BalanceSource.rewards ≠ .reserve) h ok)
    attestedZero rewardedOk
  -- From PQ the attestations end the block.
  split at ok
  · simp only [bind_ok_iff] at ok
    obtain ⟨exited, exitOk, changed, changedOk, witnessed, witnessedOk, ok⟩ := ok
    have exitedZero := noReserve_carry rewardedZero exitOk
    have changedZero := noReserve_carry exitedZero changedOk
    have witnessedZero := noReserve_carry changedZero witnessedOk
    exact ordinary (by decide : BalanceSource.sync ≠ .reserve) witnessedZero ok
  · cases ok
    exact rewardedZero

/-- Before PQ, the epoch replay records no reserve event. -/
private theorem noReserve_epoch {fork : Fork} {s : BeaconState preset fork}
    (before : fork < .pq) {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    NoReserveEvents post.2 := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le.mpr before
  refine (epochBalanceReplay_trace ok).transport
    (fun a b : BalanceReplay preset fork => NoReserveEvents a.2 → NoReserveEvents b.2)
    (fun _ => id) (fun one two held => two (one held)) ?_ (by simp [NoReserveEvents])
  intro k _ pre after step held
  cases k <;> simp only [epochReplayAction, notPq, ↓reduceDIte] at step
  case justification | registry => exact noReserve_carry held step
  case inactivity | eth1Reset =>
    split at step
    · exact noReserve_carry held step
    · cases step; exact held
  case rewards =>
    exact replayRewards_induction (fun pre => NoReserveEvents pre.2)
      (fun prior ok => noReserve_record (by decide) prior ok)
      (fun penalty prior ok => noReserve_record
        (by rcases penalty with rfl | rfl <;> decide) prior ok) held step
  case slashings => exact noReserve_record (by decide) held step
  case pendingDeposits | pendingConsolidations =>
    split at step
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, _, rfl⟩ := step
      intro e member
      rcases List.mem_append.mp member with old | new
      · exact held e old
      · obtain rfl := List.mem_singleton.mp new
        nofun
    · cases step; exact held
  case seats => exact noReserve_carry held step
  all_goals cases step; exact held

/-- A step that starts before PQ records no reserve event.

The reserve stage of the epoch replay runs only from PQ, and no block or upgrade records one. -/
theorem _root_.EthLib.Consensus.Step.balanceEvents_no_reserve {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (before : x.fork < .pq)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) :
    ∀ e ∈ events, e.source ≠ .reserve := by
  cases step with
  | @block fork start _ engine signed due ok =>
    simp only [Step.balanceEvents] at replayed
    split at replayed
    · obtain ⟨post, postOk, last⟩ := bind_ok_iff.mp replayed
      obtain rfl := Except.ok.inj last
      exact noReserve_block_events ‹_› engine signed.message postOk
    · obtain ⟨post, postOk, last⟩ := bind_ok_iff.mp replayed
      obtain rfl := Except.ok.inj last
      exact noReserve_block_events_gloas _ engine signed.message postOk
  | slot ok =>
    simp only [Step.balanceEvents] at replayed
    obtain ⟨cached, -, rest⟩ := bind_ok_iff.mp replayed
    obtain ⟨next, -, rest⟩ := bind_ok_iff.mp rest
    -- The epoch replay runs only at the last slot of an epoch; the crossings follow.
    have crossingsOnly {u : ForkedBeaconState preset} (crossings : List (BalanceEvent preset))
        (ok : upgradeBalanceReplay (config := config) (checks := checks) u = .ok crossings) :
        ∀ e ∈ crossings, e.source ≠ .reserve := fun e member => by
      rw [upgradeBalanceReplay_crossing ok e member]
      decide
    split at rest
    · obtain ⟨post, postOk, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨epochEvents, epochOk, rest⟩ := bind_ok_iff.mp rest
      obtain rfl := Except.ok.inj epochOk
      obtain ⟨advanced, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨crossings, crossingOk, rest⟩ := bind_ok_iff.mp rest
      obtain rfl := Except.ok.inj rest
      intro e member
      rcases List.mem_append.mp member with epoch | crossing
      · exact noReserve_epoch before postOk e epoch
      · exact crossingsOnly crossings crossingOk e crossing
    · obtain ⟨epochEvents, epochOk, rest⟩ := bind_ok_iff.mp rest
      obtain rfl := Except.ok.inj epochOk
      obtain ⟨advanced, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨crossings, crossingOk, rest⟩ := bind_ok_iff.mp rest
      obtain rfl := Except.ok.inj rest
      intro e member
      rcases List.mem_append.mp member with epoch | crossing
      · cases epoch
      · exact crossingsOnly crossings crossingOk e crossing

private theorem funding_no_deposit_credit {events : List (BalanceEvent preset)}
    (bounded : EventsBounded events) (zero : funding_no_deposits events) :
    (events.map funding_deposit_credit).sum = 0 := by
  apply List.sum_eq_zero
  intro amount member
  obtain ⟨event, inside, rfl⟩ := List.mem_map.mp member
  unfold funding_deposit_credit
  split
  · rename_i selected
    have credits := (bounded event inside).1
    rw [zero event inside selected.1 selected.2] at credits
    apply Finset.sum_eq_zero
    intro i member
    split
    · rfl
    · have point : actualBalanceAt event.after i - actualBalanceAt event.before i ≤
          event.credits := by
        by_cases within : i < event.after.state.balances.data.size
        · unfold BalanceEvent.credits
          exact Finset.single_le_sum
            (f := fun j => actualBalanceAt event.after j - actualBalanceAt event.before j)
            (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr within)
        · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt within)]
      omega
  · rfl

private theorem funding_block_credit {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : (post.2.map funding_deposit_credit).sum = 0 :=
  funding_no_deposit_credit (blockBalanceReplay_bounded early engine block matched ok)
    (funding_block_events early engine block ok)

private theorem funding_block_credit_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : (post.2.map funding_deposit_credit).sum = 0 :=
  funding_no_deposit_credit (gloasBlockBalanceReplay_bounded gloas engine block matched ok)
    (funding_block_events_gloas gloas engine block ok)

private theorem funding_rewards_events {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : funding_no_deposits pre.2)
    (ok : replayRewards (config := config) pre = .ok post) : funding_no_deposits post.2 :=
  replayRewards_induction (fun pre => funding_no_deposits pre.2)
    (fun prior ok => funding_record_events prior (fun _ _ _ eq _ => by cases eq) ok)
    (fun penalty prior ok => funding_record_events prior
      (fun _ _ _ eq _ => by rcases penalty with rfl | rfl <;> cases eq) ok) initial ok

/-- Before Electra, the epoch replay records no deposit credit.

The replay trace carries the absence of deposit events, one replay step at a time. -/
private theorem funding_epoch_early {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .pectra) {post : BalanceReplay preset fork}
    (matched : BalancesMatch s)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    (post.2.map funding_deposit_credit).sum = 0 := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le.mpr early
  have noDeposits : funding_no_deposits post.2 := by
    refine (epochBalanceReplay_trace ok).transport
      (fun a b : BalanceReplay preset fork => funding_no_deposits a.2 → funding_no_deposits b.2)
      (fun _ => id) (fun one two held => two (one held)) ?_ (by simp [funding_no_deposits])
    intro k member pre after step held
    cases k <;> simp only [epochReplayAction, notElectra, ↓reduceDIte] at step
    case justification | registry => exact funding_carry_events held step
    case inactivity | eth1Reset =>
      split at step
      · exact funding_carry_events held step
      · cases step; exact held
    case rewards => exact funding_rewards_events held step
    case slashings => exact funding_record_events held (by intro _ _ _ eq; cases eq) step
    case reserveRewards =>
      split at step
      · exact funding_record_events held (by intro _ _ _ eq; cases eq) step
      · cases step; exact held
    case pendingDeposits | pendingConsolidations => cases step; exact held
    case seats => exact funding_carry_events held step
    all_goals simp [EpochStage.prefixStages] at member
  exact funding_no_deposit_credit
    (epochBalanceReplay_bounded matched (BeaconState.RegistryWithinLimit.indexable
      (s.validators.bound (Nat.lt_trans early (by decide))))
      (fun pq => absurd (Nat.lt_of_lt_of_le early (by decide)) (Nat.not_lt_of_le pq))
      (fun pq => absurd (Nat.lt_of_lt_of_le early (by decide)) (Nat.not_lt_of_le pq)) ok)
      noDeposits

/-- The stages before the payments, and the events of their replay.

The replay records the rewards and the slashings.

From Electra it then records the pending deposits and the pending consolidations.

From PQ the seat pass follows them and records nothing.

The slashings event carries the limit the replay computes before the slashings. -/
theorem funding_epoch_site_seats {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events)) :
    ∃ (reset deposited consolidated : BeaconState preset fork)
      (epoch : ReplayedPrefix config checks s reset),
      EpochStage.Edge config checks .pendingDeposits reset deposited ∧
      EpochStage.Edge config checks .pendingConsolidations deposited consolidated ∧
      EpochStage.Edge config checks .seats consolidated t ∧
      events = epoch.reserveRecorded ++
        [⟨.slashings, ⟨fork, epoch.registered⟩, ⟨fork, epoch.slashed⟩, 0, epoch.limit⟩] ++
        if electra : .pectra ≤ fork then
          [⟨.deposits, ⟨fork, reset⟩, ⟨fork, deposited⟩,
            consumedDeposits reset deposited electra, 0⟩,
          ⟨.consolidations, ⟨fork, deposited⟩, ⟨fork, consolidated⟩,
            consumedConsolidations deposited consolidated electra,
            consumedConsolidations deposited consolidated electra⟩]
        else [] := by
  have trace :=
    EpochTrace.run_ok_iff.mp ((epochBeforePayments_eq_run config checks s).symm.trans ok)
  change EpochTrace _ ([.justification, .inactivity, .rewards, .reserveRewards, .registry,
    .slashings, .eth1Reset] ++ [.pendingDeposits, .pendingConsolidations, .seats]) s t at trace
  obtain ⟨reset, head, tail⟩ := EpochTrace.append_iff.mp trace
  obtain ⟨stages⟩ := EpochPrefix.of_trace head
  obtain ⟨epoch⟩ := stages.replayed
  cases tail; rename_i deposited depositedOk tail
  cases tail; rename_i consolidated consolidatedOk tail
  cases tail; rename_i seatedOk tail
  cases tail
  have seatedAction := seatedOk
  replace depositedOk := EpochStage.action_cases.mp depositedOk
  replace consolidatedOk := EpochStage.action_cases.mp consolidatedOk
  replace seatedOk := EpochStage.action_cases.mp seatedOk
  refine ⟨reset, deposited, consolidated, epoch, depositedOk, consolidatedOk, seatedOk, ?_⟩
  have slashReplay : epochReplayAction (config := config) (checks := checks) .slashings
      (epoch.registered, epoch.reserveRecorded) = .ok
        (epoch.slashed, epoch.reserveRecorded ++
          [⟨.slashings, ⟨fork, epoch.registered⟩, ⟨fork, epoch.slashed⟩, 0, epoch.limit⟩]) := by
    simp [epochReplayAction, recordBalance, epoch.limitOk, epoch.slashedOk, bind, Except.bind,
      pure, Except.pure]
  simp only [epochBalanceReplay, EpochTrace.run, EpochStage.prefixStages, List.foldlM_cons,
    List.foldlM_nil, epochReplayAction_carried (by simp) epoch.justifiedOk,
    epochReplayAction_carried (by simp) epoch.scoredOk,
    show epochReplayAction (config := config) (checks := checks) .rewards (epoch.scored, []) =
      .ok (epoch.rewarded, epoch.recorded) from epoch.replay, epoch.reserveReplay,
    epochReplayAction_carried (k := .registry) (by simp) epoch.registeredOk, slashReplay,
    epochReplayAction_carried (by simp) epoch.resetOk, bind, Except.bind] at replayed
  simp only [EpochStage.Edge] at depositedOk consolidatedOk
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceDIte] at depositedOk consolidatedOk ⊢
    simp only [epochReplayAction, electra, ↓reduceDIte, depositedOk, consolidatedOk,
      carryBalance, seatedAction, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at replayed
    rw [← replayed.2]
    simp
  · simp only [electra, ↓reduceDIte] at depositedOk consolidatedOk ⊢
    subst depositedOk consolidatedOk
    simp only [epochReplayAction, electra, ↓reduceDIte, carryBalance, seatedAction, bind,
      Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replayed
    simp [← replayed.2]

/-- Before PQ, the stages before the payments end with the pending consolidations.

So the replay's consolidations event reads the state after the stages. -/
theorem funding_epoch_site {fork : Fork} {s t : BeaconState preset fork}
    (early : fork < .pq)
    (ok : epochBeforePayments config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events)) :
    ∃ (reset deposited : BeaconState preset fork) (epoch : ReplayedPrefix config checks s reset),
      EpochStage.Edge config checks .pendingDeposits reset deposited ∧
      EpochStage.Edge config checks .pendingConsolidations deposited t ∧
      events = epoch.reserveRecorded ++
        [⟨.slashings, ⟨fork, epoch.registered⟩, ⟨fork, epoch.slashed⟩, 0, epoch.limit⟩] ++
        if electra : .pectra ≤ fork then
          [⟨.deposits, ⟨fork, reset⟩, ⟨fork, deposited⟩,
            consumedDeposits reset deposited electra, 0⟩,
          ⟨.consolidations, ⟨fork, deposited⟩, ⟨fork, t⟩,
            consumedConsolidations deposited t electra,
            consumedConsolidations deposited t electra⟩]
        else [] := by
  obtain ⟨reset, deposited, consolidated, epoch, depositedOk, consolidatedOk, seatedOk, equal⟩ :=
    funding_epoch_site_seats ok replayed
  -- Before PQ the seat pass keeps the state.
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt early
  simp only [EpochStage.Edge, notPq, ↓reduceDIte] at seatedOk
  subst seatedOk
  exact ⟨reset, deposited, epoch, depositedOk, consolidatedOk, equal⟩

/-- From Electra, the six stages before the pending deposits keep the deposit carry.

After the justification they are mutator frames, so the reset keeps the balances matched. -/
theorem funding_epoch_prefix {fork : Fork} {s reset : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (epoch : EpochPrefix config checks s reset) (matched : BalancesMatch s) :
    reset.depositBalanceToConsume = s.depositBalanceToConsume ∧
      MutatorFrame epoch.justified reset ∧ BalancesMatch reset := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have carry : reset.depositBalanceToConsume = s.depositBalanceToConsume :=
    epoch.trace.transport (fun a b => b.depositBalanceToConsume = a.depositBalanceToConsume)
      (fun _ => rfl) (by intro _ _ _ one two; exact two.trans one)
      (fun _ member _ _ computed => (EpochStage.action_cases.mp computed).depositCarry
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun))
  have scoredOk := epoch.scoredOk
  have resetOk := epoch.resetOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredOk resetOk
  -- The reset of the deposit votes runs only before Heze; from Heze it keeps the state.
  have resetFrame : MutatorFrame epoch.slashed reset := by
    split at resetOk
    · exact frame_processEth1DataReset resetOk
    · exact Eq.mpr (congrArg (MutatorFrame epoch.slashed) resetOk.symm) (MutatorFrame.refl _)
  -- From PQ the reserve rewards raise balances only; before PQ they keep the state.
  have reservedFrame : MutatorFrame epoch.rewarded epoch.reserved := by
    have reservedOk := epoch.reservedOk
    simp only [EpochStage.Edge] at reservedOk
    split at reservedOk
    · exact processReserveRewards_rel MutatorFrame MutatorFrame.refl
        (fun one two => one.trans two)
        (fun raised => mutatorEpochFrameLaws.increaseBalance raised) reservedOk
    · exact Eq.mpr (congrArg (MutatorFrame epoch.rewarded) reservedOk.symm)
        (MutatorFrame.refl _)
  have frame := (frame_processInactivityUpdates scoredOk).trans <|
    (frame_processRewardsAndPenalties epoch.rewardedOk).trans <| reservedFrame.trans <|
    (frame_processRegistryUpdates epoch.registeredOk).trans <|
    (frame_processSlashings epoch.slashedOk).trans resetFrame
  exact ⟨carry, frame, frame.balancesMatch <| balancesMatch_of_sameSizes
    (sameSizes_processJustificationAndFinalization epoch.justifiedOk) matched⟩

/-- Up to the payments, an epoch's deposit credits plus its final carry stay within a bound.

The bound is its starting carry plus `cap`.

`cap` is any bound on the churn read by the pending deposits.

Their input follows the six stages before them. -/
private theorem funding_epoch_capacity_le {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (withdrawal : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : epochBeforePayments config checks s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events))
    (matched : BalancesMatch s) (cap : Nat)
    (capOk : ∀ (reset : BeaconState preset fork) churn,
      EpochTrace (EpochStage.action config checks)
        [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
          .eth1Reset] s reset →
      depositChurnLimit config reset = .ok churn → churn.toNat ≤ cap) :
    (events.map funding_deposit_credit).sum + (t.depositBalanceToConsume electra).toNat ≤
      (s.depositBalanceToConsume electra).toNat + cap := by
  obtain ⟨reset, deposited, consolidated, epoch, depositedOk, consolidatedOk, seatedOk, equal⟩ :=
    funding_epoch_site_seats ok replayed
  -- The seat pass keeps the deposit carry.
  have seatedCarry := seatedOk.depositCarry nofun
  obtain ⟨carry, -, resetMatch⟩ := funding_epoch_prefix electra epoch.toEpochPrefix matched
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk consolidatedOk
  have rewardsZero := funding_rewards_events (by simp [funding_no_deposits]) epoch.replay
  have rewardsBound := replayRewards_bounded (by simp [EventsBounded]) epoch.replay
  have rewardsSum := funding_no_deposit_credit rewardsBound rewardsZero
  -- The reserve events are not deposits, so they credit no deposit.
  have reserveSum : (epoch.reserveRecorded.map funding_deposit_credit).sum = 0 := by
    obtain ⟨added, eq, sources⟩ := reserveReplay_events epoch.reserveReplay
    simp only at eq
    rw [eq, List.map_append, List.sum_append, rewardsSum, Nat.zero_add]
    apply List.sum_eq_zero
    intro amount member
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    simp [funding_deposit_credit, sources e inside]
  have bound := funding_pending_capacity_atFork electra withdrawal depositedOk resetMatch cap
    (fun churn churnOk => capOk reset churn epoch.trace churnOk)
  rw [equal]
  simp only [List.map_append, List.sum_append, reserveSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, funding_deposit_credit, electra, ↓reduceDIte, reduceCtorEq,
    false_and, and_self, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  rw [seatedCarry, depositCarryLaws.processPendingConsolidations consolidatedOk]
  rw [carry] at bound
  exact bound

/-- The epoch is cut after the stages before the payments.

The later stages keep the deposit balance. -/
private theorem funding_epoch_result {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) :
    ∃ middle, epochBeforePayments config checks s = .ok middle ∧
      t.depositBalanceToConsume = middle.depositBalanceToConsume := by
  have trace := processEpoch_trace ok
  change EpochTrace _ (EpochStage.prefixStages ++ (EpochStage.middleStages ++
    EpochStage.tailStages)) _ _ at trace
  obtain ⟨middle, head, tail⟩ := EpochTrace.append_iff.mp trace
  refine ⟨middle, (epochBeforePayments_eq_run config checks s).trans
    (EpochTrace.run_ok_iff.mpr head), ?_⟩
  refine tail.transport
    (fun a b : BeaconState preset fork => b.depositBalanceToConsume = a.depositBalanceToConsume)
    (fun _ => rfl) (fun one two => two.trans one) ?_
  intro k member a b computed
  exact (EpochStage.action_cases.mp computed).depositCarry (by
    rintro rfl
    simp [EpochStage.middleStages, EpochStage.tailStages] at member)

/-- A step spends at most the carry plus a rate per epoch it enters.

The only step that changes the carry processes the epoch of its input. -/
private theorem funding_step_capacity_rate {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (matched : BalancesMatch x.state)
    (withdrawal : .pq ≤ x.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) (rate : Nat → Nat)
    -- The pending deposits of the epoch that the step processes read their churn.
    --
    -- They read it after the six stages before them.
    --
    -- That state has the validators and the slot of that input.
    --
    -- This hypothesis bounds that churn by the rate of the input's epoch.
    (capOk : ∀ (cached reset : BeaconState preset x.fork) churn,
      cached.validators = x.state.validators → cached.slot = x.state.slot →
      EpochTrace (EpochStage.action config checks)
        [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
          .eth1Reset] cached reset →
      depositChurnLimit config reset = .ok churn →
      churn.toNat ≤ rate (getCurrentEpoch x.state).toNat) :
    fundingCarry y + (events.map funding_deposit_credit).sum ≤
      fundingCarry x + ∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat -
        (getCurrentEpoch x.state).toNat), rate ((getCurrentEpoch x.state).toNat + k) := by
  cases step with
  | @block fork _ _ engine signed due ok =>
    have zero : (events.map funding_deposit_credit).sum = 0 := by
      by_cases before : fork < .glamsterdam
      · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨added, replay⟩ := blockBalanceReplay_result _ _ before engine signed.message
          blockRun.processedOk
        have zero := funding_block_credit before engine signed.message matched replay
        simp only [Step.balanceEvents, before, ↓reduceDIte, replay,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
        subst events
        exact zero
      · exact funding_block_credit_gloas (Nat.le_of_not_lt before) engine signed.message matched
          (Step.balanceEvents_block_gloas (Nat.le_of_not_lt before) replayed)
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    rw [zero]
    have kept := depositCarry_processBlock blockRun.processedOk
    simp only [fundingCarry, kept]
    omega
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨crossings, crossingOk, _⟩ := upgradeBalanceReplay_bounded upgrades
    have crossingZero := funding_upgrade_credit crossingOk
    have carryUpgrade := depositCarry_processUpgrades upgrades
    have slotUpgrade := processUpgrades_slot upgrades
    obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
    have nextOk := run.liftedNextOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    have cachedMatch := (frame_processSlot run.cachedOk).balancesMatch matched
    have cachedCarry : run.cached.depositBalanceToConsume = x.state.depositBalanceToConsume :=
      cachedEq ▸ rfl
    have cachedValidators : run.cached.validators = x.state.validators :=
      cachedEq ▸ rfl
    have cachedSlot : run.cached.slot = x.state.slot :=
      cachedEq ▸ rfl
    have sum := run.next_toNat
    have sameCarry : fundingCarry y = fundingCarry ⟨x.fork, run.epoched⟩ := by
      change fundingCarry y = fundingCarry ⟨x.fork, advanced⟩ at carryUpgrade
      rw [carryUpgrade]
      subst advanced
      rfl
    obtain ⟨last, epochOk⟩ | ⟨last, same⟩ := epochIfLast_cases run.epochedOk
    · obtain ⟨middle, updated, added, replay, _⟩ :=
        epochBalanceReplay_result run.cached run.epoched epochOk
      simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte,
        replay, advanceOk, crossingOk, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at replayed
      subst events
      rw [List.map_append, List.sum_append, crossingZero, Nat.add_zero, sameCarry]
      have epochDiff : (getCurrentEpoch y.state).toNat -
          (getCurrentEpoch x.state).toNat = 1 := by
        have epochs := nextSlot_epoch_of_boundary sum last
        rw [getCurrentEpoch_toNat, slotUpgrade]
        subst advanced
        dsimp only [AdvanceSlotRun.result] at *
        rw [getCurrentEpoch_toNat]
        omega
      rw [epochDiff, Finset.sum_range_one, Nat.add_zero]
      by_cases electra : .pectra ≤ x.fork
      · obtain ⟨site, siteOk, kept⟩ := funding_epoch_result epochOk
        obtain ⟨siteEvents, siteReplay⟩ := epochBalanceReplay_before siteOk
        have equal := Except.ok.inj (siteReplay.symm.trans replay)
        cases equal
        have bound := funding_epoch_capacity_le electra withdrawal siteOk siteReplay cachedMatch _
          (fun reset churn trace churnOk =>
            capOk run.cached reset churn cachedValidators cachedSlot trace churnOk)
        simpa only [fundingCarry, electra, ↓reduceDIte, kept, cachedCarry,
          Nat.add_comm] using bound
      · have zero := funding_epoch_early (Nat.lt_of_not_le electra) cachedMatch replay
        simp only [fundingCarry, electra, ↓reduceDIte, zero, Nat.zero_add]
        exact Nat.zero_le _
    · simp only [Step.balanceEvents, run.cachedOk, nextOk, last, ↓reduceIte,
        advanceOk, crossingOk, bind, Except.bind, pure, Except.pure,
        List.nil_append, Except.ok.injEq] at replayed
      subst events
      rw [crossingZero, sameCarry, same]
      simp only [fundingCarry, cachedCarry]
      omega

/-- A potential grows along a run by at most a rate per epoch entered plus the event credits.

The rate `rate e` is charged once for each epoch `e` from the start of a step to its end.

Each step's bound may also use that the step is in the run and ends within the window.

That is, the epoch of its end is at most `high + 1`. -/
private theorem funding_run_bound_rate (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) (rate : Nat → Nat)
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), tail.Contains step → b.fork ≤ y.fork →
      (getCurrentEpoch b.state).toNat ≤ high + 1 → ∀ added, step.balanceEvents = .ok added →
      potential b + (added.map spent).sum ≤ potential a +
        (∑ k ∈ Finset.range ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat),
          rate ((getCurrentEpoch a.state).toNat + k)) + (added.map gained).sum) :
    potential y + (events.map spent).sum ≤ potential x +
      (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        rate ((getCurrentEpoch x.state).toNat + k)) + (events.map gained).sum := by
  induction tail generalizing events with
  | nil => cases replayed; simp
  | @snoc middle last pre step ih =>
    have beforeFork : middle.fork ≤ last.fork := step.chainStep.fork_le
    have beforeEpoch := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have within := beforeEpoch.trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [within, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have previous := ih within prior priorOk
      (fun before inner member fork => stepBound before inner (.earlier member step)
        (Nat.le_trans fork beforeFork))
    have latest := stepBound pre step (.last pre step) (Nat.le_refl _) endEpoch added addedOk
    have start : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch middle.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have count : (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat =
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) := by omega
    have shift : ∀ k, (getCurrentEpoch x.state).toNat +
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat + k) =
        (getCurrentEpoch middle.state).toNat + k := by omega
    rw [count, Finset.sum_range_add, List.map_append, List.sum_append, List.map_append,
      List.sum_append]
    simp only [shift]
    omega

/-- `funding_run_bound`, where each step's bound may also use that the step ends within the window.

That is, the epoch of its end is at most `high + 1`.

The churn of each epoch is at most the deposit cap, whose flag must be set from Gloas on. -/
theorem funding_run_bound_of (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), (gloas = false → b.fork < .glamsterdam) →
      (getCurrentEpoch b.state).toNat ≤ high + 1 → ∀ added, step.balanceEvents = .ok added →
      potential b + (added.map spent).sum ≤ potential a +
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          Apriori.depositCapFor config gloas + (added.map gained).sum) :
    potential y + (events.map spent).sum ≤ potential x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas + (events.map gained).sum := by
  have bound := funding_run_bound_rate potential spent gained
    (fun _ => Apriori.depositCapFor config gloas) tail high endEpoch
    events replayed (fun pre step _ fork within added ok => by
      simpa using stepBound pre step (fun off => Nat.lt_of_le_of_lt fork (flag off)) within
        added ok)
  simpa using bound

/-- A potential grows along a run by at most the churn per epoch plus the event credits.

Each step must bound the potential after it, plus the spent part of its events.

That bound is the potential before it, the churn of each epoch it enters and the gained part.

The churn of each epoch is at most the deposit cap, whose flag must be set from Gloas on.

The run then meets the same bound, with the epochs counted from its start. -/
theorem funding_run_bound (potential : ForkedBeaconState preset → Nat)
    (spent gained : BalanceEvent preset → Nat) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), (gloas = false → b.fork < .glamsterdam) →
      ∀ added, step.balanceEvents = .ok added →
      potential b + (added.map spent).sum ≤ potential a +
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          Apriori.depositCapFor config gloas + (added.map gained).sum) :
    potential y + (events.map spent).sum ≤ potential x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        Apriori.depositCapFor config gloas + (events.map gained).sum :=
  funding_run_bound_of potential spent gained tail gloas flag high endEpoch events replayed
    (fun pre step flag _ added ok => stepBound pre step flag added ok)

theorem funding_window_of_steps {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (unique : PubkeysDistinct y.state)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), b.fork < .glamsterdam →
      ∀ added, step.balanceEvents = .ok added →
      fundedStake b + fundingCarry b ≤ fundedStake a + fundingCarry a +
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
        (added.map fundingCredit).sum) :
    Models.stake (effectiveWeight y.state) (activeKeys y.state) ≤
      activeStakeWindow (config := config) x high events := by
  have bound := funding_run_bound (fun s => fundedStake s + fundingCarry s) (fun _ => 0)
    fundingCredit tail false (fun _ => early) high endEpoch events replayed
    (fun pre step early added ok => by simpa using stepBound pre step (early rfl) added ok)
  rw [show ∀ l : List (BalanceEvent preset), (l.map fun _ => 0).sum = 0 by simp,
    Nat.add_zero] at bound
  have active := funding_active_le y
    (BeaconState.RegistryWithinLimit.indexable (y.state.validators.bound early)) unique
  have count : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  have larger := Nat.mul_le_mul_right
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat count
  simp only [activeStakeWindow, delay, ↓reduceIte, depositWindow, fundingCarry,
    Apriori.depositCapFor_false] at *
  omega

/-- Take the deposit carry at the end of a branch plus its deposit credits.

It is at most the carry at its start plus a rate for each epoch the branch processes. -/
theorem funding_deposit_run_rate {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (withdrawal : .pq ≤ y.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (rate : Nat → Nat)
    -- This bounds the churn that the pending deposits of an epoch read by the rate of that epoch.
    --
    -- They read it after the six stages before them.
    --
    -- That state has the validators and the slot of the epoch's input `a`.
    --
    -- The branch reaches `a` by `epoch a ≤ high + 1`, and a step of the branch starts there.
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
            .eth1Reset]
          cached reset →
        depositChurnLimit config reset = .ok churn →
        churn.toNat ≤ rate (getCurrentEpoch a.state).toNat) :
    fundingCarry y + (events.map funding_deposit_credit).sum ≤ fundingCarry x +
      ∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        rate ((getCurrentEpoch x.state).toNat + k) := by
  have bound := funding_run_bound_rate fundingCarry funding_deposit_credit (fun _ => 0) rate
    tail high endEpoch events replayed (fun pre step member bFork within added ok => by
      have aFork := Nat.le_trans step.chainStep.fork_le bFork
      have aEpoch := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans within
      simpa using funding_step_capacity_rate step
        (run_justified_separated (shared.append pre) genesis).1.balancesMatch
        (fun pq => withdrawal (Nat.le_trans pq aFork)) ok rate
        (capOk pre step member aFork aEpoch))
  rw [show ∀ l : List (BalanceEvent preset), (l.map fun _ => 0).sum = 0 by simp,
    Nat.add_zero] at bound
  exact bound

/-- Take the deposit carry at the end of a branch plus its deposit credits.

It is at most the carry at its start plus `rate` for each epoch the branch enters.

The deposit churn of each epoch must be at most `rate`. -/
private theorem funding_deposit_run {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (withdrawal : .pq ≤ y.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (rate : Nat)
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
            .eth1Reset]
          cached reset →
        depositChurnLimit config reset = .ok churn → churn.toNat ≤ rate) :
    fundingCarry y + (events.map funding_deposit_credit).sum ≤ fundingCarry x +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * rate := by
  have bound := funding_deposit_run_rate shared tail genesis high endEpoch events replayed
    withdrawal (fun _ => rate) capOk
  simpa using bound

/-- Deposit credits outside the withdrawn-key bypass spend at most `rate` per epoch.

They also spend the deposit balance left at `x`.

The deposit churn where each step of the run starts must be at most `rate`. -/
theorem funding_deposit_capacity_rate {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    (withdrawal : .pq ≤ y.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (rate : Nat)
    -- The pending deposits read their churn after six stages of the epoch that start at `a`.
    (capOk : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ step : Step config checks a b, tail.Contains step →
      a.fork ≤ y.fork → (getCurrentEpoch a.state).toNat ≤ high + 1 →
      ∀ (cached reset : BeaconState preset a.fork) churn,
        cached.validators = a.state.validators → cached.slot = a.state.slot →
        EpochTrace (EpochStage.action config checks)
          [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
            .eth1Reset]
          cached reset →
        depositChurnLimit config reset = .ok churn → churn.toNat ≤ rate) :
    (events.map fun e =>
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ Finset.range e.after.state.validators.data.size,
          if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      else 0).sum ≤
      (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat
        else 0) + driftHorizon x high * rate := by
  have bound := funding_deposit_run shared tail genesis high endEpoch events replayed
    withdrawal rate capOk
  have count : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  have larger := Nat.mul_le_mul_right rate count
  change (events.map funding_deposit_credit).sum ≤ fundingCarry x + driftHorizon x high * rate
  omega

/-- Deposit credits outside the withdrawn-key bypass spend the interval's actual capacity. -/
theorem funding_deposit_capacity {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (early : y.fork < .glamsterdam)
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events) :
    (events.map fun e =>
      if e.source = .deposits ∧ .pectra ≤ e.before.fork then
        ∑ i ∈ Finset.range e.after.state.validators.data.size,
          if (e.before.state.validators.data[i]?.map (fun v =>
            decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch e.before.state).toNat))).getD
            false then 0 else actualBalanceAt e.after i - actualBalanceAt e.before i
      else 0).sum ≤ depositWindow (config := config) x high :=
  funding_deposit_capacity_rate shared tail genesis high endEpoch events replayed
    (fun pq => absurd (Nat.lt_of_lt_of_le early (by decide)) (Nat.not_lt_of_le pq))
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
    (fun _ _ _ aFork _ _ _ _ _ _ _ churnOk =>
      depositChurnLimit_le_max (Nat.lt_of_le_of_lt aFork early) churnOk)

/-! ## The activation and exit churn

An upper envelope of the churn of EIP-7251 bounds the exit churn and the deposit churn.

It holds before Gloas, and it grows with the total active balance.
-/

/-- Before Gloas, a computed exit churn limit reads a total active balance. -/
theorem exitChurnLimit_total {fork : Fork} {s : BeaconState preset fork} {rate : Gwei}
    (early : fork < .glamsterdam) (computed : exitChurnLimit config s = .ok rate) :
    ∃ total, getTotalActiveBalance s = .ok total := by
  simp only [exitChurnLimit, show ¬ .glamsterdam ≤ fork from Nat.not_le_of_lt early,
    ↓reduceIte, getActivationExitChurnLimit, getBalanceChurnLimit, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, ⟨total, read, _⟩, _⟩ := computed
  exact ⟨total, read⟩

namespace Apriori

/-- An upper envelope `delta T` of the Electra balance churn, in Gwei, at an active stake `T`.

It rounds the stake over the churn quotient down to an increment.

It then takes the minimum if that is larger.

The balance churn of EIP-7251 takes the larger value first, and rounds after.

So `delta T` is at least that churn, and equal when the minimum is a multiple of the increment.

The minimum `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` is a multiple in the mainnet and minimal configs. -/
def balanceChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (total / config.CHURN_LIMIT_QUOTIENT.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The activation and exit part `activationExitChurn T` of the balance churn.

It is the activation and exit churn of EIP-7251, with `delta T` in place of the balance churn. -/
def activationExitChurn (preset : Preset) (config : Config) (total : Nat) : Nat :=
  min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat (balanceChurn preset config total)

namespace Internal

open Uint64 in
/-- Before Gloas, a state's exit churn is at most the activation and exit churn of its total. -/
theorem exit_rate_le_churn {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) {total rate : Gwei}
    (read : getTotalActiveBalance s = .ok total)
    (computed : exitChurnLimit config s = .ok rate) :
    rate.toNat ≤ activationExitChurn preset config total.toNat := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have value : rate = min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
      (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        (total / config.CHURN_LIMIT_QUOTIENT))) := by
    simp only [exitChurnLimit, notGloas, ↓reduceIte, getActivationExitChurnLimit, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, balanceOk, rfl⟩ := computed
    obtain ⟨_, again, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp balanceOk
    cases read.symm.trans again
    rfl
  rw [value, UInt64.toNat_min, toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have share := Nat.div_add_mod (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have rounded :
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
          (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) -
        max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
          (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) %
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ balanceChurn preset config total.toNat := by
    unfold balanceChurn
    rw [Nat.mul_comm (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat)]
    rcases Nat.le_total config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (total.toNat / config.CHURN_LIMIT_QUOTIENT.toNat) with low | high
    · rw [Nat.max_eq_right low]
      omega
    · rw [Nat.max_eq_left high]
      omega
  exact min_le_min_left _ rounded

/-- The activation and exit churn grows with the total active balance. -/
theorem exit_churn_mono {low high : Nat} (less : low ≤ high) :
    activationExitChurn preset config low ≤ activationExitChurn preset config high := by
  exact min_le_min_left _
    (max_le_max_left _ (Nat.mul_le_mul_right _
      (Nat.div_le_div_right (Nat.div_le_div_right less))))

end Internal

end Apriori

/-- Before Gloas, the deposit churn is at most the activation and exit churn of the total at `a`.

The pending deposits read it after six stages of the epoch, from the validators and slot of `a`. -/
theorem depositChurn_le_activationExitChurn {a : ForkedBeaconState preset}
    (aEarly : a.fork < .glamsterdam) (cached reset : BeaconState preset a.fork) {churn : Gwei}
    -- The stages start from the validators and the slot of `a`.
    (validators : cached.validators = a.state.validators) (slot : cached.slot = a.state.slot)
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .reserveRewards, .registry, .slashings,
        .eth1Reset] cached reset)
    (churnOk : depositChurnLimit config reset = .ok churn) :
    ∃ total, getTotalActiveBalance a.state = .ok total ∧
      churn.toNat ≤ Apriori.activationExitChurn preset config total.toNat := by
  have before : a.fork < .pq := Nat.lt_trans aEarly (by decide)
  -- The seven stages keep activity at the current epoch and the effective balances.
  have kept : ActiveStep cached reset ∧ EffectiveKept cached reset ∧
      cached.validators.data.size ≤ reset.validators.data.size := by
    refine trace.transport (fun s t => ActiveStep s t ∧ EffectiveKept s t ∧
        s.validators.data.size ≤ t.validators.data.size)
      (fun s => ⟨.refl s, EffectiveKept.refl s, Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, EffectiveKept.trans one.2.1 two.2.1 one.2.2,
        one.2.2.trans two.2.2⟩) ?_
    intro k member s t computed
    have edge := EpochStage.action_cases.mp computed
    by_cases registry : k = .registry
    · subst registry
      have keeps := stepKeeps_processRegistryUpdates_of_beforePq before
        (show processRegistryUpdates config s = .ok t from edge)
      exact ⟨keeps.2, effectiveKept_registry edge, keeps.1⟩
    · have same := edge.validators_eq ⟨registry, by rintro rfl; simp at member,
        by rintro rfl; simp at member, fun _ => by rintro rfl; simp at member⟩
        fun _ => by rintro rfl; simp at member
      exact ⟨ActiveStep.of_validators (congrArg (·.data) same) (edge.slot_eq),
        effectiveKept_data (congrArg (·.data) same),
        Nat.le_of_eq (congrArg (·.data.size) same).symm⟩
  have resetEpoch : getCurrentEpoch reset = getCurrentEpoch cached := by
    simp only [getCurrentEpoch, kept.1.1]
  have resetTotal := total_active_congr
    (kept.1.2.mono (getCurrentEpoch_le_activityFixedEpoch cached)) resetEpoch kept.2.1
    before before
  have cachedEpoch : getCurrentEpoch cached = getCurrentEpoch a.state := by
    simp only [getCurrentEpoch, slot]
  have cachedTotal := total_active_congr
    (ActiveKept.of_validators (congrArg (·.data) validators) _) cachedEpoch
    (effectiveKept_data (congrArg (·.data) validators)) before before
  -- Before Gloas the deposit churn is the activation and exit churn.
  have notGloas : ¬ .glamsterdam ≤ a.fork := Nat.not_le_of_lt aEarly
  rw [depositChurnLimit_of_lt aEarly] at churnOk
  have exitOk : exitChurnLimit config reset = .ok churn := by
    simpa only [exitChurnLimit, notGloas, ↓reduceIte] using churnOk
  obtain ⟨total, read⟩ := DirectSafety.exitChurnLimit_total aEarly exitOk
  refine ⟨total, ?_, Apriori.Internal.exit_rate_le_churn aEarly read exitOk⟩
  rw [← cachedTotal, ← resetTotal]
  exact read

end

end EthLib.Consensus.DirectSafety
