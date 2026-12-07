import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.Genesis
import EthLib.Cryptography.Bls.Signatures
/-! Review-only: an executed run that refutes `effectiveBalance_ge_of_voterRun` at PQ, by `#eval`.

Evidence, not a proof. See README.md for the assumptions. -/
namespace EthLib.Consensus.Witness
open Base

/-- Minimal, with the upward band a quarter of an increment (not `IncrementWithinUpwardBand`). -/
def P : Preset := { Preset.minimal with EFFECTIVE_BALANCE_INCREMENT := 5, HYSTERESIS_QUOTIENT := 2, HYSTERESIS_UPWARD_MULTIPLIER := 1, HYSTERESIS_DOWNWARD_MULTIPLIER := 1 }

/-- Minimal, with every fork through PQ at genesis. -/
def C : Config := { Config.minimal with
  ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
  DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0,
  GLOAS_FORK_EPOCH := 0, HEZE_FORK_EPOCH := 0, PQ_FORK_EPOCH := 0 }

def checks : SignatureChecks := .acceptAll

def eth (n : Nat) : Gwei := (n * 1000000000).toUInt64
def gwei (n : Nat) : Gwei := n.toUInt64

def key (i : Nat) : Cryptography.Bls.BLSPubkey :=
  Cryptography.Bls.Signatures.pointToPubkey (Cryptography.Bls.G1.mulNat Cryptography.Bls.G1.generator (i + 1))

/-- Credentials `0x01` with address byte `i`. -/
def creds (i : Nat) : Bytes32 :=
  Vector.ofFn fun j => if j.val = 0 then 1 else if j.val = 31 then (i + 1).toUInt8 else 0

def activeValidator (i : Nat) : Validator :=
  { pubkey := key i, withdrawalCredentials := creds i, effectiveBalance := eth 32, slashed := false,
    activationEligibilityEpoch := 0, activationEpoch := 0, exitEpoch := FAR_FUTURE_EPOCH,
    withdrawableEpoch := FAR_FUTURE_EPOCH }

def genesis : BeaconState P .phase0 :=
  let s := emptyGenesisState (preset := P) (fork := .phase0) C (by decide) 0 (Vector.replicate 32 0) 0
    (Vector.replicate 32 0)
  let vs : Array Validator := #[activeValidator 0, activeValidator 1, activeValidator 2,
    activeValidator 3, activeValidator 4, activeValidator 5, activeValidator 6, activeValidator 7]
  let bs : Array Gwei := #[eth 32, eth 32, eth 32, eth 32, eth 32, eth 32, eth 32, eth 32]
  { s with validators := .ofData vs (fun _ => by simp [vs, P, Preset.minimal, Preset.mainnet]; decide),
           balances := ⟨bs, fun _ => by simp [bs, P, Preset.minimal, Preset.mainnet]; decide⟩ }

open Uint64 in
def toPq (config : Config) (pre : BeaconState P .hegota) :
    Except TransitionError (BeaconState P .pq) := do
  let validators := pre.validators.data
  let bid := pre.latestExecutionPayloadBid (by decide)
  let window := pre.ptcWindow (by decide)
  let n := P.PTC_SIZE_PQ.toNat
  let committees ← if fits : n ≤ P.PTC_SIZE.toNat then
    pure (window.elements.map fun committee => (committee.take n).cast (Nat.min_eq_left fits))
  else liftSsz (.error (.count n P.PTC_SIZE.toNat))
  let post : BeaconState P .pq := {
    genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions := ⟨pre.forkVersions.currentVersion, config.PQ_FORK_VERSION, getCurrentEpoch pre⟩
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := .ofData validators fun before => absurd before (by decide)
    balances := carryList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ => carryList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => carryList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun during => absurd during.2 (by decide)
    nextSyncCommittee := fun during => absurd during.2 (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun during => absurd during.2 (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => carryList (by decide) (pre.pendingDeposits (by decide))
    pendingPartialWithdrawals := fun _ => carryList (by decide) (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => carryList (by decide) (pre.pendingConsolidations (by decide))
    -- The lookahead is drawn below, on the upgraded registry.
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => pre.builders (by decide)
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => pre.builderPendingPayments (by decide)
    builderPendingWithdrawals := fun _ => pre.builderPendingWithdrawals (by decide)
    latestExecutionPayloadBid := fun _ => { bid with blobKzgCommitments := carryList (by decide) bid.blobKzgCommitments }
    payloadExpectedWithdrawals := fun _ => carryList (by decide) (pre.payloadExpectedWithdrawals (by decide))
    ptcWindow := fun _ => .ofVector committees
    validatorPqRegistrations := fun _ => pre.validatorPqRegistrations (by decide)
    builderPqRegistrations := fun _ => pre.builderPqRegistrations (by decide)
    validatorPreregistrations := fun _ => ⟨#[]⟩ }
  -- The proposers of the upgrade epoch and of the lookahead, with the seeds of the Heze state.
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

def upgradeTo : Nat → ForkedBeaconState P → Except TransitionError (ForkedBeaconState P)
  | 0, s => pure s
  | n + 1, s => do upgradeTo n (← upgradeNext C checks s).val


end EthLib.Consensus.Witness
namespace EthLib.Consensus.Witness
def trace : Nat → ForkedBeaconState P → List String
  | 0, _ => []
  | n + 1, s => match upgradeNext C checks s with
    | .ok t => s!"{repr t.val.fork}" :: trace n t.val
    | .error e => [s!"from {repr s.fork}: {repr e}"]
end EthLib.Consensus.Witness
namespace EthLib.Consensus.Witness
def pqGenesis : Except TransitionError (BeaconState P .pq) := do
  let h ← upgradeTo 8 ⟨.phase0, genesis⟩
  if hh : h.fork = .hegota then toPq C (hh ▸ h.state) else throw (.accessor .noCandidates)
end EthLib.Consensus.Witness

namespace EthLib.Consensus.Witness
open Base Serialization.Ssz

def voter : Nat := 8

def cappedFloor' (preset : Preset) (cap balance : Gwei) : Nat :=
  (min balance cap).toNat - (min balance cap).toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
/-- The voter: an unscheduled reserve validator with `0x01` credentials and an unaligned effective
balance of 31.5 ETH, which freezes its PQ cap. -/
def voterRecord : Validator :=
  { pubkey := key 8, withdrawalCredentials := creds 8, effectiveBalance := gwei 31500000001,
    slashed := false, activationEligibilityEpoch := 5, activationEpoch := FAR_FUTURE_EPOCH,
    exitEpoch := FAR_FUTURE_EPOCH, withdrawableEpoch := FAR_FUTURE_EPOCH }

def deposit (i : Nat) (amount : Gwei) : PendingDeposit :=
  { pubkey := key i, withdrawalCredentials := creds i, amount, signature := Vector.replicate 96 0,
    slot := 0 }

def push {α : Type} {limit : Nat} (l : ForkList .glamsterdam .pq α limit) (x : α) :
    ForkList .glamsterdam .pq α limit := ⟨l.data.push x, fun before => absurd before (by decide)⟩

def setup (big : Gwei) (s : BeaconState P .pq) : Except TransitionError (BeaconState P .pq) := do
  let emptyRoot ← parentRequestsRoot C (s.latestExecutionPayloadBid (by decide)) (by decide)
    (ExecutionRequests.empty P .pq)
  let bid := s.latestExecutionPayloadBid (by decide)
  return { s with
    slot := 87
    validators := .ofData (s.validators.data.push voterRecord) fun before => absurd before (by decide)
    balances := push s.balances (gwei 40000000000)
    previousEpochParticipation := fun h => push (s.previousEpochParticipation h) 0
    currentEpochParticipation := fun h => push (s.currentEpochParticipation h) 0
    inactivityScores := fun h => push (s.inactivityScores h) 0
    pendingDeposits := fun h => ⟨#[deposit 0 big, deposit 8 (gwei 3)],
      fun before => absurd before (by decide)⟩
    latestExecutionPayloadBid := fun _ => { bid with executionRequestsRoot := emptyRoot } }

def voterView (s : BeaconState P .pq) : String :=
  match s.validators.data[voter]?, s.balances.data[voter]? with
  | some v, some b => s!"slot {s.slot} voterEB {v.effectiveBalance} balance {b} act {v.activationEpoch} elig {v.activationEligibilityEpoch} exit {v.exitEpoch}"
  | _, _ => "voter missing"

def emptyList {α : Type} {limit : Nat} : ForkList .glamsterdam .pq α limit :=
  ⟨#[], fun before => absurd before (by decide)⟩

/-- A block at the slot of the state, with no operation, and a self-built bid on a full parent. -/
def block (s : BeaconState P .pq) : Except TransitionError (BeaconBlock P .pq) := do
  let proposer ← liftAccessor (getBeaconProposerIndex s)
  let parentRoot ← liftSsz (Serialization.Ssz.SszType.hashTreeRoot s.latestBlockHeader)
  let blockRoot ← liftAccessor (getBlockRootAtSlot s (s.slot - 1))
  let mix ← liftAccessor (getRandaoMix s (getCurrentEpoch s))
  let latest := s.latestBlockHash (by decide)
  let bid : ExecutionPayloadBid P .pq :=
    { parentBlockHash := latest, parentBlockRoot := blockRoot,
      blockHash := Vector.ofFn fun j => if j.val = 0 then 7 else 0, prevRandao := mix,
      feeRecipient := Vector.replicate 20 0, gasLimit := 30000000,
      builderIndex := BUILDER_INDEX_SELF_BUILD, slot := s.slot, value := 0, executionPayment := 0,
      blobKzgCommitments := emptyList, executionRequestsRoot := Vector.replicate 32 0 }
  let body : BeaconBlockBody P .pq :=
    { randaoReveal := Vector.replicate 96 0, eth1Data := fun h => absurd h (by decide),
      graffiti := Vector.replicate 32 0, proposerSlashings := emptyList,
      attesterSlashings := emptyList, attestations := emptyList,
      deposits := fun h => absurd h (by decide), voluntaryExits := emptyList,
      syncAggregate := fun h => absurd h.2 (by decide),
      executionPayload := fun h => absurd h.2 (by decide), blsToExecutionChanges := fun _ => emptyList,
      blobKzgCommitments := fun h => absurd h.2 (by decide),
      executionRequests := fun h => absurd h.2 (by decide),
      signedExecutionPayloadBid := fun _ => ⟨bid, Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY⟩,
      payloadAttestations := fun _ => ⟨#[]⟩,
      parentExecutionRequests := fun _ => ExecutionRequests.empty P .pq }
  return { slot := s.slot, proposerIndex := proposer, parentRoot, stateRoot := Vector.replicate 32 0, body }

def engine : ExecutionEngine P .pq := .constant true

def run : Except TransitionError (List String) := do
  let s0 ← setup (gwei 100000000000) (← pqGenesis)
  let leak0 ← isInInactivityLeak s0
  let slotted0 ← advanceSlot C checks s0
  let b ← block slotted0
  let blocked ← processBlock C checks engine slotted0 b
  let s1 ← advanceSlots C checks 7 blocked
  let leak1 ← isInInactivityLeak s1
  let slotted1 ← advanceSlot C checks s1
  -- The premises of effectiveBalance_ge_of_voterRun at t = 0 and t = 1.
  let v0 ← liftAccessor (getValidatorAt s0 voter)
  let v1 ← liftAccessor (getValidatorAt s1 voter)
  let elig0 ← isEligibleValidator .pq (getPreviousEpoch s0) v0
  let elig1 ← isEligibleValidator .pq (getPreviousEpoch s1) v1
  let w := withdrawalMaxEffectiveBalance P .pq v0
  let bound := min v0.effectiveBalance.toNat (cappedFloor' P w (gwei 40000000000))
  let vEnd ← liftAccessor (getValidatorAt slotted1 voter)
  let slotsInside := (List.range 7).all fun k => ((88 + k + 1) % 8 != 0)
  return [s!"ends: {(s0.slot + 1) % 8 == 0} {(s1.slot + 1) % 8 == 0}; block slot {b.slot} = {slotted0.slot}; slot steps inside epoch: {slotsInside}",
    s!"within: {s0.validators.data.size} {s1.validators.data.size}",
    s!"stalled: {slotted0.finalizedCheckpoint.epoch} ≤ {s0.finalizedCheckpoint.epoch}, {slotted1.finalizedCheckpoint.epoch} ≤ {s1.finalizedCheckpoint.epoch}",
    s!"unslashed premise (validator.slashed = false) holds at t=0: {v0.slashed == false}, at t=1: {v1.slashed == false}",
    s!"voted premise is vacuous: isEligibleValidator pq (previous epoch) voter = .ok {elig0} at t=0, .ok {elig1} at t=1 (false, so the implication holds)",
    s!"VoterStep.block signed premise, with the agreed guard (.altair ≤ fork ∧ fork < .pq), is vacuous at pq: guard holds = {decide (Fork.altair ≤ Fork.pq ∧ Fork.pq < Fork.pq)}",
    s!"VoterStep.block unrequested premise guard (.pectra ≤ fork ∧ fork < .glamsterdam) holds = {decide (Fork.pectra ≤ Fork.pq ∧ Fork.pq < Fork.glamsterdam)}",
    s!"unsourced: consolidations {(s0.pendingConsolidations (by decide)).data.size} {(s1.pendingConsolidations (by decide)).data.size}",
    s!"block: proposer/attester slashings {b.body.proposerSlashings.data.size} {b.body.attesterSlashings.data.size}; parent requests empty {(b.body.parentExecutionRequests (by decide)).isEmpty (by decide)}; voter withdrawable {v0.withdrawableEpoch} > epoch {getCurrentEpoch slotted0}; pending partials {(slotted0.pendingPartialWithdrawals (by decide)).data.size}",
    s!"key kept: {v0.pubkey.bytes == (key 8).bytes} {v1.pubkey.bytes == (key 8).bytes}; W = {w}; bound = min({v0.effectiveBalance}, cappedFloor {cappedFloor' P w (gwei 40000000000)}) = {bound}; final EB {vEnd.effectiveBalance}; conclusion holds: {decide (bound ≤ vEnd.effectiveBalance.toNat)}",
    s!"s0 leak {leak0} fin {s0.finalizedCheckpoint.epoch}: {voterView s0}",
    s!"slotted0: {voterView slotted0}", s!"block: {voterView blocked}",
    s!"s1 leak {leak1}: {voterView s1}", s!"slotted1 = s2: {voterView slotted1} fin {slotted1.finalizedCheckpoint.epoch}"]

#eval run
end EthLib.Consensus.Witness
