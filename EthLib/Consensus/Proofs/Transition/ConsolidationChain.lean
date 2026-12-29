module

public import EthLib.Consensus.Transition.Requests
public import EthLib.Consensus.Transition.EpochUpdates
import Mathlib.Data.List.Sort
-- The kernel evaluates the request and the passes, so it reads the bodies of these definitions.
import all EthLib.Consensus.Accessors
import all EthLib.Consensus.Churn
import all EthLib.Consensus.Mutators
import all EthLib.Consensus.Transition.Requests
import all EthLib.Consensus.Transition.EpochUpdates

/-!
# Proofs: a chain of consolidations moves more than its sources book

A control for the partial withdrawal bound, part 2, on a state of the minimal preset at PQ.

Under the spec as written, the consolidation churn bounds the stake that sources book.

It does not bound the stake that moves along a chain.

PQ `process_consolidation_request` accepts a source that a pending consolidation targets.

The rule is in `specs/izar/beacon-chain.md`.

Eight sources `S1, …, S8` of 256 ETH each request, in one epoch, `S1 → S2`, …, `S7 → S8`, `S8 → T`.

That is four payloads at `MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD = 2`.

The consolidation churn is 256 ETH, so each source books its own 256 ETH and leaves an epoch later.

`process_pending_consolidations` moves `min(balance, effective balance)` (Electra, unchanged at PQ).

`process_effective_balance_updates` follows it in `process_epoch`.

So each source's effective balance has risen by its inflow when its own pass comes.

So the pass of `Sk` moves `256 · k` ETH: 9,216 ETH in all, against 2,048 ETH booked.

`T` receives 2,048 ETH, the sum of the sources' own balances.

The control runs the two epoch steps alone at each epoch, not the whole epoch transition.
-/

@[expose] public section

namespace EthLib.Consensus.ConsolidationChain

open Base Cryptography.Bls Serialization.Ssz

/-- The key of the validator at a position: the zero XMSS prefix, then 39 zero bytes and `i + 1`. -/
def key (i : Nat) : BLSPubkey :=
  ⟨Vector.ofFn fun n => if n.val = 47 then UInt8.ofNat (i + 1) else 0⟩

/-- The execution address of every validator, which each source's request names. -/
def address : ExecutionAddress := Vector.replicate 20 1

/-- `n` ETH in Gwei. -/
def ether (n : Nat) : Gwei := UInt64.ofNat (n * 10 ^ 9)

/-- An active validator from epoch 0 that is not exiting, with the largest `max_effective_balance`.

Izar has no withdrawal credentials, so they are zero. -/
def validator (i : Nat) (balance : Gwei) : Validator where
  pubkey := key i
  withdrawalCredentials := Validator.zeroCredentials
  effectiveBalance := balance
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH
  xmssPubkey := (key i).bytes.extract 8 48
  vrfRoot := Vector.replicate 40 0
  executionAddress := address
  -- A request needs the target's maximum plus one increment to cover both balances.
  --
  -- `S8 → T` holds 256 + 2,048 ETH, which `MAX_EFFECTIVE_BALANCE_IZAR` covers.
  maxEffectiveBalance := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR
  version := 0

/-- Eight sources of 256 ETH at positions 0 to 7, then the target `T` and two others of 2,048 ETH.

The total is 8,192 ETH, so the consolidation churn is 8,192 / 32 = 256 ETH. -/
def balances : Array Gwei :=
  (Array.replicate 8 (ether 256)) ++ #[ether 2048, ether 2048, ether 2048]

/-- The registry, each validator's effective balance equal to its balance. -/
def validators : Array Validator :=
  (List.range 11).toArray.map fun i => validator i balances[i]!

/-- The attesting set of epoch 100: all eleven validators in the core. -/
def attestingSet : AttestingSet Preset.minimal :=
  ⟨100, ⟨(List.range 11).toArray.map UInt64.ofNat, by decide +kernel⟩, ⟨#[], Nat.zero_le _⟩, 0⟩

/-- The state at slot 800, epoch 100, of the minimal preset at PQ.

Its fields other than the registry, the balances, the queues and the attesting sets are empty. -/
def start : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := default
  slot := 800
  forkVersions := ⟨default, default, 0⟩
  latestBlockHeader := ⟨0, 0, default, default, default⟩
  blockRoots := RootedVector.ofVector (Vector.replicate _ default)
  stateRoots := RootedVector.ofVector (Vector.replicate _ default)
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := RootedForkList.ofData validators (by decide)
  balances := ⟨balances, by decide⟩
  randaoMixes := RootedVector.ofVector (Vector.replicate _ default)
  slashings := RootedVector.ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], withinBound_zero _⟩
  currentEpochParticipation := fun _ => ⟨#[], withinBound_zero _⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, default⟩
  currentJustifiedCheckpoint := ⟨0, default⟩
  finalizedCheckpoint := ⟨0, default⟩
  inactivityScores := fun _ => ⟨#[], withinBound_zero _⟩
  currentSyncCommittee := fun h => absurd h (by decide)
  nextSyncCommittee := fun h => absurd h (by decide)
  latestExecutionPayloadHeader := fun h => absurd h (by decide)
  latestBlockHash := fun _ => default
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], withinBound_zero _⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], withinBound_zero _⟩
  pendingConsolidations := fun _ => ⟨#[], withinBound_zero _⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ =>
    RootedVector.ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := default, parentBlockRoot := default, blockHash := default
      prevRandao := default, feeRecipient := default, gasLimit := 0, builderIndex := 0
      slot := 0, value := 0, executionPayment := 0
      blobKzgCommitments := { data := #[], bound := withinBound_zero _ }
      executionRequestsRoot := default }
  payloadExpectedWithdrawals := fun _ => ⟨#[], withinBound_zero _⟩
  ptcWindow := fun _ => RootedVector.ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => absurd h (by decide)
  builderPqRegistrations := fun h => absurd h (by decide)
  attestingSets := fun _ => Vector.replicate 3 attestingSet
  coreEntryBalance := fun _ => 0

/-! ### Exposed forms of the sort and the zip

The kernel cannot read the bodies of `Array.zip` and `List.mergeSort` here.

So the proofs rewrite the reads that use them into exposed forms first. -/

/-- Insert into a sorted list, before the first larger element: Mathlib's `orderedInsert`. -/
def insertSorted (a : UInt64) : List UInt64 → List UInt64
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort by `insertSorted`: Mathlib's `insertionSort`. -/
def sortIndices (l : List UInt64) : List UInt64 :=
  l.foldr insertSorted []

/-- The members of an attesting set, sorted by insertion. -/
theorem members_eq_sortIndices {preset : Preset} (set : AttestingSet preset) :
    set.members = sortIndices (set.core.data.toList ++ set.orbit.data.toList) := by
  have insert : ∀ (a : UInt64) l, insertSorted a l = l.orderedInsert (· ≤ ·) a := by
    intro a l
    induction l with
    | nil => simp only [insertSorted, List.orderedInsert_nil]
    | cons b l ih => simp only [insertSorted, List.orderedInsert_cons, ih]
  have sorted : ∀ l, sortIndices l = l.insertionSort (· ≤ ·) := by
    intro l
    induction l with
    | nil => simp only [sortIndices, List.foldr_nil, List.insertionSort_nil]
    | cons a l ih =>
      simp only [sortIndices, List.foldr_cons, List.insertionSort_cons] at ih ⊢
      rw [insert, ih]
  rw [AttestingSet.members, Base.mergeSort_eq, sorted, List.mergeSort_eq_insertionSort]

/-- The marked sum reads the zip as `zipWith`, which the kernel can reduce. -/
theorem sumMarked_eq_zipWith (validators : Array Validator) (marked : Array Bool) :
    sumMarked validators marked = (Array.zipWith Prod.mk validators marked).foldl
      (fun sum (validator, mark) => if mark then sum + validator.effectiveBalance.toNat else sum)
        0 := by
  rw [sumMarked, Array.zip_eq_zipWith]

/-- The request that consolidates position `i` into position `i + 1`; position 8 is `T`. -/
def request (i : Nat) : ConsolidationRequest :=
  ⟨address, key i, key (i + 1)⟩

/-- The state after the eight requests, in one epoch. -/
def booked : Except TransitionError (BeaconState Preset.minimal .pq) :=
  (List.range 8).foldlM (fun s i => processConsolidationRequest Config.minimal s (by decide)
    (request i)) start

/-- At an epoch: `process_pending_consolidations`, then `process_effective_balance_updates`. -/
def passAt (s : BeaconState Preset.minimal .pq) (epoch : Nat) :
    Except TransitionError (BeaconState Preset.minimal .pq) := do
  let s ← processPendingConsolidations { s with slot := UInt64.ofNat (epoch * 8) } (by decide)
  processEffectiveBalanceUpdates s

/-- The booked state after the passes of `n` epochs from epoch 360. -/
def afterPasses (n : Nat) : Except TransitionError (BeaconState Preset.minimal .pq) := do
  (List.range n).foldlM (fun s k => passAt s (360 + k)) (← booked)

/-- The balances of the sources and `T`, in whole ETH. -/
def eth (s : BeaconState Preset.minimal .pq) : List Nat :=
  (s.balances.data.toList.take 9).map (·.toNat / 10 ^ 9)

/-- **The consolidation churn of the state is 256 ETH**, above `MIN_ACTIVATION_BALANCE`. -/
theorem churn_minimal :
    (getConsolidationChurnLimit Config.minimal start).toOption = some (ether 256) := by
  simp only [getConsolidationChurnLimit, getTotalActiveBalance, getTotalBalance,
    getActiveValidatorIndicesChecked, members_eq_sortIndices, sumMarked_eq_zipWith]
  decide +kernel

/-- **Each source books only its own 256 ETH.**

The eight requests take effect, and the sources exit at epochs 105 to 112, one epoch of churn each.

They are withdrawable from epoch 361 to 368, and the queue holds the eight consolidations in order.

The churn is used up at epoch 112, and no balance has moved. -/
theorem booked_minimal :
    (booked.map fun s => s.validators.data.toList.map (·.exitEpoch.toNat)).toOption =
      some ([105, 106, 107, 108, 109, 110, 111, 112] ++ [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1]) ∧
    (booked.map fun s => s.validators.data.toList.map (·.withdrawableEpoch.toNat)).toOption =
      some ([361, 362, 363, 364, 365, 366, 367, 368] ++ [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1]) ∧
    (booked.map fun s => s.validators.data.toList.map
        (·.effectiveBalance.toNat / 10 ^ 9)).toOption =
      some [256, 256, 256, 256, 256, 256, 256, 256, 2048, 2048, 2048] ∧
    (booked.map fun s => (s.pendingConsolidations (by decide)).data.toList.map
        (fun c => (c.sourceIndex.toNat, c.targetIndex.toNat))).toOption =
      some [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] ∧
    (booked.map fun s => ((s.consolidationBalanceToConsume (by decide)).toNat,
      (s.earliestConsolidationEpoch (by decide)).toNat)).toOption = some (0, 112) ∧
    (booked.map eth).toOption = some [256, 256, 256, 256, 256, 256, 256, 256, 2048] := by
  simp only [booked, processConsolidationRequest, queueConsolidation,
    computeConsolidationEpochAndUpdateChurn, getConsolidationChurnLimit, getTotalActiveBalance,
    getTotalBalance, getActiveValidatorIndicesChecked, members_eq_sortIndices,
    sumMarked_eq_zipWith, findValidatorByPubkey, Array.findFinIdx?_eq_pmap_findIdx?]
  decide +kernel

/-- **Each source moves its inflow and its own balance, and `T` receives the sum.**

Row `n` is the balances of `S1, …, S8, T` after the passes of epochs 360 to `359 + n`. -/
theorem passes_minimal :
    (List.range 9).map (fun n => ((afterPasses n).map eth).toOption) =
      [some [256, 256, 256, 256, 256, 256, 256, 256, 2048],
        some [0, 512, 256, 256, 256, 256, 256, 256, 2048],
        some [0, 0, 768, 256, 256, 256, 256, 256, 2048],
        some [0, 0, 0, 1024, 256, 256, 256, 256, 2048],
        some [0, 0, 0, 0, 1280, 256, 256, 256, 2048],
        some [0, 0, 0, 0, 0, 1536, 256, 256, 2048],
        some [0, 0, 0, 0, 0, 0, 1792, 256, 2048],
        some [0, 0, 0, 0, 0, 0, 0, 2048, 2048],
        some [0, 0, 0, 0, 0, 0, 0, 0, 4096]] := by
  simp only [afterPasses, passAt, booked, processConsolidationRequest, queueConsolidation,
    computeConsolidationEpochAndUpdateChurn, getConsolidationChurnLimit, getTotalActiveBalance,
    getTotalBalance, getActiveValidatorIndicesChecked, members_eq_sortIndices,
    sumMarked_eq_zipWith, findValidatorByPubkey, Array.findFinIdx?_eq_pmap_findIdx?]
  decide +kernel

/-- **The chain moves 9,216 ETH against the 2,048 ETH its sources book.**

The pass of `Sk` moves `Sk`'s balance before it, `256 · k` ETH. -/
theorem moved_booked_minimal :
    (List.range 8).map (fun k => ((afterPasses k).map fun s => (eth s)[k]!).toOption) =
      [some 256, some 512, some 768, some 1024, some 1280, some 1536, some 1792, some 2048] ∧
    256 + 512 + 768 + 1024 + 1280 + 1536 + 1792 + 2048 = 9216 ∧ 8 * 256 = 2048 := by
  simp only [afterPasses, passAt, booked, processConsolidationRequest, queueConsolidation,
    computeConsolidationEpochAndUpdateChurn, getConsolidationChurnLimit, getTotalActiveBalance,
    getTotalBalance, getActiveValidatorIndicesChecked, members_eq_sortIndices,
    sumMarked_eq_zipWith, findValidatorByPubkey, Array.findFinIdx?_eq_pmap_findIdx?]
  decide +kernel

end EthLib.Consensus.ConsolidationChain
