module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift

/-!
# The PQ pin's deep balance drift: the branch side and the bridge (pq-orbit-swarm task 350)

Past depth 4, `PinDeepBalanceDriftWithin` splits as it does within depth 4.

`PinDeepBranchDriftWithin` is the branch side: the drift and the counted branch's repricing.

They are bounded by the branches' own epoch ends at the base weights, and by the funded deposits.

`DeepBridgeFits` is the rest: the deep bridge and those ends fit the call's deep allowance.

It stays open, as `BridgeFits` does within depth 4.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- One part of a branch end's reserve past depth 4, read at the step that ends an epoch.

The window is cut at the epoch's fixed epoch, so each end's risers are those it fixes. -/
def stepDeepEndPart (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        part (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state) anc
          (min windowEnd (activityFixedEpoch before.state)))
      else 0
    else 0
  | _, _, .block .. => 0

/-- One part of the deep end reserve, summed over the epoch ends that a run crosses. -/
def runDeepEndPart (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) : {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => runDeepEndPart config anc windowEnd part pre +
      stepDeepEndPart config anc windowEnd part step

/-- Both branches' end reserves past depth 4, at the base weights.

Branch A weighs its kept rises `2` and its falls `4`, branch B `3` and `2`.

Branch B's falls weigh `5` more, for the repricing of its bookings after the split.

The window ends after the call's epoch, and each end's is cut at its fixed epoch. -/
def pinDeepBranchEnds (config : Config) (fin split pulled counted : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  2 * runDeepEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toPulled +
    4 * runDeepEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toPulled +
    3 * runDeepEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toCounted +
    (2 + 5) * runDeepEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toCounted

/-- The rise of the keys that a branch funds at ends past their fixed epochs, at depth `d`.

It is the deposit carry at the finalized state, and per such end the deposit churn.

Each of at most `MAX_PENDING_DEPOSITS_PER_EPOCH` funded keys adds the upward band per end.

`(3 + 6)` times it is `pinDepartedRise` and the carry term of `pinDeepAllowance`. -/
def pinDeepUnfixedRise (config : Config) (preset : Preset) (fin : BeaconState preset fork)
    (depth : ℕ) : ℕ :=
  pinDepositCarry fin +
    (config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand) *
      (depth - (preset.MAX_SEED_LOOKAHEAD.toNat + 1))

/-- Nine times the unfixed rise is the departed rise and the carry term of the deep allowance. -/
theorem nine_pinDeepUnfixedRise (config : Config) (fin : BeaconState preset fork) (depth : ℕ) :
    (3 + 6) * pinDeepUnfixedRise config preset fin depth =
      pinDepartedRise config preset depth + (3 + 6) * pinDepositCarry fin := by
  unfold pinDeepUnfixedRise pinDepartedRise
  ring

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The branches' drift past depth 4, up to `pinDeepLimit`, with the counted branch's repricing.

Take the calls and the branches of `PinDeepBalanceDriftWithin`, without the ledgers.

Take the counted branch's bookings after the split outside the cohort, at their booked prices.

The drift and five times their repricing are at most four amounts.

They are the call's turnover, the deep branch ends, five times the uplift, and the unfixed rise. -/
def PinDeepBranchDriftWithin (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    ∀ (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    4 < pinDepth pulled fin → pinDepth pulled fin ≤ pinDeepLimit preset →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (postB : Finset ValidatorIndex) (bookedB : ValidatorIndex → ℕ),
    (∀ v ∈ postB, PinRunDeparted config checks pq split counted v) →
    (∀ v ∈ postB, pinCohortMember pulled fin v.toNat = false) →
    PinPostBooked config checks toCounted postB bookedB →
    3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
        3 * stake (fun v => balanceAt pulled v.toNat) voters +
        2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        coreTurnoverAt (pinPrice split pulled fin) pulled pq +
        5 * (stake (pinPrice split pulled fin) postB - stake bookedB postB) ≤
      2 * stake (fun v => balanceAt counted v.toNat)
          (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
        3 * stake (pinPrice split pulled fin) voters +
        pinTurnover pulled pq +
        (pinDeepBranchEnds config fin split pulled counted toPulled toCounted +
          5 * pinUplift split pulled fin +
          5 * pinDeepUnfixedRise config preset fin (pinDepth pulled fin))

/-- An assumption on the run from PQ past depth 4: the deep bridge fits in the deep allowance.

Take the calls and the branches of `PinDeepBalanceDriftWithin`, with the runs of both branches.

The bridge `pinDeepLedgerBridge` moves the two ledgers to the prices of the split.

Each branch's drift is charged at its own epoch ends at the base weights, `pinDeepBranchEnds`.

The uplift is charged at `5`, and the funded deposits at `pinDeepUnfixedRise`, at `5`.

Their sum is at most the call's deep allowance, `pinDeepAllowance`.

It is open: the end reserves read the branches' states, which the call does not see. -/
def DeepBridgeFits (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    ∀ (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    4 < pinDepth pulled fin → pinDepth pulled fin ≤ pinDeepLimit preset →
    (∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA →
    PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB →
    pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
        (departedA ∪ slashedA) (departedB ∪ slashedB) +
      ((pinDeepBranchEnds config fin split pulled counted toPulled toCounted +
        5 * pinUplift split pulled fin +
        5 * pinDeepUnfixedRise config preset fin (pinDepth pulled fin) : ℕ) : ℤ) ≤
    ((pinDeepAllowance config pulled anc fin : ℕ) : ℤ)

/-- From PQ past depth 4, the branches' drift and the fit of the deep bridge give the deep drift.

The bookings that `PinDeepBalanceDriftWithin` takes are departures of the counted branch. -/
theorem pinDeepBalanceDriftWithin_of_bridgeFits {g : ForkedBeaconState preset} {last : ℕ}
    (branches : PinDeepBranchDriftWithin (e := e) g last)
    (fits : DeepBridgeFits (e := e) g last) :
    PinDeepBalanceDriftWithin (e := e) g last := by
  intro pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach toFin fromFin ⟨toPulled⟩
    toCounted finalized later near deep guarded voters voting cleanA cleanB updatesA updatesB
    departedA slashedA departedB slashedB tieA tieB creditsA creditsB postB bookedB postSub
    outside booked
  have departing : ∀ v ∈ postB, PinRunDeparted config checks pq split counted v :=
    fun v member => creditsB.2.1 v (postSub member)
  have drift := branches pq u caller n node pulled anc fin target time headOk pulledOk targetOk
    ancOk finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin
    toPulled toCounted finalized later near deep guarded voters voting cleanA cleanB postB bookedB
    departing outside booked
  have fit := fits pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk
    finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin toPulled
    toCounted finalized later near deep guarded cleanA cleanB updatesA updatesB departedA slashedA
    departedB slashedB tieA tieB creditsA creditsB
  push_cast at drift fit ⊢
  omega

end Execution

end EthLib.Consensus.Models.Network
