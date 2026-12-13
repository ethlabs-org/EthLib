module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq

/-!
# The balance drift of the PQ pin and the fit of the ledger bridge

From PQ within depth 4 the pin reserve holds the call's allowance, `pinCallAllowance`.

It is one quorum reserve of the call for each epoch end that the two branches cross.

The drift that each branch makes is bounded at its own epoch ends instead.

`Run.pinEndReserve` weighs the pin-only end reserve at each epoch end that a branch crosses.

`pinUplift` is the price of the pin's cohort above its effective balance at the split.

`BridgeFits` assumes that the ledger bridge and these branch amounts fit in the call's allowance.

Within depth 4 the run gives `PinBranchDriftWithin` (`pinBranchDriftWithin_of_run`).

So `BridgeFits` is a sufficient certificate for `PinBalanceDriftWithin`; whether it holds is open.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The weighted pin-only end reserve at the input of a slot step that ends an epoch.

The step is on a branch whose last state is in epoch `lastEpoch`.

The window ends at `windowEnd`.

`n` counts the branch's core updates at or after this end: `lastEpoch - 1` less the end's epoch.

Branch A weighs it `2 * G + 4 * L + n * F`.

Branch B weighs it `3 * G + 2 * L + (2 * n - 1) * F`, plus `3 * R` when an update follows.

A step that ends no epoch, or that starts at another fork, adds `0`. -/
def _root_.EthLib.Consensus.Step.pinEndReserve (config : Config)
    (finalizedState : BeaconState preset fork) (onA : Bool) (lastEpoch : ℕ) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        let parts := pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state)
          finalizedState windowEnd
        let n := lastEpoch - 1 - (getCurrentEpoch before.state).toNat
        if onA then 2 * parts.gain + 4 * parts.loss + n * parts.falls
        else 3 * parts.gain + 2 * parts.loss + (2 * n - 1) * parts.falls +
          (if 1 ≤ n then 3 * parts.keptRise else 0)
      else 0
    else 0
  | _, _, .block .. => 0

/-- The weighted pin-only end reserves of each epoch that a branch's run ends. -/
def _root_.EthLib.Consensus.Run.pinEndReserve (config : Config)
    (finalizedState : BeaconState preset fork) (onA : Bool) (lastEpoch : ℕ) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.pinEndReserve config finalizedState onA lastEpoch windowEnd +
      step.pinEndReserve config finalizedState onA lastEpoch windowEnd

/-- The price of the pin's cohort above its effective balance at the split. -/
def pinUplift (split pulled finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinCohortMember pulled finalizedState i,
    (pinPrice split pulled finalizedState (UInt64.ofNat i) - balanceAt split i)

/-- The price above the split balance of the keys with a partial due, outside the cohort.

On the right side of `PinBranchDriftWithin` its `pinDueCoeff` multiple is slack.

On the left side of `BridgeFits` it is a conservative obligation, which stays in the allowance. -/
def pinDueUplift (split pulled finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinDueMember pulled finalizedState i,
    (PinTerms.capAt ⟨fork, pulled⟩ i - balanceAt split i)

/-- The largest effective balance of key `i` over a run's states, less `base`, truncated.

The run's first state counts, so a run with no steps gives the first state's excess. -/
def _root_.EthLib.Consensus.Run.peakAbove {x : ForkedBeaconState preset} (i base : ℕ) :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => balanceAt x.state i - base
  | y, .snoc pre _ => max (pre.peakAbove i base) (balanceAt y.state i - base)

/-- The due keys' largest rise above the split balance on either branch, summed per key.

`pinBranchDriftWithin_of_run` does not read it: it charges the due keys' rises to the kept rises. -/
def pinDueRise (split pulled counted finalizedState : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinDueMember pulled finalizedState i,
    max (toPulled.peakAbove i (balanceAt split i)) (toCounted.peakAbove i (balanceAt split i))

/-- The pin-only end reserve's reward rise at a slot step that ends an epoch, else `0`. -/
def _root_.EthLib.Consensus.Step.pinEndRewardRise (config : Config)
    (finalizedState : BeaconState preset fork) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state)
          finalizedState windowEnd).rewardRise
      else 0
    else 0
  | _, _, .block .. => 0

/-- The reward rises of the pin-only end reserves at each epoch end that a run crosses. -/
def _root_.EthLib.Consensus.Run.pinEndRewardRise (config : Config)
    (finalizedState : BeaconState preset fork) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.pinEndRewardRise config finalizedState windowEnd +
      step.pinEndRewardRise config finalizedState windowEnd

/-- The branches' reach for the partial-due keys.

It is `pinDueCallReach` with each branch end's own reward rise in place of the call's. -/
def pinDueBranchReach (config : Config) (fin split pulled counted : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  pinDueReachOf (pinDepositCarry fin) config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
    (2 * pinDepth pulled fin - 3)
    (toPulled.pinEndRewardRise config fin (getCurrentEpoch pulled + 1) +
      toCounted.pinEndRewardRise config fin (getCurrentEpoch pulled + 1))
    (pinDueLanded pulled fin)

/-- The uplift charge of the two classes at the call's depth.

The partial-due keys count at the smaller of their uplift and their reach. -/
def pinUpliftCharge (config : Config) (fin split pulled counted : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin +
    pinDueCoeff (pinDepth pulled fin) *
      min (pinDueUplift split pulled fin)
        (pinDueBranchReach config fin split pulled counted toPulled toCounted)

/-- An empty exposure envelope and no due partials give zero bridge and separator charges. -/
theorem pinBridgeTerms_of_no_exposure {state finalizedState : BeaconState preset fork}
    (none : pinPartialsDue state finalizedState = [])
    (empty : pinBridgeEnvelope state finalizedState = ∅) :
    pinBridgeBound state finalizedState = 0 ∧ pinSeparatorTerm state finalizedState = 0 := by
  simp [pinBridgeBound, pinSeparatorTerm, none, empty]

/-- Both branches' weighted end reserves, with the window ending after the call's epoch. -/
def pinBranchEnds (config : Config) (fin split pulled counted : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  toPulled.pinEndReserve config fin true (getCurrentEpoch pulled).toNat
      (getCurrentEpoch pulled + 1) +
    toCounted.pinEndReserve config fin false (getCurrentEpoch counted).toNat
      (getCurrentEpoch pulled + 1)

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption on the run from PQ: the ledger bridge fits in the call's allowance.

Take the calls and the branches that `PinBalanceDriftWithin` takes, with the runs of both branches.

The bridge `pinLedgerBridge` moves the two ledgers to the prices of the split.

Each branch's drift is charged at its own epoch ends, `Run.pinEndReserve`.

The uplift of the cohort and of the partial-due keys is charged at its joint coefficients.

Their sum is at most the call's allowance, `pinCallAllowance`. -/
def BridgeFits (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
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
    pinDepth pulled fin ≤ 4 →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinCreditsClassified pq split pulled updatesA departedA slashedA →
    PinCreditsClassified pq split counted updatesB departedB slashedB →
    pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
        (departedA ∪ slashedA) (departedB ∪ slashedB) +
      ((pinBranchEnds config fin split pulled counted toPulled toCounted +
        pinUpliftCharge config fin split pulled counted toPulled toCounted : ℕ) : ℤ) ≤
    ((pinCallAllowance config pulled anc fin : ℕ) : ℤ)

/-- The branches' drift from PQ; within depth 4 `pinBranchDriftWithin_of_run` proves it.

Take the calls and the branches of `BridgeFits`, without the ledgers.

The drift of `PinBalanceDriftWithin` without the bridge is at most three amounts.

They are the call's turnover, the branches' weighted end reserves, and the uplift charge. -/
def PinBranchDriftWithin (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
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
    pinDepth pulled fin ≤ 4 →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
        3 * stake (fun v => balanceAt pulled v.toNat) voters +
        2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        coreTurnoverAt (pinPrice split pulled fin) pulled pq ≤
      2 * stake (fun v => balanceAt counted v.toNat)
          (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
        3 * stake (pinPrice split pulled fin) voters +
        pinTurnover pulled pq +
        (pinBranchEnds config fin split pulled counted toPulled toCounted +
          pinUpliftCharge config fin split pulled counted toPulled toCounted)

/-- From PQ, the branches' drift and the fit of the bridge give the balance drift of the pin.

The branches' quorum reserves at their epoch ends and the uplift meet in the call's allowance. -/
theorem pinBalanceDriftWithin_of_bridgeFits {g : ForkedBeaconState preset} {last : ℕ}
    (branches : PinBranchDriftWithin (e := e) g last) (fits : BridgeFits (e := e) g last) :
    PinBalanceDriftWithin (e := e) g last := by
  intro pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach toFin fromFin toPulled
    toCounted finalized later near shallow voters voting cleanA cleanB updatesA updatesB
    departedA slashedA departedB slashedB tieA tieB creditsA creditsB
  obtain ⟨runA⟩ := toPulled
  obtain ⟨runB⟩ := toCounted
  have drift := branches pq u caller n node pulled anc fin target time headOk pulledOk targetOk
    ancOk finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin
    runA runB finalized later near shallow cleanA cleanB voters voting
  have fit := fits pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk
    finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin runA
    runB finalized later near shallow cleanA cleanB updatesA updatesB departedA slashedA
    departedB slashedB tieA tieB creditsA creditsB
  push_cast at drift fit ⊢
  omega

end Execution

end EthLib.Consensus.Models.Network
