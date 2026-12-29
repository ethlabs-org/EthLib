module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq

/-!
# The balance drift of the PQ pin and the fit of the ledger bridge

From PQ within depth 4 the pin reserve holds the call's allowance, `pinCallAllowance`.

It charges what balances can move after the finalized state, `pinMoveCharge`.

`Run.pinEndReserve` weighs the pin-only end reserve at each epoch end that a branch crosses.

`pinUplift` is the price of the pin's cohort above its effective balance at the split.

`BridgeFits` assumes that the ledger bridge and these branch amounts fit in the call's allowance.

With `PinBranchDriftWithin` it is a sufficient certificate for `PinBalanceDriftWithin`.

Nothing here proves either from a run; `PinMoveDrift.lean` proves the drift without them.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

-- `lastEpoch` keeps its name so that existing callers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- The weighted pin-only end reserve at the input of a slot step that ends an epoch.

The window ends at `windowEnd`.

Branch A weighs it `2 * G + 4 * L`, branch B `3 * G + 2 * L`.

These are the drift's weights; the bridge's extra weights stay in the call's allowance only.

`lastEpoch` is unused: it keeps the signature that `pinBranchEnds` reads.

A step that ends no epoch, or that starts at another fork, adds `0`. -/
def _root_.EthLib.Consensus.Step.pinEndReserve (config : Config)
    (finalizedState : BeaconState preset fork) (onA : Bool) (lastEpoch : ℕ) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        let parts := pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state)
          finalizedState windowEnd
        if onA then 2 * parts.gain + 4 * parts.loss else 3 * parts.gain + 2 * parts.loss
      else 0
    else 0
  | _, _, .block (fork := _fork) .. => 0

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

/-- The uplift charge on the branch side: five times the cohort's uplift, the drift's weight.

The call's allowance charges the cohort at its joint coefficient, `pinCohortCoeff`.

The excess over `5` is the bridge's budget for the cohort.

The partial-due keys add nothing here: the end weights pay their rises in the branches' drift.

The call side no longer charges them either: the bridge charges them at most their positive falls.

`PinDueBridge.lean` proves that allocation within depth 4. -/
def pinUpliftCharge (split pulled fin : BeaconState preset fork) : ℕ :=
  5 * pinUplift split pulled fin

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

Each branch's drift is charged at its own epoch ends, `Run.pinEndReserve`, at the drift's weights.

The cohort's uplift is charged five times, the drift's weight.

Their sum is at most the call's allowance, `pinCallAllowance`.

The allowance's extra end weights and the cohort's joint coefficient above `5` are the bridge's. -/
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
    ∀ updatesA updatesB : List (BeaconState preset fork),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB +
      ((pinBranchEnds config fin split pulled counted toPulled toCounted +
        pinUpliftCharge split pulled fin : ℕ) : ℤ) ≤
    ((pinCallAllowance config pulled anc fin : ℕ) : ℤ)

/-- The branches' drift from PQ within depth 4, as a condition.

From Izar, an existing validator keeps its stored maximum.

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
          pinUpliftCharge split pulled fin)

/-- From PQ, the branches' drift and the fit of the bridge give the balance drift of the pin.

The branches' quorum reserves at their epoch ends and the uplift meet in the call's allowance. -/
theorem pinBalanceDriftWithin_of_bridgeFits {g : ForkedBeaconState preset} {last : ℕ}
    (branches : PinBranchDriftWithin (e := e) g last) (fits : BridgeFits (e := e) g last) :
    PinBalanceDriftWithin (e := e) g last := by
  intro pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach toFin fromFin toPulled
    toCounted finalized later near shallow voters voting updatesA updatesB
    tieA tieB
  obtain ⟨runA⟩ := toPulled
  obtain ⟨runB⟩ := toCounted
  have drift := branches pq u caller n node pulled anc fin target time headOk pulledOk targetOk
    ancOk finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin
    runA runB finalized later near shallow voters voting
  have fit := fits pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk
    finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin runA
    runB finalized later near shallow updatesA updatesB tieA tieB
  push_cast at drift fit ⊢
  omega

end Execution

end EthLib.Consensus.Models.Network
