module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq

/-!
# The balance drift of the PQ pin and the fit of the ledger bridge

From PQ within depth 4 the pin reserve holds the call's allowance, `pinCallAllowance`.

It is one quorum reserve of the call for each epoch end that the two branches cross.

The drift that each branch makes is bounded at its own epoch ends instead.

`Run.pinEndReserve` is the quorum reserve at the last state of each epoch that a branch ends.

`pinUplift` is the price of the pin's cohort above its effective balance at the split.

`BridgeFits` assumes that the ledger bridge and these branch amounts fit in the call's allowance.

Both premises are definitions; whether the allowance suffices is open (pq-orbit-swarm task 324).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The quorum reserve at the input of a slot step that ends an epoch, at a finalized state.

A step that ends no epoch, or that starts at another fork, adds `0`. -/
def _root_.EthLib.Consensus.Step.pinEndReserve (config : Config)
    (finalizedState : BeaconState preset fork) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        quorumReserve config (cast (congrArg (BeaconState preset) same) before.state)
          finalizedState
      else 0
    else 0
  | _, _, .block .. => 0

/-- The quorum reserves at the last state of each epoch that a run ends, at a finalized state. -/
def _root_.EthLib.Consensus.Run.pinEndReserve (config : Config)
    (finalizedState : BeaconState preset fork) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.pinEndReserve config finalizedState +
      step.pinEndReserve config finalizedState

/-- The price of the pin's cohort above its effective balance at the split. -/
def pinUplift (split pulled finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinCohortMember pulled finalizedState i,
    (pinPrice split pulled finalizedState (UInt64.ofNat i) - balanceAt split i)

/-! ## The constant bounds on mainnet

An ETH is `10 ^ 9` Gwei. -/

/-- On mainnet the bridge's unit is 15,872 ETH: eight partial withdrawals of 1,984 ETH. -/
theorem pinBridgeUnit_mainnet : pinBridgeUnit Preset.mainnet = 15872 * 10 ^ 9 := by
  decide

/-- On mainnet at depth 4 the bridge bound is 47,616 ETH and the separator term 95,232 ETH. -/
theorem pinBridgeBound_mainnet_four :
    pinBridgeBound Preset.mainnet 4 = 47616 * 10 ^ 9 ∧
      pinSeparatorTerm Preset.mainnet 4 = 95232 * 10 ^ 9 := by
  decide

/-- At depth 2 neither branch's ledger has an update, and both constant bounds are `0`. -/
theorem pinBridgeBound_two (preset : Preset) :
    pinBridgeBound preset 2 = 0 ∧ pinSeparatorTerm preset 2 = 0 := by
  simp [pinBridgeBound, pinSeparatorTerm]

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

The cohort's price above its split balance is charged six times.

Their sum is at most the call's allowance, one quorum reserve per epoch end. -/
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
      ((toPulled.pinEndReserve config fin + toCounted.pinEndReserve config fin +
        6 * pinUplift split pulled fin : ℕ) : ℤ) ≤
    ((pinCallAllowance config pulled anc fin : ℕ) : ℤ)

/-- An assumption on the run from PQ, the branches' drift; whether run facts give it is open.

Take the calls and the branches of `BridgeFits`, without the ledgers.

The drift of `PinBalanceDriftWithin` without the bridge is at most three amounts.

They are the call's turnover, the branches' quorum reserves at their epoch ends, and the uplift. -/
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
        (toPulled.pinEndReserve config fin + toCounted.pinEndReserve config fin +
          6 * pinUplift split pulled fin)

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
