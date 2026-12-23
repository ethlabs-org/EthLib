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

With `PinBranchDriftWithin` it is a sufficient certificate for `PinBalanceDriftWithin`.

Nothing here proves either from a run; `PinJointInflow.lean` proves the drift without them.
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

`lastEpoch` is unused: it keeps the signature that `Step.pinEndExtras` reads.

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
  | _, _, .block .. => 0

/-- The extra end weights that `Step.pinEndReserve` charged before pq-orbit-swarm task 349.

`n` counts the branch's core updates at or after this end: `lastEpoch - 1` less the end's epoch.

Branch A charged `n * F`, branch B `(2 * n - 1) * F`, plus `3 * R` when an update follows.

The call's allowance charges them too, so `BridgeFitsJoint` counted them on both sides. -/
def _root_.EthLib.Consensus.Step.pinEndExtras (config : Config)
    (finalizedState : BeaconState preset fork) (onA : Bool) (lastEpoch : ℕ) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        let parts := pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state)
          finalizedState windowEnd
        let n := lastEpoch - 1 - (getCurrentEpoch before.state).toNat
        if onA then n * parts.falls
        else (2 * n - 1) * parts.falls + (if 1 ≤ n then 3 * parts.keptRise else 0)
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

/-- The extra end weights of each epoch that a branch's run ends, as `Step.pinEndExtras` charges. -/
def _root_.EthLib.Consensus.Run.pinEndExtras (config : Config)
    (finalizedState : BeaconState preset fork) (onA : Bool) (lastEpoch : ℕ) (windowEnd : Epoch) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.pinEndExtras config finalizedState onA lastEpoch windowEnd +
      step.pinEndExtras config finalizedState onA lastEpoch windowEnd

/-- The price of the pin's cohort above its effective balance at the split. -/
def pinUplift (split pulled finalizedState : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinCohortMember pulled finalizedState i,
    (pinPrice split pulled finalizedState (UInt64.ofNat i) - balanceAt split i)

/-- The price above the split balance of the keys with a partial due, outside the cohort.

The branch side no longer charges it: the end weights pay these keys' rises in the branches' drift.

`pinDueUplift_le_pinDueCaps` compares it with the caps. -/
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

No bound reads it: the branches' ends charge the due keys' rises to their kept rises. -/
def pinDueRise (split pulled counted finalizedState : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  ∑ i ∈ Finset.range pulled.validators.data.size with pinDueMember pulled finalizedState i,
    max (toPulled.peakAbove i (balanceAt split i)) (toCounted.peakAbove i (balanceAt split i))

/-- The uplift charge on the branch side: five times the cohort's uplift, the drift's weight.

The call's allowance charges the cohort at its joint coefficient, `pinCohortCoeff`.

The excess over `5` is the bridge's budget for the cohort.

The partial-due keys add nothing here: the end weights pay their rises in the branches' drift.

The call side no longer charges them either: the bridge charges them at most their positive falls.

`PinDueBridge.lean` proves that allocation within depth 4. -/
def pinUpliftCharge (split pulled fin : BeaconState preset fork) : ℕ :=
  5 * pinUplift split pulled fin

/-- The partial-due keys' uplift is at most their caps: a cap less a balance is at most the cap. -/
theorem pinDueUplift_le_pinDueCaps (split pulled fin : BeaconState preset fork) :
    pinDueUplift split pulled fin ≤ pinDueCaps pulled fin :=
  Finset.sum_le_sum fun _ _ => Nat.sub_le _ _

/-- The partial-due keys' uplift at the call's reach is at most their caps at the same reach. -/
theorem pinDueCharge_le_call (config : Config) (split pulled fin : BeaconState preset fork) :
    pinDueCoeff (pinDepth pulled fin) *
        min (pinDueUplift split pulled fin) (pinDueCallReach config pulled fin) ≤
      pinDueCoeff (pinDepth pulled fin) *
        min (pinDueCaps pulled fin) (pinDueCallReach config pulled fin) :=
  Nat.mul_le_mul_left _ (min_le_min_right _ (pinDueUplift_le_pinDueCaps split pulled fin))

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

/-- Both branches' extra end weights, which `pinBranchEnds` charged before task 349. -/
def pinBranchExtras (config : Config) (fin split pulled counted : BeaconState preset fork)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) : ℕ :=
  toPulled.pinEndExtras config fin true (getCurrentEpoch pulled).toNat
      (getCurrentEpoch pulled + 1) +
    toCounted.pinEndExtras config fin false (getCurrentEpoch counted).toNat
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
        pinUpliftCharge split pulled fin : ℕ) : ℤ) ≤
    ((pinCallAllowance config pulled anc fin : ℕ) : ℤ)

/-- `BridgeFits` as stated before pq-orbit-swarm task 349, kept to compare the two.

Its branch side also charged the bridge's extra end weights and the cohort at its joint coefficient.

The call's allowance charges both, so they counted on both sides.

`BridgeFits.of_joint` proves that it implies `BridgeFits`. -/
def BridgeFitsJoint (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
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
        pinBranchExtras config fin split pulled counted toPulled toCounted +
        pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) ≤
    ((pinCallAllowance config pulled anc fin : ℕ) : ℤ)

/-- The branches' drift from PQ within depth 4, as a condition.

It has no charge for a drop to a lowered maximum, so a run from Izar need not satisfy it.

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
          pinUpliftCharge split pulled fin)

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

/-- The statement of `BridgeFits` before pq-orbit-swarm task 349 implies the current one.

The dropped terms, the extra end weights and the cohort's coefficient above `5`, are nonnegative. -/
theorem BridgeFits.of_joint {g : ForkedBeaconState preset} {last : ℕ}
    (joint : BridgeFitsJoint (e := e) g last) : BridgeFits (e := e) g last := by
  intro pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach toFin fromFin toPulled
    toCounted finalized later near shallow cleanA cleanB updatesA updatesB departedA slashedA
    departedB slashedB tieA tieB creditsA creditsB
  have fit := joint pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk
    finHeld finAnchor w receiver k root base counted split timeK held reach toFin fromFin toPulled
    toCounted finalized later near shallow cleanA cleanB updatesA updatesB departedA slashedA
    departedB slashedB tieA tieB creditsA creditsB
  have coeff := five_le_pinCohortCoeff (pinDepth pulled fin)
  have uplift : 5 * pinUplift split pulled fin ≤
      pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin :=
    Nat.mul_le_mul_right _ coeff
  unfold pinUpliftCharge
  push_cast at fit ⊢
  omega

end Execution

end EthLib.Consensus.Models.Network
