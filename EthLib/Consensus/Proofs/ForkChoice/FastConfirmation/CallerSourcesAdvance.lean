module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldHeadAdvance
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage

/-!
# Proofs: from PQ the caller's shuffling sources advance through each near window

`NearWindowCounts` asks that the caller's shuffling sources advance through the window of each near
honest receiver.

Each slot of that window is before the receiver's current slot. So its epoch is at most the
receiver's store epoch, which is within the horizon. The caller's store is honest and held at a time
up to the limit, so `HeldHeadAdvanceInputs.shufflingSourcesAdvance` gives the advance.
-/

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **From PQ the caller's shuffling sources advance through each near receiver's window.**

It holds for every parent, call and head of the caller. The held honest states must advance
through the epochs up to the horizon, and the honest store epochs must stay within it. -/
public theorem HeldHeadAdvanceInputs.nearWindowCounts {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : ℕ} {horizon : Epoch} {limit : ℕ}
    (inputs : HeldHeadAdvanceInputs (e := e) start step budget epochs lastEpoch horizon limit)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    {u : ValidatorIndex} (caller : u ∈ J) (parentRoot : Root) (parent : BeaconBlock preset fork)
    (n : ℕ) (callerHead : Root) :
    NearWindowCounts (e := e) parentRoot parent u n callerHead limit := by
  intro w hw k _ current _ last epoch low high _ _ _ currentOk epochOk _ _ lastOk pq
  refine inputs.shufflingSourcesAdvance forkWindow pq caller (low.trans high) ?_
  -- The window ends before the receiver's current slot, whose epoch is in the horizon.
  refine UInt64.le_trans ?_ (bounded w hw k epoch high epochOk)
  rw [Store.getCurrentStoreEpoch_eq currentOk epochOk, UInt64.le_iff_toNat_le]
  apply epoch_le_of_slot_le
  have := (subChecked_ok_iff.mp lastOk).2
  omega

end EthLib.Consensus.Models.Network
