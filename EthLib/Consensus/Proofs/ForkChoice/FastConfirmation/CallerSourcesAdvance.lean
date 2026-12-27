module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldHeadAdvance
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage

/-!
# Proofs: from PQ the caller's shuffling sources advance through each near window

`HeldHeadAdvanceInputs.nearWindowCounts` proves `NearWindowCounts` from the held-head advance.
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

It holds for every parent, call and head of the caller, within the store epochs' horizon. -/
public theorem HeldHeadAdvanceInputs.nearWindowCounts {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : ℕ} {horizon : Epoch} {limit : ℕ}
    -- The inputs to advance a held honest state through the horizon hold.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The next consensus fork, if any, starts after the horizon.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The caller `u` is honest, and the parent root and the parent block are arbitrary.
    {u : ValidatorIndex} (caller : u ∈ J) (parentRoot : Root) (parent : BeaconBlock preset fork)
    -- The call `n` and the head of the caller are arbitrary too.
    (n : ℕ) (callerHead : Root) :
    -- The caller's shuffling sources advance through each near receiver's window, up to the limit.
    NearWindowCounts (e := e) parentRoot parent u n callerHead limit := by
  intro w hw k _ current _ last epoch low high _ _ _ currentOk epochOk _ _ lastOk pq
  -- The caller's store is honest and held at the call, a time up to the limit.
  refine inputs.shufflingSourcesAdvance setting forkWindow pq caller (low.trans high) ?_
  -- The window ends before the receiver's current slot, whose epoch is in the horizon.
  refine UInt64.le_trans ?_ (bounded w hw k epoch high epochOk)
  rw [Store.getCurrentStoreEpoch_eq currentOk epochOk, UInt64.le_iff_toNat_le]
  apply epoch_le_of_slot_le
  have := (subChecked_ok_iff.mp lastOk).2
  omega

end EthLib.Consensus.Models.Network
