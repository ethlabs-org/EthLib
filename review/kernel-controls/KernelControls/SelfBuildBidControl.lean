import PqRing.EnterCoreControl
import EthLib.Consensus.Transition.Payload

/-!
# Control: the kernel checks the empty signature of a PQ self-built bid cheaply

Control for pq-orbit-swarm task 469.

A PQ self-built bid carries a leanXMSS signature of 2,264 zero bytes.

`SignedExecutionPayloadBid.signatureEmpty` compares it with zero bytes through their lists.

With Lean core's `==` on vectors, the kernel took over 8 GiB for that comparison.

- `selfBuilt_signatureEmpty`: the self-built bid of `EnterCoreControl` passes, by `decide +kernel`.
- `signed_not_empty`: a bid whose last signature byte is 1 does not.
-/

namespace EthLib.Consensus.SelfBuildBidControl

/-- A self-built bid at PQ, with the signature of zero bytes. -/
def selfBuilt : SignedExecutionPayloadBid Preset.minimal .pq :=
  ⟨Ring.EnterCoreControl.anyBid, fun h => absurd h (by decide), fun _ => Vector.replicate _ 0⟩

/-- The same bid, with the last byte of its signature 1. -/
def signed : SignedExecutionPayloadBid Preset.minimal .pq :=
  ⟨Ring.EnterCoreControl.anyBid, fun h => absurd h (by decide),
    fun _ => (Vector.replicate _ 0).set 2263 1⟩

theorem selfBuilt_signatureEmpty : selfBuilt.signatureEmpty = true := by decide +kernel

theorem signed_not_empty : signed.signatureEmpty = false := by decide +kernel

end EthLib.Consensus.SelfBuildBidControl
