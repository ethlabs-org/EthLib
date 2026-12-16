module

public import EthLib.Consensus.Proofs.DirectSafety.BalanceSources

/-!
# Proofs: a pass of the pending consolidations moves at most each entry's cap

pq-orbit-swarm task 495, part 2, option (a′) of the consolidation ruling.

A pass moves `min(balance, effective balance)` from each source it reads.

So it moves at most each entry's cap, whatever the source booked when it requested.

Its credits and debits are each at most the entries it reads, times a cap on their sources.

The cap holds at the pass, so a source that a chain has raised counts at its raised balance.

How many entries a run reads is a separate bound.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset}

/-- **What a pass of the pending consolidations consumes is at most each read entry's cap.**

`cap i` bounds the effective balance of position `i` at the pass's input.

The read entries are those the pass removes from the front of the queue. -/
theorem consumedConsolidations_le_caps {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (cap : Nat → Nat)
    (capped : ∀ i v, s.validators.data[i]? = some v → v.effectiveBalance.toNat ≤ cap i) :
    consumedConsolidations s t electra ≤
      (((s.pendingConsolidations electra).data.toList.take
        ((s.pendingConsolidations electra).data.size -
          (t.pendingConsolidations electra).data.size)).map
            fun c => cap c.sourceIndex.toNat).sum := by
  unfold consumedConsolidations
  refine List.sum_le_sum fun c _ => ?_
  split
  · exact Nat.zero_le _
  · rename_i v found
    split
    · exact Nat.zero_le _
    · exact capped _ v found

/-- **A pass of the pending consolidations credits and debits at most its entries times a cap.**

`cap` bounds every effective balance at the pass's input, such as `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The entries are those the pass removes from the queue. -/
theorem consolidationPass_le_entries_cap {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (ok : processPendingConsolidations s electra = .ok t)
    (cap : Nat) (capped : ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ cap) :
    balanceCredits s t ≤ ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap ∧
      balanceDebits s t ≤ ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap := by
  obtain ⟨credits, debits⟩ := consolidation_transfer_bound s t electra ok
  have caps := consumedConsolidations_le_caps s t electra (fun _ => cap) fun i v found =>
    capped v (Array.mem_of_getElem? found)
  have sum : (((s.pendingConsolidations electra).data.toList.take
      ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size)).map fun _ => cap).sum ≤
      ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap := by
    simp only [List.map_const', List.sum_replicate, List.length_take]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  exact ⟨by omega, by omega⟩

end EthLib.Consensus.DirectSafety
