module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
-- The proofs use the private number of builders after the upgrades of a slot.
import all EthLib.Consensus.Proofs.Transition.PaymentFactsRun

/-!
# Proofs: the room of the builder payments along a chain

From Gloas, slots keep the facts on the payments and the number of builders.

A block keeps those facts, and adds at most one builder for each builder deposit that it may hold.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {most : Nat}

/-- From Gloas, the facts on the payments hold, and the builders number at most `most`. -/
structure PaymentsWithin (most : Nat) (forked : ForkedBeaconState preset) : Prop where
  /-- The state is at Gloas or later. -/
  gloas : .glamsterdam ≤ forked.fork
  /-- The balance of each builder covers what it owes, and each queued payment has an amount. -/
  facts : PaymentFacts forked.state gloas
  /-- The builders are at most the bound. -/
  builders : (forked.state.builders gloas).data.size ≤ most

/-- One slot keeps the room of the payments, with its upgrades. -/
theorem PaymentsWithin.advanceSlotAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : PaymentsWithin most forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after) :
    PaymentsWithin most after := by
  have late := Nat.le_trans holds.gloas (ChainStep.slot computed).fork_le
  have facts := ForkedPaymentFacts.advanceSlotAcross positive (fun _ => holds.facts) computed late
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  refine ⟨late, facts, ?_⟩
  rw [processUpgrades_builders_size (forked := ⟨forked.fork, advanced⟩) upgraded holds.gloas late,
    advanceSlot_builders holds.gloas advancedOk]
  exact holds.builders

/-- A block keeps the room of the payments, with room for the builder deposits of one payload. -/
theorem PaymentsWithin.processBlock (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The room holds before the block.
    (holds : PaymentsWithin most ⟨fork, state⟩)
    -- The registry of validators holds at most `2^40` entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The bound on the builders, raised by one payload, is at most `2^40`.
    (buildersFit : most + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The block succeeds.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- The room holds after it, with the bound raised by one payload.
    PaymentsWithin (most + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)
      ⟨fork, after⟩ := by
  have grown : (after.builders holds.gloas).data.size ≤
      most + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
    ((processBlock_lists holds.gloas computed).1.builders holds.gloas).trans
      (Nat.add_le_add_right holds.builders _)
  exact ⟨holds.gloas, holds.facts.processBlock positive twoSlots validatorsFit
    (grown.trans buildersFit) computed, grown⟩

end EthLib.Consensus
