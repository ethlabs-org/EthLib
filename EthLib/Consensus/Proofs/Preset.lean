module

public import EthLib.Consensus.Preset

/-!
# Proofs: the slots of an epoch and the fork parameters of a preset
-/

@[expose] public section

namespace EthLib.Consensus

/-- An epoch has at least one slot, which EthLib requires of every preset. -/
theorem Preset.slotsPerEpoch_toNat_pos (preset : Preset) : 0 < preset.SLOTS_PER_EPOCH.toNat :=
  Nat.pos_of_ne_zero fun zero => preset.SLOTS_PER_EPOCH_ne_zero (UInt64.toNat_inj.mp zero)

open Base (Fork) in
/-- From Electra the minimum slashing penalty quotient is the preset's Electra value. -/
theorem minSlashingPenaltyQuotient_of_electra {preset : Preset} {f : Fork} (h : .pectra ≤ f) :
    (parameters preset f).MIN_SLASHING_PENALTY_QUOTIENT =
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := by
  simp [parameters, ge_iff_le, h]

open Base (Fork) in
/-- From PQ a block holds at most `MAX_ATTESTATIONS_PQ` attestations, at every preset. -/
theorem maxAttestations_of_pq {preset : Preset} {f : Fork} (h : .pq ≤ f) :
    (parameters preset f).MAX_ATTESTATIONS = preset.MAX_ATTESTATIONS_PQ := by
  simp [parameters, ge_iff_le, h]

/-- The limit of attestations in a block is 8 from Electra, and 16 from PQ, on both presets.

So the old PQ bound `MAX_ATTESTATIONS_ELECTRA` is smaller than the PQ limit.

A PQ block of 9 attestations is within the type of `body.attestations`, but not within that bound.
-/
theorem maxAttestations_presets :
    (parameters Preset.mainnet .pectra).MAX_ATTESTATIONS.toNat = 8 ∧
      (parameters Preset.mainnet .hegota).MAX_ATTESTATIONS.toNat = 8 ∧
      (parameters Preset.mainnet .pq).MAX_ATTESTATIONS.toNat = 16 ∧
      (parameters Preset.minimal .pectra).MAX_ATTESTATIONS.toNat = 8 ∧
      (parameters Preset.minimal .hegota).MAX_ATTESTATIONS.toNat = 8 ∧
      (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat = 16 := by
  decide +kernel

end EthLib.Consensus
