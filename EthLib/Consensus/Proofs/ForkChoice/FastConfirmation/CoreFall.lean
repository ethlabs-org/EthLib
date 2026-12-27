module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveCharge

/-!
# What the core of a source can lose by the next core updates

`RunUpdateFallWithin` bounds the effective balance that a source's core loses by an update.

`coreFall` is such a bound, read from the source and the honest set.

It prices each member as the move charge does, with the source in the place of the finalized state.

`runUpdateFallWithin_coreFall` proves the bound, in `ConfirmationSafety/CoreFallBound.lean`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models

variable {preset : Preset} {fork : Fork}

/-- The source with its slot moved to the start of the `k`-th epoch after its own.

The charge reads only the epoch of this state. -/
def epochsLater (source : BeaconState preset fork) (k : ℕ) : BeaconState preset fork :=
  let epoch := (getCurrentEpoch source).toNat + k
  { source with slot := UInt64.ofNat (epoch * preset.SLOTS_PER_EPOCH.toNat) }

/-- What slashings can take from validator `v` by the end of the `k`-th epoch after the source's.

A validator that the source shows slashed pays only the penalty that its withdrawal epoch fixes.

That penalty can take its whole balance.

An honest one pays nothing, since the bound is asked only where no honest validator is slashed.

Any other one pays one initial penalty, and the rounding that it can cause. -/
def coreSlashLoss (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (source : BeaconState preset fork) (k : ℕ) (v : ValidatorIndex) : ℕ :=
  if (slashedFlagAt source v.toNat).getD false = true then
    if pinCorrelationDue (epochsLater source k) source v = true then
      PinTerms.capAt ⟨fork, source⟩ v.toNat else 0
  else if v ∈ J then 0
  else PinTerms.capAt ⟨fork, source⟩ v.toNat /
      (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand

/-- What core member `v` can lose by the end of the `k`-th epoch after the source's.

Effective balances are whole increments, so only the whole increments of the price count.

A member loses at most what it holds. -/
def coreMemberLoss (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) (v : ValidatorIndex) : ℕ :=
  min (balanceAt source v.toNat) (preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    ((pinMemberFall config pq (epochsLater source k) source (k + 1) v.toNat +
      coreSlashLoss J source k v) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))

/-- The effective balance that the source's core can lose by the next three core updates.

They are at the end of the source's epoch and of the two epochs after it.

The estimate needs room in the registry for the deposits of two epochs.

Without it the bound is the stake of the whole core. -/
def coreFall (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    if source.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * 2 ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat then
      (Finset.range 3).sup fun k =>
        ∑ v ∈ sourceCore source, coreMemberLoss config J pq source k v
    else ∑ v ∈ sourceCore source, balanceAt source v.toNat
  else 0

/-- Each source that a run from `g` reaches bounds the fall of its core by `coreFall`.

`runUpdateFallWithin_coreFall` proves this for a genesis `g`. -/
def CoreFallsWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    [DecidablePred (· ∈ J)] (g : ForkedBeaconState preset) (fork : Fork) : Prop :=
  ∀ source : BeaconState preset fork, Nonempty (Run config checks g ⟨fork, source⟩) →
    RunUpdateFallWithin config checks J source (coreFall config J source)

end EthLib.Consensus.Models.Network
