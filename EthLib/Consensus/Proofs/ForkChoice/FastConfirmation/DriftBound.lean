module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginDrift

/-!
# How far a confirmed call's stakes can drift from its source

`RunDriftReserve` asks for one amount that covers the drift of a call's stakes over four epochs.

`driftBound` is such an amount from PQ, read from the source and the honest set.

It adds up what honest voters can lose, what a window can gain and what the proposer score can rise.

`runDriftReserve_driftBound` proves it, in `ConfirmationSafety/CoreDriftBound.lean`.

`driftBound config J source ≤ shift` is enough for the reserve, and it is not needed for it.

`coreOmitted` bounds the part of the same losses that a window's reserve pays for.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models

variable {preset : Preset} {fork : Fork}

/-- The most that core member `v` can have lost at one of the first `k + 1` epoch ends. -/
def coreMostLoss (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) (v : ValidatorIndex) : ℕ :=
  (Finset.range (k + 1)).sup fun j => coreMemberLoss config J pq source j v

/-- A bound on the active total that a core update before epoch end `k`, counted from 0, reads.

It takes the largest balances of the source, one for each seat, and every credit of the window. -/
def driftTotal (config : Config) (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) :
    ℕ :=
  let later := epochsLater source k
  pinTopBalances source (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) +
    ∑ i ∈ Finset.range source.validators.data.size,
      pinOwnGain pq source (pinFloor config pq later source) (k + 1) i +
    (pinPaid config pq later source (k + 1) + pinSlashingRise config pq later source (k + 1) +
      pinLandingMass later source)

/-- A bound on the entry churn of each core update before epoch end `k`, counted from 0.

It is the churn at `driftTotal`, or the largest churn of the configuration if that is less. -/
def driftChurn (config : Config) (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) :
    ℕ :=
  min (pinCoreChurn config preset)
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (driftTotal config pq source k) /
        config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat))

/-- What the core updates before epoch end `k`, counted from 0, can pay for entrants.

It is the source's bank and `k` churns. -/
def driftBudget (config : Config) (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) :
    ℕ :=
  entryBudget pq source (k + 1) (driftChurn config pq source k)

/-- What the members of a core can rise over the `k + 1` epoch ends after the source.

It adds the own rises of every member of the source's cores, and the rises of any entrants.

At the fourth end, a member of those cores that the core two epochs before lacks is an entrant.

So `entrantMoves` leaves no validator out, and it can count such a member's old credits again. -/
def driftMoves (config : Config) (pq : .pq ≤ fork) (source : BeaconState preset fork) (k : ℕ) :
    ℕ :=
  let later := epochsLater source k
  ∑ v ∈ heldCoreSets source pq, pinMemberRise config pq later source (k + 1) v.toNat +
    pinLandingMass later source + pinSharedRise config pq later source (k + 1) +
    (entrantMoves config pq later source (k + 1) (driftChurn config pq source k) ∅).1

/-- The drift at a state `k + 1` epochs after the source.

An honest voter that a later core lacks was turned over, exited or was displaced.

Each entrant pays twice for the balance that it displaces.

So three times the displaced stake and the entrants' stake together are at most `3 / 2` budgets. -/
def driftAt (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)] (pq : .pq ≤ fork)
    (source : BeaconState preset fork) (k : ℕ) : ℕ :=
  let budget := driftBudget config pq source k
  let moves := driftMoves config pq source k
  3 * (coreTurnoverNext source + coreExitsWithin source (k + 1) +
      ∑ v ∈ (coreSetAt source pq (getCurrentEpoch source)).filter (· ∈ J),
        coreMostLoss config J pq source k v) +
    coreEntryNext source + 3 * budget / 2 + moves +
    scoreRiseBound preset config (coreEntryNext source + budget + moves)

/-- The facts of the preset, the configuration and the registry that the estimate needs.

Both presets have the first five.

The last one is room in the registry for the deposits of three epochs. -/
def DriftFacts (config : Config) (source : BeaconState preset fork) : Prop :=
  4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat ∧ 5 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
    7 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ∧
    2 ≤ (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ∧
    preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
    source.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * 3 ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat

instance (config : Config) (source : BeaconState preset fork) :
    Decidable (DriftFacts config source) := by
  unfold DriftFacts
  infer_instance

/-- **A bound on the drift of a confirmed call's stakes over the four epochs after its source.**

It is the largest of the four epoch ends.

Without the facts of the estimate it is the ceiling: each core weighs at most its seats at the cap.
-/
def driftBound (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    if DriftFacts config source then
      (Finset.range 4).sup fun k => driftAt config J pq source k
    else
      let core := config.CORE_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
      4 * core + scoreRiseBound preset config core
  else 0

/-- **A bound on the source's core stake that an attesting set of the next three epochs lacks.**

A member that such a set lacks was turned over, exited or was displaced.

Each entrant pays twice for the balance that it displaces, so half the entry budget pays for that.

The bound counts every core member, honest or not, and it is the largest of the three epochs.

Without the facts of the estimate it is the stake of the whole core. -/
def coreOmitted (config : Config) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    let core := coreSetAt source pq (getCurrentEpoch source)
    if DriftFacts config source then
      (Finset.range 3).sup fun k =>
        coreTurnoverNext source + coreExitsWithin source (k + 1) +
          driftBudget config pq source k / 2 + ∑ v ∈ core, coreMostLoss config J pq source k v
    else ∑ v ∈ core, balanceAt source v.toNat
  else 0

/-- Each PQ source that a run from `g` reaches has its core omissions within `coreOmitted`.

`runCoreOmittedWithin_coreOmitted` proves this for a genesis `g`. -/
def CoreOmitsWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    [DecidablePred (· ∈ J)] (g : ForkedBeaconState preset) (fork : Fork) : Prop :=
  ∀ source : BeaconState preset fork, Nonempty (Run config checks g ⟨fork, source⟩) →
    RunCoreOmittedWithin config checks J source (coreOmitted config J source)

/-- Each PQ source that a run from `g` reaches has its drift within `driftBound`.

`runDriftReserve_driftBound` proves this for a genesis `g`. -/
def CoreDriftsWithin (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    [DecidablePred (· ∈ J)] (g : ForkedBeaconState preset) (fork : Fork) : Prop :=
  ∀ source : BeaconState preset fork, Nonempty (Run config checks g ⟨fork, source⟩) →
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (driftBound config J source)

end EthLib.Consensus.Models.Network
