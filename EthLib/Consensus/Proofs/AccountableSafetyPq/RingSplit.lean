module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
public import Mathlib.Data.Finset.Powerset

/-!
# The stake of the attesting set over a window: what its first state shows

A ceiling on the stake of a later attesting set starts from what the first state `x` shows.

A key can count its *reserve* at `x`: the larger of its balance and its effective balance.

This module defines the reserves of the core that `x` holds and of the seats outside it.

It also defines the bound on the earlier totals that a step of the first-failure induction has.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What a key can count without a credit: the larger of its balance and its effective balance. -/
def reserveAt (x : ForkedBeaconState preset) (i : Nat) : Nat :=
  max (actualBalanceAt x i) (effectiveAt x i)

/-- The reserves of a finite set of registry positions. -/
def reserveOf (x : ForkedBeaconState preset) (S : Finset Nat) : Nat := ∑ i ∈ S, reserveAt x i

/-- The largest reserve of at most `k` positions of a set. -/
def largestReserve (x : ForkedBeaconState preset) (k : Nat) (S : Finset Nat) : Nat :=
  (S.powerset.filter fun T => T.card ≤ k).sup (reserveOf x)

/-- The positions of the held core of an epoch. -/
def corePositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) : Finset Nat :=
  (heldCore pq x.state epoch).image (·.toNat)

/-- The positions of the held orbit of an epoch. -/
def orbitPositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) :
    Finset Nat :=
  match getAttestingSet x.state pq epoch with
  | .ok set => (set.orbit.data.toList.map (·.toNat)).toFinset
  | .error _ => ∅

/-- The positions of the held attesting set of an epoch: its core and its orbit. -/
def ringPositionsAt (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) :
    Finset Nat :=
  corePositions x pq epoch ∪ orbitPositions x pq epoch

/-- The positions that can still be drawn: unslashed, and with an exit after the current epoch. -/
def drawable (x : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?).any fun v =>
      !v.slashed && decide (getCurrentEpoch x.state < v.exitEpoch)

/-- The reserves of a held core and of the largest seats outside it. -/
def ringReserve (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork)
    (epoch : Epoch) : Nat :=
  reserveOf x (corePositions x pq epoch) + largestReserve x config.ORBIT_SIZE.toNat
    ((drawable x ∪ orbitPositions x pq epoch) \ corePositions x pq epoch)

/-- `A` bounds the totals of the run before its last step.

It says nothing on the end of the run, nor on the update input of the last step. -/
def EarlierCeiling {x y : ForkedBeaconState preset} (tail : Run config checks x y) (A : Gwei) :
    Prop :=
  ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m y),
    pre.snoc step = tail → TailCeiling pre A

end EthLib.Consensus.DirectSafety
