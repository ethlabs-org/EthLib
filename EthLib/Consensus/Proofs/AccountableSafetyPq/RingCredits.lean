module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingSplit
public import EthLib.Consensus.Proofs.StakeChurn
public import EthLib.Consensus.Proofs.StakeFall.Ledger
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits

/-!
# The credits and the seats of a later attesting set

The window has `W` epochs from its first state `x`.

`Funded` bounds what deposits and consolidations credit to the members of a later attesting set.

`Uplifted` bounds the candidates for each orbit seat.

`Moved` bounds what one booked consolidation takes from its source.

**This module states the three facts. It does not prove them.**
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Deposits -/

/-- The deposit balance that `x` carries, and one deposit churn for each epoch of the window. -/
def depositsWithin (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork)
    (W : Nat) : Nat :=
  (x.state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
    W * depositChurnCap config .pq

/-! ## Consolidations -/

/-- The reserves of the queued sources that can move their balance in the window.

Such a source is not slashed, and becomes withdrawable by the end of the window.

A pass drops a slashed source without moving its balance. -/
def queuedReserve (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (W : Nat) : Nat :=
  (((x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList.filter fun entry =>
    (x.state.validators.data[entry.sourceIndex.toNat]?).any fun v =>
      !v.slashed && decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch x.state).toNat + W)).map
        fun entry => reserveAt x entry.sourceIndex.toNat).sum

/-- The epochs in which a consolidation booked in the window can exit and still move in it.

A booking exits at least `1 + MAX_SEED_LOOKAHEAD` epochs later.

It moves `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs after its exit.

It is also the number of epochs in which such a booking can be made. -/
def landingEpochs (config : Config) (preset : Preset) (W : Nat) : Nat :=
  W - (config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + preset.MAX_SEED_LOOKAHEAD.toNat)

/-- The booked price of the consolidations that are booked in the window and move in it. -/
def landedWithin (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (W : Nat)
    (A : Gwei) : Nat :=
  (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
    landingEpochs config preset W * consolidationChurnAt config preset A

/-- The number of those consolidations, with one payload in each slot. -/
def landedSources (config : Config) (preset : Preset) (W : Nat) : Nat :=
  landingEpochs config preset W * preset.SLOTS_PER_EPOCH.toNat *
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat

/-- What a key can still rise at the next update, beyond the upward band.

It is 0 right after an update. Credits in the blocks of the current epoch before `x` can raise it.

A balance above the key's maximum does not count, since the key cannot rise to it. -/
def risingAt (x : ForkedBeaconState preset) (i : Nat) : Nat :=
  min (actualBalanceAt x i) (capAt x i) - (effectiveAt x i + preset.upwardBand)

/-- The sum of `risingAt` over the registry. -/
def rising (x : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range x.state.validators.data.size, risingAt x i

/-- What deposits and consolidations add to a later attesting set, at most.

What a source earned after `x` is not here. `Funded` charges it to the rewards and slashings. -/
def fundedWithin (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (W : Nat)
    (A : Gwei) : Nat :=
  depositsWithin config x pq W + queuedReserve x pq W + landedWithin config x pq W A +
    landedSources config preset W * preset.upwardBand + rising x

/-- The credits of the events of one source, over all keys. -/
def creditsOf (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.credits else 0).sum

/-- **S3 for one source.** A booked source moves its booked price, one band and its credits.

The block step `m` to `n` books the consolidation of key `i` in the tail.

The bound charges no deposit: one before the booking is in the booked price.

One after it waits until the source has moved.

The credits include what other consolidations paid to the source, so the bound follows chains. -/
def Moved (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  ∀ {g x m n y : ForkedBeaconState preset}, Genesis (config := config) (checks := checks) g →
    CapOrder preset → preset.IncrementWithinUpwardBand →
    1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    Run config checks g x → ∀ (pre : Run config checks x m) (step : Step config checks m n)
      (rest : Run config checks n y) (_ : .pq ≤ x.fork) (electra : .pectra ≤ n.fork) (high : Nat)
      (events : List (BalanceEvent preset)),
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      ((pre.snoc step).append rest).balanceEvents high = .ok events →
      ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
        v.exitEpoch = FAR_FUTURE_EPOCH →
        (∃ entry ∈ (n.state.pendingConsolidations electra).data.toList,
          entry.sourceIndex.toNat = i) →
        debits i (events.filter fun e => e.source = .consolidations) ≤
          v.effectiveBalance.toNat + preset.upwardBand + risingAt x i +
            credits i (events.filter fun e => e.source ≠ .deposits)

/-- **S3.** Deposits, consolidations and new rewards cover the credits of a later attesting set.

`epoch` is the epoch of `y` or the one before it.

A source can pass on what it earned. It has left the attesting set by then.

So each reward counts once, for the source or for a member. -/
def Funded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  ∀ {g x y : ForkedBeaconState preset}, Genesis (config := config) (checks := checks) g →
    CapOrder preset → RingWindow preset → preset.IncrementWithinUpwardBand →
    1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    Run config checks g x → ∀ (tail : Run config checks x y) (px : .pq ≤ x.fork)
      (py : .pq ≤ y.fork) (epoch : Epoch) (high : Nat) (A : Gwei)
      (events : List (BalanceEvent preset)),
      getCurrentEpoch x.state ≤ epoch → epoch ≤ getCurrentEpoch y.state →
      (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1 →
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      tail.balanceEvents high = .ok events → EarlierCeiling tail A →
      ∑ i ∈ ringPositionsAt y py epoch, credits i events ≤
        fundedWithin config x px (windowEpochs x high) A +
          creditsOf .rewards events + creditsOf .slashings events

/-! ## Candidates for each seat -/

/-- The candidates for each seat of the held orbit of an epoch, rounded up. -/
def upliftAt (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) : Nat :=
  match getAttestingSet x.state pq epoch with
  | .ok set => (set.orbitCandidateCount.toNat + set.orbit.data.size) / set.orbit.data.size
  | .error _ => 0

/-- The largest `upliftAt` of the three orbits that `x` holds. -/
def heldUplift (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) : Nat :=
  max (upliftAt x pq (getPreviousEpoch x.state))
    (max (upliftAt x pq (getCurrentEpoch x.state)) (upliftAt x pq (getCurrentEpoch x.state + 1)))

/-- The candidates for each orbit seat in the window, at most.

A later candidate can still be drawn at `x`, or is new.

A new one took `MIN_ACTIVATION_BALANCE` of deposits, since a key earns nothing before it is active.
-/
def upliftWithin (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (W : Nat) :
    Nat :=
  max (max 1 (heldUplift x pq))
    (((drawable x).card + depositsWithin config x pq W / preset.MIN_ACTIVATION_BALANCE.toNat +
      config.ORBIT_SIZE.toNat) / config.ORBIT_SIZE.toNat)

/-- **S4.** Each orbit that a later state holds has at most this many candidates for each seat.

It needs no ceiling on the earlier totals: the deposit churn has a fixed maximum. -/
def Uplifted (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  ∀ {g x y : ForkedBeaconState preset}, Genesis (config := config) (checks := checks) g →
    CapOrder preset → RingWindow preset → 0 < config.ORBIT_SIZE.toNat →
    0 < preset.MIN_ACTIVATION_BALANCE.toNat →
    1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    Run config checks g x → Run config checks x y → ∀ (px : .pq ≤ x.fork) (py : .pq ≤ y.fork)
      (high : Nat), (getCurrentEpoch y.state).toNat ≤ high + 1 →
      ∀ (epoch : Epoch) (set : AttestingSet preset),
        getAttestingSet y.state py epoch = .ok set →
        set.orbitCandidateCount.toNat ≤
          upliftWithin config x px (windowEpochs x high) * set.orbit.data.size

end EthLib.Consensus.DirectSafety
