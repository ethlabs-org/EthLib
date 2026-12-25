module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsSlashable

/-!
# Proofs: the tail balance charges from PQ, with the partial withdrawals priced

`Run.balanceChargesCap_le_priced` is task 494's headline (pq-orbit-swarm task 494).

It charges the partial withdrawals that a tail pays its keys as observed terms (`partialsOf`).

`Run.partials_le_exitChurn_pq` prices what a run from PQ pays every position by the exit churn.

This file states the headline with that price in place of each observed partial term.

That is pq-orbit-swarm task 495.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- The exit-churn price of the partial withdrawals that a run from `x` pays by epoch `C`.

Let `D` be `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

It is the entries of the queue at `x` due by `C`, and the exit carry at `x` if due by `C − D`.

It adds `exitCap` for each epoch through `C − D`.

The epochs start at the later of the first exit epoch after `x` and the earliest exit epoch at `x`.

Before Electra there is no queue, and the price is 0. -/
def partialsPrice (config : Config) (x : ForkedBeaconState preset) (C exitCap : Nat) : Nat :=
  if electra : .pectra ≤ x.fork then
    (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        fun entry => entry.withdrawableEpoch.toNat ≤ C).map (·.amount.toNat)).sum +
      (if (x.state.earliestExitEpoch electra).toNat ≤
          C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
        (x.state.exitBalanceToConsume electra).toNat else 0) +
      (C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 -
        max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
          (x.state.earliestExitEpoch electra).toNat) * exitCap
  else 0

open DirectSafety Cryptography.Bls in
/-- From PQ, what a tail pays keys of a registry from the queue is at most `partialsPrice`.

The keys are those of the state `s`, and the cutoff is the epoch of the tail's end. -/
theorem partialsOf_le_price {checks : SignatureChecks} {g x u : ForkedBeaconState preset}
    -- A run leads from the genesis state `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail runs from `x`, at PQ or later, to `u`.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (exitCap : Nat)
    -- The exit churn limit at the start of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Each registry position of `s` fits a 64-bit index.
    (s : ForkedBeaconState preset) (indexable : s.state.RegistryIndexable) (K : Finset BLSPubkey)
    -- Each key of `K` is the key of a validator of `s`.
    (present : ∀ k ∈ K, ∃ v ∈ s.state.validators.data.toList, v.pubkey = k) :
    -- What partial withdrawals pay these keys is at most the price by the epoch of `u`.
    partialsOf s K events ≤ partialsPrice config x (getCurrentEpoch u.state).toNat exitCap := by
  have steps : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → a.state.RegistryIndexable := fun step member => by
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    exact ((history.append pre).invariant genesis.invariant).registryIndexable
  have small : ∀ j ∈ K.image (keyPosition s.state), j < 2 ^ 64 := by
    intro j member
    obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp member
    exact Nat.lt_of_lt_of_le (keyPosition_lt (present k inK)) indexable
  have priced := tail.partials_le_exitChurn_pq pq exitCap steps exitRates replayed
    (K.image (keyPosition s.state)) small _ (Nat.le_refl _)
  unfold partialsOf
  rw [sum_keyPosition_eq K present (StakeFall.partials · events)]
  have electra : Fork.pectra ≤ x.fork := Nat.le_trans (by decide) pq
  simp only [partialsPrice, electra, ↓reduceDIte]
  exact priced

open DirectSafety Cryptography.Bls DirectSafety.Apriori.Internal in
/-- **The headline from PQ, with the partial withdrawals priced by the exit churn.**

It is `Run.balanceChargesCap_le_priced` with each observed partial term priced.

Each `partialsOf` term becomes `partialsPrice` at the epoch of `u`.

That price holds for every key set, so it enters twice for the falls and three times for the rises.

`exitCap` bounds the exit churn at the input of every step of the tail. -/
theorem Run.balanceChargesCap_le_priced_queues {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    -- A run leads from the genesis state `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail runs from `x`, at PQ or later, to `u`, and the caps of the preset are in order.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- If `x` is at Izar or later, Izar's largest effective balance is at least Electra's.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The least seed lookahead plus one is at most the largest seed lookahead.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The inactivity score bias is at most the recovery rate of the scores.
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    -- The epoch of `u` plus half the slashings vector is below that of `x` plus the whole vector.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Every inactivity score at `x` is at most `bound`, and `T` is positive.
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    -- The base reward total of each state of the tail is at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- At each state of the tail, the previous orbit has at most `U` candidates for each member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (exitCap : Nat)
    -- The exit churn limit at the start of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap) :
    -- The balance charges of the tail are at most a sum of two parts.
    balanceChargesCap tail high ≤
      -- The first part is twice the prices of the penalties, the new slashings and the partials.
      2 * (keysPenaltyPrice tail (refKeys x.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsPrice config x (getCurrentEpoch u.state).toNat exitCap) +
        -- The second part is three times such prices, plus the bands, the headroom and the deficit.
        3 * (keysPenaltyPrice tail (recentRefKeys u.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsPrice config x (getCurrentEpoch u.state).toNat exitCap +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  have observed := Run.balanceChargesCap_le_priced genesis history tail pq caps raised lookahead
    delay
    recovers short replayed scored positive floor uplift
  have atX := partialsOf_le_price genesis history tail pq exitCap exitRates replayed x
    (history.invariant genesis.invariant).registryIndexable (refKeys x.state)
    (fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member))
  have atU := partialsOf_le_price genesis history tail pq exitCap exitRates replayed u
    ((history.append tail).invariant genesis.invariant).registryIndexable
    (recentRefKeys u.state) (fun k member => present_of_recentRefKeys member)
  omega

/-! ## Mainnet rows -/

/-- **The proved headline's price on mainnet over `W` epochs, with the partial withdrawals priced.**

It is the row of `Run.balanceChargesCap_le_priced_queues` as proved.

It is task 494's capped-ring price with no leak epoch, `tailChargesRowMainnet 10 W 0`.

It adds five partial prices, two for the falls and three for the rises.

Each partial price is `pinExitChurn` for each epoch of a span.

The span runs from `MAX_SEED_LOOKAHEAD + 1` after `x` to `W − MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

The reference state queues no partial withdrawal and carries no exit balance. -/
def tailQueuesRowMainnet (W : Nat) : Nat :=
  tailChargesRowMainnet 10 W 0 +
    5 * ((W - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) * Models.Network.pinExitChurn Config.mainnet
        Preset.mainnet)

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**With the partial withdrawals priced, the row gives no share at W = 860.**

Twice the price is 12,741,053 ETH, against the room of 3,368,139 ETH.

At W = 967 it is 14,972,728 ETH, against the room of 1,615,051 ETH.

Both are gaps in what is proved, not properties that fail.

Each partial price charges the exit churn of the whole window to the key set. -/
theorem tailQueuesRow_mainnet :
    2 * tailQueuesRowMainnet 860 = 12741053178261880 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * tailQueuesRowMainnet 860) ∧
      2 * tailQueuesRowMainnet 967 = 14972728436487486 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 967 <
        10 * (2 * tailQueuesRowMainnet 967) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesRowMainnet, tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec,
    Models.Network.pinExitChurn_mainnet]
  decide +kernel

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The proved headline fits the ring's room up to 608 epochs at the reference state.**

At W = 608 twice the price is 7,485,145 ETH, within the room of 7,496,907 ETH.

At W = 609 it is 7,506,002 ETH, above the room of 7,480,523 ETH.

The room is `3 · maxRingCore / 10` less `directChargesPq` at the window. -/
theorem tailQueuesWindow_mainnet :
    10 * (2 * tailQueuesRowMainnet 608) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 608 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 609 <
        10 * (2 * tailQueuesRowMainnet 609) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesRowMainnet, tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec,
    Models.Network.pinExitChurn_mainnet]
  decide +kernel

/-- **The headline's price on mainnet over `W` epochs, assuming task 505's rise pricing.**

It is task 494's capped-ring price with no leak epoch, `tailChargesRowMainnet 10 W 0`.

It adds one partial price, `pinExitChurn` for each epoch of a span, at the weight of the falls.

The span runs from `MAX_SEED_LOOKAHEAD + 1` after `x` to `W − MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

Partials and full exits book one exit-churn budget (`Run.bookingsPartials_le_joint`).

So the falls carry one price for every key set.

The rises carry none: that assumes task 505's rise pricing, which is open.

The proved headline charges the rises three partial prices (`tailQueuesRowMainnet`).

The reference state queues no partial withdrawal and carries no exit balance. -/
def tailQueuesJointRowMainnet (W : Nat) : Nat :=
  tailChargesRowMainnet 10 W 0 +
    2 * ((W - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) * Models.Network.pinExitChurn Config.mainnet
        Preset.mainnet)

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**Assuming task 505's rise pricing, the joint budget fits the room up to 779 epochs.**

At W = 779 twice the price is 4,674,182 ETH, within the room of 4,695,243 ETH.

At W = 780 it is 4,682,751 ETH, above the room of 4,678,859 ETH.

The room is `3 · maxRingCore / 10` less `directChargesPq` at the window. -/
theorem tailQueuesJointWindow_mainnet :
    10 * (2 * tailQueuesJointRowMainnet 779) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 779 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 780 <
        10 * (2 * tailQueuesJointRowMainnet 780) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesJointRowMainnet, tailChargesRowMainnet, one, two,
    leakPenaltySum_eq_rec, Models.Network.pinExitChurn_mainnet]
  decide +kernel

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**Assuming task 505's rise pricing, the joint budget gives no share at W = 860.**

Twice the price is 5,368,253 ETH, against the room of 3,368,139 ETH. -/
theorem tailQueuesJointRow_mainnet :
    2 * tailQueuesJointRowMainnet 860 = 5368253178261880 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * tailQueuesJointRowMainnet 860) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesJointRowMainnet, tailChargesRowMainnet, one, two,
    leakPenaltySum_eq_rec, Models.Network.pinExitChurn_mainnet]
  decide +kernel

/-! ## The consolidation credits on mainnet -/

/-- **The consolidation credits' price on mainnet over `W` epochs, by the entries' cap.**

Each entry moves at most `MAX_EFFECTIVE_BALANCE_IZAR` (`consolidationPass_le_entries_cap`).

The entries are the churn over `p` (`Run.consolidationEntries_le_pq`).

`p` is `EJECTION_BALANCE − EFFECTIVE_BALANCE_INCREMENT`, the floor of QuorumReserve's `exitFloor`.

The span is the partial price's: `W` less the withdrawability delay and the seed lookahead.

The reference state queues no consolidation and carries no churn.

The run's bookings below `p` are set to 0: an observed term this entry owns, not a property. -/
def consolidationCreditsPriceMainnet (W : Nat) : Nat :=
  (W - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) *
    Models.Network.pinConsolidationChurn Config.mainnet Preset.mainnet /
      (Config.mainnet.EJECTION_BALANCE.toNat - Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) *
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- The headline's price on mainnet with the partials and the consolidation credits priced.

It builds on the joint row, so it assumes task 505's rise pricing for the partials.

The credit form charges the consolidation credits to the rises, three times. -/
def tailCreditsRowMainnet (W : Nat) : Nat :=
  tailQueuesJointRowMainnet W + 3 * consolidationCreditsPriceMainnet W

/-- A hypothetical row: each entry moving at most what it booked.

Rejecting a source that a pending consolidation targets blocks the chain of the control.

It does not prove that bound for every run, and this row assumes it. -/
def tailCreditsRowBookedMainnet (W : Nat) : Nat :=
  tailQueuesJointRowMainnet W +
    3 * ((W - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) *
        Models.Network.pinConsolidationChurn Config.mainnet Preset.mainnet)

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**What this bound gives with the credits priced by the entries' cap: no share at W = 860.**

Twice the price is 2,018,634,173 ETH, against the room of 3,368,139 ETH.

At W = 263 it is 10,279,701 ETH, within the room of 13,149,387 ETH.

At W = 264 it is 13,679,757 ETH, above the room of 13,133,003 ETH.

The factor is 8,192 ETH over `p` = 15 ETH, about 546. -/
theorem tailCreditsRow_mainnet :
    3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * tailCreditsRowMainnet 860) ∧
      10 * (2 * tailCreditsRowMainnet 263) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 263 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 264 <
        10 * (2 * tailCreditsRowMainnet 264) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailCreditsRowMainnet, consolidationCreditsPriceMainnet, tailQueuesJointRowMainnet,
    tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec, Models.Network.pinExitChurn_mainnet,
    Models.Network.pinConsolidationChurn_mainnet]
  decide +kernel

open DirectSafety in
/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**Even the hypothetical factor-1 row gives no share at W = 860.**

With each entry moving only what it booked, twice the price is 9,054,653 ETH at W = 860.

At W = 677 it is 6,362,215 ETH, within the room of 6,366,411 ETH.

At W = 678 it is 6,376,928 ETH, above the room of 6,350,027 ETH. -/
theorem tailCreditsRowBooked_mainnet :
    3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * tailCreditsRowBookedMainnet 860) ∧
      10 * (2 * tailCreditsRowBookedMainnet 677) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 677 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 678 <
        10 * (2 * tailCreditsRowBookedMainnet 678) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailCreditsRowBookedMainnet, tailQueuesJointRowMainnet, tailChargesRowMainnet, one,
    two, leakPenaltySum_eq_rec, Models.Network.pinExitChurn_mainnet,
    Models.Network.pinConsolidationChurn_mainnet]
  decide +kernel

end EthLib.Consensus
