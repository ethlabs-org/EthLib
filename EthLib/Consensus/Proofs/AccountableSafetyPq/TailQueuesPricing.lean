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
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (exitCap : Nat)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config a.state = .ok rate → rate.toNat ≤ exitCap)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (s : ForkedBeaconState preset) (indexable : s.state.RegistryIndexable) (K : Finset BLSPubkey)
    (present : ∀ k ∈ K, ∃ v ∈ s.state.validators.data.toList, v.pubkey = k) :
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
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (exitCap : Nat)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config a.state = .ok rate → rate.toNat ≤ exitCap) :
    balanceChargesCap tail high ≤
      2 * (keysPenaltyPrice tail (refKeys x.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsPrice config x (getCurrentEpoch u.state).toNat exitCap) +
        3 * (keysPenaltyPrice tail (recentRefKeys u.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsPrice config x (getCurrentEpoch u.state).toNat exitCap +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  have observed := Run.balanceChargesCap_le_priced genesis history tail pq caps lookahead delay
    recovers short replayed scored positive floor uplift
  have atX := partialsOf_le_price genesis history tail pq exitCap exitRates replayed x
    (history.invariant genesis.invariant).registryIndexable (refKeys x.state)
    (fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member))
  have atU := partialsOf_le_price genesis history tail pq exitCap exitRates replayed u
    ((history.append tail).invariant genesis.invariant).registryIndexable
    (recentRefKeys u.state) (fun k member => present_of_recentRefKeys member)
  omega

/-! ## Mainnet rows -/

/-- **The headline's price on mainnet over `W` epochs, with the partial withdrawals priced.**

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
/-- **With the partial withdrawals priced, the capped ring's row gives no share at W = 860.**

Twice the price is 3,282,031 ETH, against the room of 809,778 ETH.

At W = 967 it is 3,839,950 ETH, against the 32 ETH orbit's room of 371,506 ETH.

Both are gaps in what is proved, not properties that fail.

Each partial price charges the exit churn of the whole window to the key set. -/
theorem tailQueuesRow_mainnet :
    2 * tailQueuesRowMainnet 860 = 3282031294546120 ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * tailQueuesRowMainnet 860) ∧
      2 * tailQueuesRowMainnet 967 = 3839950109100114 ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 967 <
        10 * (2 * tailQueuesRowMainnet 967) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesRowMainnet, tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec,
    Models.Network.pinExitChurn_mainnet]
  decide +kernel

open DirectSafety in
/-- **The largest window at which the capped ring's room fits the priced headline is 594 epochs.**

At W = 594 twice the price is 1,895,056 ETH, within the room of 1,899,314 ETH.

At W = 595 it is 1,900,270 ETH, above the room of 1,895,218 ETH.

The room is `3 · capCoreMainnet / 10` less `directChargesPq` at the window. -/
theorem tailQueuesWindow_mainnet :
    10 * (2 * tailQueuesRowMainnet 594) ≤
        3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 594 ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 595 <
        10 * (2 * tailQueuesRowMainnet 595) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailQueuesRowMainnet, tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec,
    Models.Network.pinExitChurn_mainnet]
  decide +kernel

end EthLib.Consensus
