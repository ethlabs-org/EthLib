module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveCharge

/-!
# The pin reserve of a fast-confirmation call

The pin reserve covers a state on another branch that counts a call's voters.

Before PQ it is the sum of the named terms in `pinTerms`.

From PQ within depth 4 it is the call's allowance, `pinCallAllowance`, and the core term.

The allowance charges what balances can move after the finalized state, `pinMoveCharge`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- From PQ within depth 4, the call's allowance for its balance drift since the split.

`pinMoveCharge` pays for what effective balances can move on both branches.

It reads the finalized state, and it also pays for the consolidations and payments queued there.

It adds the cohort's caps at its joint coefficient.

It adds nine times the slashing penalties that can fall in the window, `pinCorrelation`.

Nine is the largest weight that one key's fall has over both branches (`moveKeyWeights`).

The outer `max` keeps the call's own quorum reserve. -/
def pinCallAllowance (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    ℕ :=
  max (quorumReserve config state ancestor) (pinMoveCharge config state finalizedState) +
    pinCohortCoeff (pinDepth state finalizedState) * pinCohort state finalizedState +
    9 * pinCorrelation state finalizedState

/-- The extra weight on the falls at an epoch end that the deep ledger's bridge needs at depth `d`.

At depth 5 it is the enumerated value over core memberships, `12` (`PinDeepCoefficients.lean`).

From depth 6 it is the per-end sum `6 * d - 15` (`PinDeepGeneric.fallsExtra_eq`). -/
def pinDeepFalls (depth : ℕ) : ℕ :=
  if depth ≤ 5 then 12 else 6 * depth - 15

/-- The weighted end reserves of both branches past depth 4, at the maximum count of ends.

Branch A crosses `d - 2` ends at `2 * G + 4 * L`, branch B `d - 1` at `3 * G + 2 * L`.

The bridge adds `pinDeepFalls d` falls and `4 * d - 10` kept rises (`PinDeepGeneric`). -/
def pinDeepWeightedEnds (parts : ReserveParts) (depth : ℕ) : ℕ :=
  (depth - 2) * (2 * parts.gain + 4 * parts.loss) +
    (depth - 1) * (3 * parts.gain + 2 * parts.loss) +
    pinDeepFalls depth * parts.falls + (4 * depth - 10) * parts.keptRise

/-- The bridge's exposure past depth 4: eight times that of the finalized-state envelope.

At depth 5 one key's events weigh at most `5` on the counted branch and `3` on the call's.

At every depth `keyBridge_le` bounds one key's events by `3` per branch (`PinDeepGeneric.lean`). -/
def pinDeepBridgeBound (state finalizedState : BeaconState preset fork) : ℕ :=
  8 * ∑ i ∈ pinBridgeEnvelope state finalizedState, pinBridgeExposure state finalizedState i +
    -- From Izar the origin deficit counts twelve times.
    --
    -- The extra counts paid for a maximum lowered to the balance after a payment.
    if .izar ≤ fork then
      4 * ∑ i ∈ pinBridgeEnvelope state finalizedState, pinOriginDeficit finalizedState i
    else 0

/-- The rise of keys that the branches fund past their fixed epochs, at depth `d`.

Each branch crosses `d - (MAX_SEED_LOOKAHEAD + 1)` ends whose fixed epoch the window passes.

A key funded at such an end is no riser there, so its rise is a processed deposit.

Those are at most `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` per end, besides the split's carry.

Each of at most `MAX_PENDING_DEPOSITS_PER_EPOCH` funded keys can also round up by the upward band.

They are charged at the largest rise coefficients, 3 on the call's branch and 6 on the counted one.

`pinDeepAllowance` charges the split's carry on its own, through the carry at the finalized state.

It stays separate until a joint form with `keptRise`'s deposit term lands (task 324). -/
def pinDepartedRise (config : Config) (preset : Preset) (depth : ℕ) : ℕ :=
  (3 + 6) * (config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * preset.upwardBand) *
    (depth - (preset.MAX_SEED_LOOKAHEAD.toNat + 1))

/-- From PQ past depth 4, the call's allowance for its balance drift since the split.

It has the shape of `pinCallAllowance`, with the deep weights `pinDeepWeightedEnds` on its parts.

It adds the bridge's exposure, the cohort's caps at 11, the due keys' caps at 12 and the separator.

Those are the uplift bounds at every depth (`PinDeepGeneric.uplift_le`).

It adds the rise of keys funded past the fixed epochs, `pinDepartedRise`.

It adds the counted branch's repricing of its bookings: five times the falls of each of its ends.

It adds the deposit carry at the finalized state, at the largest rise coefficients `3 + 6`.

It bounds the carry at the split together with the slack of `pinDepartedRise`.

The outer `max` keeps the call's own quorum reserve. -/
def pinDeepAllowance (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    ℕ :=
  max (quorumReserve config state ancestor)
      (pinDeepWeightedEnds (pinCallParts config state finalizedState)
        (pinDepth state finalizedState)) +
    pinDeepBridgeBound state finalizedState + 11 * pinCohort state finalizedState +
    12 * pinDueCaps state finalizedState + pinSeparatorTerm state finalizedState +
    pinDepartedRise config preset (pinDepth state finalizedState) +
    5 * (pinDepth state finalizedState - 1) * (pinCallParts config state finalizedState).falls +
    (3 + 6) * pinDepositCarry finalizedState

/-- The reserve of a call for a counting state that may be on another branch.

It bounds drift in the quorum inequality at the target's epoch or the next.

The proof covers `pectra ≤ fork < glamsterdam` under the pin's drift assumptions.

From PQ the core term is added, and the proof takes the core and balance laws as assumptions.

From PQ within depth 4 the named terms give way to the call's allowance, `pinCallAllowance`.

Past depth 4 and up to `pinDeepLimit` they give way to `pinDeepAllowance`. -/
def pinReserve (config : Config) (state ancestor finalizedState : BeaconState preset fork) : ℕ :=
  -- The branches can differ in both active stake and validator balances.
  --
  -- They differ only after their last shared state.
  --
  -- The reserve accounts for these differences without reading the other branch's state.
  --
  -- Within the partial window, the rise uses the kept branch even at equality in the gain test.
  --
  -- Past that window, the fall charges the call's effective balance.
  --
  -- That window is measured from the finalized state.
  --
  -- From PQ the core term charges the core updates of both branches.
  --
  -- From PQ within depth 4 the call's allowance replaces the named terms, which are pre-PQ.
  --
  -- Past depth 4 and up to `pinDeepLimit` the deep allowance replaces them.
  (if .pq ≤ fork ∧ pinDepth state finalizedState ≤ 4 then
      pinCallAllowance config state ancestor finalizedState
    else if .pq ≤ fork ∧ pinDepth state finalizedState ≤ pinDeepLimit preset then
      pinDeepAllowance config state ancestor finalizedState
    else (pinTerms config state ancestor finalizedState).total) +
    pinCoreReserve config state finalizedState

/-- Before PQ the pin reserve is the sum of its named terms. -/
theorem pinReserve_of_lt_pq (early : fork < .pq) (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      (pinTerms config state ancestor finalizedState).total := by
  have notPq : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ 4) :=
    fun both => Nat.not_le_of_lt early both.1
  have notDeep : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ pinDeepLimit preset) :=
    fun both => Nat.not_le_of_lt early both.1
  rw [pinReserve, ite_eq_right notPq, ite_eq_right notDeep, pinCoreReserve_of_lt_pq early,
    Nat.add_zero]

/-- From PQ within depth 4 the pin reserve is the call's allowance plus the core term. -/
theorem pinReserve_of_pq (pq : .pq ≤ fork) (config : Config)
    {state finalizedState : BeaconState preset fork} (shallow : pinDepth state finalizedState ≤ 4)
    (ancestor : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      pinCallAllowance config state ancestor finalizedState +
        pinCoreReserve config state finalizedState := by
  rw [pinReserve, ite_eq_left ⟨pq, shallow⟩]

/-- From PQ past depth 4 and up to `pinDeepLimit`, the pin reserve is the deep allowance and charge.
-/
theorem pinReserve_of_deep (pq : .pq ≤ fork) (config : Config)
    {state finalizedState : BeaconState preset fork} (deep : 4 < pinDepth state finalizedState)
    (guarded : pinDepth state finalizedState ≤ pinDeepLimit preset)
    (ancestor : BeaconState preset fork) :
    pinReserve config state ancestor finalizedState =
      pinDeepAllowance config state ancestor finalizedState +
        (pinDeepCoreCharge config preset (pinDepth state finalizedState)
            (pinCohort state finalizedState) (pinCarryExcess (config := config) finalizedState) +
          pinTurnover state pq) := by
  have shallow : ¬ (.pq ≤ fork ∧ pinDepth state finalizedState ≤ 4) :=
    fun both => Nat.not_le_of_lt deep both.2
  rw [pinReserve, ite_eq_right shallow, ite_eq_left ⟨pq, guarded⟩]
  simp only [pinCoreReserve, pq, Nat.not_le_of_lt deep, guarded, ↓reduceDIte, ↓reduceIte]

/-- Before PQ, the pin reserve contains the sum of its named terms. -/
theorem pinTerms_total_le_pinReserve_of_lt_pq (early : fork < .pq) (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).total ≤
      pinReserve config state ancestor finalizedState :=
  (pinReserve_of_lt_pq early config state ancestor finalizedState).ge

/-- The pin reserve contains the quorum reserve. -/
theorem quorumReserve_le_pinReserve (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    quorumReserve config state ancestor ≤ pinReserve config state ancestor finalizedState := by
  rw [pinReserve]
  refine Nat.le_trans ?_ (Nat.le_add_right _ (pinCoreReserve config state finalizedState))
  split
  · unfold pinCallAllowance
    have := Nat.le_max_left (quorumReserve config state ancestor)
      (pinMoveCharge config state finalizedState)
    omega
  · split
    · unfold pinDeepAllowance
      have := Nat.le_max_left (quorumReserve config state ancestor)
        (pinDeepWeightedEnds (pinCallParts config state finalizedState)
          (pinDepth state finalizedState))
      omega
    · unfold PinTerms.total pinTerms
      dsimp only
      exact Nat.le_add_right _ _

end EthLib.Consensus.Models.Network
