module

public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.StakeFall.RunPath
import Batteries.Data.UInt

/-!
# Proofs: from PQ, over any number of epochs, a fall in effective balance is booked

The window runs from a state `R` to a later state `y`, each within its hysteresis bands.

Along it, the replay books each move of a balance as a credit or a debit (`run_level`).

Rounding and hysteresis do not compound over the epochs: each end adds one band.

At `R` the effective balance lies at most the downward band above the balance.

At `y`, below its cap, the balance lies at most the upward band above the effective balance.

So a fall in effective balance is at most the debits less the credits, plus the two bands.

The ledger is exact: each event's net move at a position is its credit less its debit.

The debits are within three parts, a proved upper bound (`debits_le`), not an exact split.

The parts are penalties, queued partial withdrawals, and the other debits.

The other debits are the validator sweep's payouts, including full withdrawals of exited validators.

They also hold the excess a switch to compounding queues again, and consolidation-source transfers.

A credit that the sweep pays away above the cap appears on both sides.

It is a credit, and its payout is an other debit, so the other debits do not inflate the net fall.

`window_fall_charged` drops the other debits and the credits, for a validator active at `y`.

Its activity at `y` rules out a full withdrawal by the sweep.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From PQ, an effective balance is its opening one, or funded by the floor and the charges.

The floor is the smaller of the balance and the cap.

Only penalties and queued partial withdrawals can lower that floor after the change.

At `y` the validator cannot withdraw in full. It may have exited, unless it is slashed.

No late registration may be able to take it, as `run_floor_of_withdrawable` asks. -/
theorem run_effective_le_level_of_withdrawable {g R z y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R`, then to `z`, then to `y`.
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    -- The state `R` is at Izar or later, the preset orders its caps, and the registry of `y` fits.
    (pq : .pq ≤ R.fork) (caps : CapOrder preset) (within : y.state.RegistryWithinLimit)
    -- The position `i` is in the registry of `R`.
    {i : Nat} (inside : i < R.state.validators.data.size)
    -- At `y` the validator at `i` cannot withdraw yet, and if it is slashed it has not exited yet.
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch))
    -- No late registration can take the balance of the validator at `i` of `R`.
    (underived : ∀ v, R.state.validators.data[i]? = some v → Unclaimable v)
    -- The current epoch of `z` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The run from `R` to `z` replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : pre.balanceEvents high = .ok events) :
    -- The effective balance at `z` is at most the one at `R`, or the floor at `z` plus the charges.
    effectiveAt z i ≤ max (effectiveAt R i)
      (min (actualBalanceAt z i) (capAt z i) + charged i events) := by
  induction pre generalizing events with
  | nil => exact Nat.le_max_left _ _
  | @snoc m u pre step ih =>
    have forkM := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    rcases step_effective step forkM insideM with same | funded
    · -- The step keeps the effective balance, and the floor falls only by the step's charges.
      have epoch := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
      have covered : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
      simp only [Run.balanceEvents, bind_ok_iff, covered, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at replayed
      obtain ⟨earlier, earlierOk, added, addedOk, rfl⟩ := replayed
      have prior := ih ((Run.nil.snoc step).append after) covered earlierOk
      have floor := run_floor_of_withdrawable genesis (history.append pre) (Run.nil.snoc step)
        after forkM caps within insideM unwithdrawn (fun v found => by
          obtain ⟨start, atStart⟩ : ∃ start, R.state.validators.data[i]? = some start :=
            ⟨_, Array.getElem?_eq_getElem inside⟩
          exact (underived start atStart).of_run pre (Nat.le_trans (by decide) pq) atStart found)
        (Nat.le_refl _) cover (events := added)
        (by simp [Run.balanceEvents, covered, addedOk, bind, Except.bind, pure, Except.pure])
      rw [charged_append]
      omega
    · -- The step sets the effective balance within the floor.
      exact Nat.le_trans funded (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))

/-- `run_effective_le_level_of_withdrawable` for a stayer, which exits after the epoch of `y`.

At `R` every unslashed holder of a derived key has exited, as `run_floor` asks. -/
theorem run_effective_le_level {g R z y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R`, then to `z`, then to `y`.
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    -- The state `R` is at Izar or later, the preset orders its caps, and the registry of `y` fits.
    (pq : .pq ≤ R.fork) (caps : CapOrder preset) (within : y.state.RegistryWithinLimit)
    -- The position `i` is in the registry of `R`.
    {i : Nat} (inside : i < R.state.validators.data.size)
    -- At `y` the validator at `i` has not exited yet.
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    -- At `R` each unslashed holder of a derived key has exited.
    (derivedExited : DerivedKeysExited R.state)
    -- The current epoch of `z` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The run from `R` to `z` replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : pre.balanceEvents high = .ok events) :
    -- The effective balance at `z` is at most the one at `R`, or the floor at `z` plus the charges.
    effectiveAt z i ≤ max (effectiveAt R i)
      -- The charges are the penalties and the partial withdrawals of `i`.
      (min (actualBalanceAt z i) (capAt z i) + (penalties i events + partials i events)) := by
  rw [← charged_eq]
  have orderedY := ((history.append (pre.append after)).invariant genesis.invariant).exitsOrdered
  exact run_effective_le_level_of_withdrawable genesis history pre after pq caps within inside
    (fun w read => ⟨UInt64.lt_of_lt_of_le (stays w read)
      (orderedY w (Array.mem_of_getElem? read)), fun _ => stays w read⟩)
    (fun v found => derivedExited.unclaimable found (UInt64.lt_of_le_of_lt
      (currentEpoch_le_of_chainSteps (pre.append after).chainSteps)
      (exit_after (pre.append after) pq stays found)))
    cover replayed

/-- What recorded passes take from position `i` beyond penalties and queued partial withdrawals.

These are the validator sweep's payouts, including full withdrawals of exited validators.

A fully withdrawable validator can be swept to zero, so these can be its whole balance.

They also hold the excess a switch to compounding queues again, and consolidation-source transfers.
-/
def otherDebits (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => debitAt i e - penaltyFall i e - partialPaid i e).sum

/-- The debits are within the penalties, the queued partial withdrawals and the other debits. -/
theorem debits_le (i : Nat) (events : List (BalanceEvent preset)) :
    debits i events ≤ penalties i events + partials i events + otherDebits i events := by
  induction events with
  | nil => simp [debits, penalties, partials, otherDebits]
  | cons e rest ih =>
    simp only [debits, penalties, partials, otherDebits, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The constant of the window: the downward band and the upward band. -/
def windowTerm (preset : Preset) : Nat :=
  preset.downwardBand + preset.upwardBand

/-- Within its bands, an effective balance lies at most the downward band above the balance. -/
theorem effectiveAt_le_of_hysteresis {s : ForkedBeaconState preset} (held : Hysteresis s.state)
    (matched : BalancesMatch s.state) (i : Nat) :
    effectiveAt s i ≤ actualBalanceAt s i + preset.downwardBand := by
  cases found : s.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨b, owned⟩ : ∃ b, s.state.balances.data[i]? = some b := by
      refine ⟨_, Array.getElem?_eq_getElem ?_⟩
      unfold BalancesMatch at matched
      omega
    have band := held.down i v b found owned
    simp only [effectiveAt, actualBalanceAt, found, owned, Option.map_some, Option.getD_some]
    exact band

/-- Within its bands and below its cap, a balance is at most the effective one and the upward band.
-/
theorem actualBalanceAt_le_of_hysteresis {s : ForkedBeaconState preset}
    (held : Hysteresis s.state) (matched : BalancesMatch s.state) {i : Nat}
    (below : effectiveAt s i < capAt s i) :
    actualBalanceAt s i ≤ effectiveAt s i + preset.upwardBand := by
  cases found : s.state.validators.data[i]? with
  | none => simp [capAt, found] at below
  | some v =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨b, owned⟩ : ∃ b, s.state.balances.data[i]? = some b := by
      refine ⟨_, Array.getElem?_eq_getElem ?_⟩
      unfold BalancesMatch at matched
      omega
    simp only [effectiveAt, capAt, found, Option.map_some, Option.getD_some] at below
    have band := held.up i v b found owned (UInt64.lt_iff_toNat_lt.mpr below)
    simp only [effectiveAt, actualBalanceAt, found, owned, Option.map_some, Option.getD_some]
    exact band

/-- On a run from genesis that ends before Izar, an effective balance is within its cap.

From Izar `Run.effectiveBalance_le_maxEffectiveBalance` bounds it by the stored maximum. -/
theorem effectiveAt_le_capAt {g s : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (reach : Run config checks g s)
    (caps : CapOrder preset) (early : s.fork < .izar) (i : Nat) :
    effectiveAt s i ≤ capAt s i := by
  cases found : s.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have bound := reach.effectiveBalance_capped_of_lt_pq genesis caps early v
      (Array.mem_of_getElem? found)
    simpa [effectiveAt, capAt, found] using UInt64.le_iff_toNat_le.mp bound

/-- Along a run that ends before Izar, a cap only rises.

From Izar it stays (`Run.capAt_eq_of_izar`). -/
theorem capAt_mono {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (caps : CapOrder preset) (early : y.fork < .izar) (i : Nat) : capAt x i ≤ capAt y i := by
  cases found : x.state.validators.data[i]? with
  | none => simp [capAt, found]
  | some v =>
    have earlyX : x.fork < .izar :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
    obtain ⟨w, foundW, mono⟩ := run.validatorCap_mono caps
      (fun _ late => absurd late (Nat.not_le_of_lt early)) i v found
    rw [capBoundAt_of_lt_izar earlyX, capBoundAt_of_lt_izar early] at mono
    simpa [capAt, found, foundW] using UInt64.le_iff_toNat_le.mp mono

/-! ## One validator -/

/-- From PQ, over any number of epochs, the fall of an effective balance is booked, up to two bands.

The window runs from `R` to `y`, each within its hysteresis bands, and its events cover every step.

Take a position whose effective balance at `y` is below its cap there.

Its effective balance at `R`, plus what the window credits it, is at most four amounts.

They are its effective balance at `y`, its penalties, its partials and its other debits.

On top come the downward band and the upward band.

No term grows with the number of epochs. -/
theorem window_fall {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    {events : List (BalanceEvent preset)}
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    {i : Nat} (below : effectiveAt y i < capAt y i) :
    effectiveAt R i + credits i events ≤
      effectiveAt y i + penalties i events + partials i events + otherDebits i events +
        windowTerm preset := by
  have ledger := run_level seg pq (by omega) replayed i
  have matchedR := (history.invariant genesis.invariant).balancesMatch
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have down := effectiveAt_le_of_hysteresis atR matchedR i
  have up := actualBalanceAt_le_of_hysteresis atY matchedY below
  have split := debits_le i events
  unfold windowTerm
  omega

/-- Before Izar, a position whose effective balance ends at its cap has not fallen.

Its cap only rises there. -/
theorem window_fall_at_cap {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (caps : CapOrder preset)
    (early : y.fork < .izar) {i : Nat} (atCap : capAt y i ≤ effectiveAt y i) :
    effectiveAt R i ≤ effectiveAt y i :=
  (effectiveAt_le_capAt genesis history caps
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps seg.chainSteps) early) i).trans
      ((capAt_mono seg caps early i).trans atCap)

/-- From PQ, a position rises by at most its credits, the two bands and its opening surplus.

It may start at its cap or enter the registry after `R`, unlike in `window_rise`. -/
theorem window_rise_charged {R y : ForkedBeaconState preset} (seg : Run config checks R y)
    (pq : .pq ≤ R.fork) (matchedR : BalancesMatch R.state) (matchedY : BalancesMatch y.state)
    (bands : preset.IncrementWithinUpwardBand) (atY : Hysteresis y.state)
    {events : List (BalanceEvent preset)}
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events) (i : Nat) :
    effectiveAt y i ≤ effectiveAt R i + credits i events + windowTerm preset +
      openingSurplusAt R i := by
  unfold windowTerm
  by_cases inside : i < R.state.validators.data.size
  · have rise := run_rise .nil seg pq matchedR bands (by omega) rfl replayed inside
    rw [List.nil_append] at rise
    omega
  · have ledger := run_level seg pq (by omega) replayed i
    have down := effectiveAt_le_of_hysteresis atY matchedY i
    have outside : R.state.balances.data.size ≤ i := by rw [matchedR]; omega
    have zero : actualBalanceAt R i = 0 := by
      simp [actualBalanceAt, Array.getElem?_eq_none outside]
    omega

/-- From PQ, over any number of epochs, the rise of an effective balance is booked, up to two bands.

Take a position whose effective balance at `R` is below its cap there.

Its effective balance at `y`, plus what the window debits it, is at most three amounts.

They are its effective balance at `R`, what the window credits it, and the two bands. -/
theorem window_rise {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    {events : List (BalanceEvent preset)}
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    {i : Nat} (below : effectiveAt R i < capAt R i) :
    effectiveAt y i + debits i events ≤
      effectiveAt R i + credits i events + windowTerm preset := by
  have ledger := run_level seg pq (by omega) replayed i
  have matchedR := (history.invariant genesis.invariant).balancesMatch
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have down := effectiveAt_le_of_hysteresis atY matchedY i
  have up := actualBalanceAt_le_of_hysteresis atR matchedR below
  unfold windowTerm
  omega

/-- Before Izar, a position at its cap at `R` rises by at most the rise of its cap.

A cap rises when a switch to compounding credentials raises it from the activation balance.

That switch queues the balance above the activation balance again, which returns as a credit. -/
theorem window_rise_at_cap {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (caps : CapOrder preset)
    (early : y.fork < .izar) {i : Nat} (atCap : capAt R i ≤ effectiveAt R i) :
    effectiveAt y i ≤ effectiveAt R i + (capAt y i - capAt R i) := by
  have capped := effectiveAt_le_capAt genesis (history.append seg) caps early i
  have mono := capAt_mono seg caps early i
  omega

/-- From PQ, a validator active at `y` falls by its penalties and partials, up to two bands.

Neither its credits nor its other debits enter.

The smaller of its balance and its cap at `R` falls only by penalties and partials (`run_floor`).

The sweep pays only above the cap, which stays along the run.

A consolidation source pays only once it has exited.

At `R` the effective balance is within that floor, the downward band and the sweep excess.

The excess is not zero only if the effective balance at `R` exceeds its cap.

At `y` the effective balance is at least the floor less the upward band, or at least its cap.

The registry at `y` must be within its limit, as the sweep reads it.

At `R` every holder of a derived key has exited, as `run_floor` asks. -/
theorem window_fall_charged {g R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R` and on to `y`, and `R` is at Izar or later.
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    -- The preset orders its caps, and both `R` and `y` are within the bands of hysteresis.
    (caps : CapOrder preset) (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    -- At `R` each unslashed holder of a derived key has exited.
    (derivedExited : DerivedKeysExited R.state)
    -- The position `i` is in the registry of `R`, and it is active at `y`.
    {i : Nat} (inside : i < R.state.validators.data.size) (stays : activeAt y i) :
    -- The effective balance at `i` falls from `R` to `y` by at most the charges below.
    effectiveAt R i ≤
      -- They are its penalties, its partials, the window term and its sweep excess at `R`.
      effectiveAt y i + penalties i events + partials i events + windowTerm preset +
        openingSweepExcessAt R i := by
  have exits : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.exitEpoch := fun w read => by
    simp only [activeAt, read, Option.any_some, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at stays
    exact stays.2
  have floor := run_floor genesis history seg .nil pq caps within inside exits derivedExited
    (Nat.le_refl _) (by omega) replayed
  rw [charged_eq] at floor
  have matchedR := (history.invariant genesis.invariant).balancesMatch
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have down := effectiveAt_le_of_hysteresis atR matchedR i
  have opening := opening_floor (Nat.le_trans (by decide) pq) down
  unfold windowTerm
  by_cases below : effectiveAt y i < capAt y i
  · have up := actualBalanceAt_le_of_hysteresis atY matchedY below
    omega
  · omega

/-! ## A set of validators -/

/-- The members of `S` whose effective balance is lower at `y` than at `R`. -/
def fallersIn (S : Finset Nat) (R y : ForkedBeaconState preset) : Finset Nat :=
  S.filter fun i => effectiveAt y i < effectiveAt R i

/-- The members of `S` whose effective balance is higher at `y` than at `R`, below their cap at `R`.
-/
def risersIn (S : Finset Nat) (R y : ForkedBeaconState preset) : Finset Nat :=
  S.filter fun i => effectiveAt R i < effectiveAt y i ∧ effectiveAt R i < capAt R i

/-- The members of `S` whose effective balance is higher at `y` than at `R`, at their cap at `R`.
-/
def cappedRisersIn (S : Finset Nat) (R y : ForkedBeaconState preset) : Finset Nat :=
  S.filter fun i => effectiveAt R i < effectiveAt y i ∧ ¬ effectiveAt R i < capAt R i

/-- A sum over a set splits into the members that pass a test and those that do not. -/
private theorem sum_split (S : Finset Nat) (p : Nat → Prop) [DecidablePred p] (f : Nat → Nat) :
    ∑ i ∈ S, f i = ∑ i ∈ S.filter p, f i + ∑ i ∈ S.filter (fun i => ¬ p i), f i :=
  (Finset.sum_filter_add_sum_filter_not S p f).symm

/-- From PQ, over any number of epochs, the total fall of a set is booked, up to two bands each.

The total effective balance of `S` at `R` is at most five amounts, less the credits below the cap.

They are its total at `y`, and its fallers' penalties and queued partial withdrawals.

The other debits and the credits enter only for the fallers that end below their cap.

A faller that ends at its cap must be active at `y`, and adds its sweep excess at `R`.

Its credits do not enter: they can stay above a lowered cap, where the effective balance ends.

Each faller adds the two bands once, whatever the number of epochs.

At `R` every holder of a derived key has exited, as `run_floor` asks. -/
theorem window_fall_sum {g R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R` and on to `y`, and `R` is at Izar or later.
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    -- The preset orders its caps, and both `R` and `y` are within the bands of hysteresis.
    (caps : CapOrder preset) (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    -- At `R` each unslashed holder of a derived key has exited, and `S` is a set of positions.
    (derivedExited : DerivedKeysExited R.state) (S : Finset Nat)
    -- Each faller of `S` that is at its cap at `y` is active at `y`.
    (members : ∀ i ∈ fallersIn S R y, capAt y i ≤ effectiveAt y i → activeAt y i) :
    -- On the left: the balances of `S` at `R`, and the credits of fallers below their cap at `y`.
    ∑ i ∈ S, effectiveAt R i +
        ∑ i ∈ fallersIn S R y, (if effectiveAt y i < capAt y i then credits i events else 0) ≤
      -- They are at most the balances of `S` at `y` and the charges of the fallers.
      ∑ i ∈ S, effectiveAt y i +
        -- Each faller pays its penalties, its partials, and its other debits or its sweep excess.
        ∑ i ∈ fallersIn S R y, (penalties i events + partials i events +
          (if effectiveAt y i < capAt y i then otherDebits i events
            else openingSweepExcessAt R i)) +
        -- Each faller also pays the window term.
        windowTerm preset * (fallersIn S R y).card := by
  have fallen : ∑ i ∈ fallersIn S R y,
        (effectiveAt R i + (if effectiveAt y i < capAt y i then credits i events else 0)) ≤
      ∑ i ∈ fallersIn S R y, (effectiveAt y i + (penalties i events + partials i events +
        (if effectiveAt y i < capAt y i then otherDebits i events
          else openingSweepExcessAt R i)) + windowTerm preset) :=
    Finset.sum_le_sum fun i member => by
      have lower := (Finset.mem_filter.mp member).2
      split
      · next below =>
        have one := window_fall genesis history seg pq atR atY replayed below
        omega
      · next atCap =>
        have inside : i < R.state.validators.data.size := by
          by_contra outside
          have : effectiveAt R i = 0 := by
            simp [effectiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)]
          omega
        have one := window_fall_charged genesis history seg pq caps atR atY within replayed
          derivedExited inside (members i member (Nat.le_of_not_lt atCap))
        omega
  have kept : ∑ i ∈ S.filter (fun i => ¬ effectiveAt y i < effectiveAt R i), effectiveAt R i ≤
      ∑ i ∈ S.filter (fun i => ¬ effectiveAt y i < effectiveAt R i), effectiveAt y i :=
    Finset.sum_le_sum fun i member => Nat.le_of_not_lt (Finset.mem_filter.mp member).2
  rw [Finset.sum_add_distrib] at fallen
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at fallen
  rw [sum_split S (fun i => effectiveAt y i < effectiveAt R i) (effectiveAt R),
    sum_split S (fun i => effectiveAt y i < effectiveAt R i) (effectiveAt y)]
  unfold fallersIn
  unfold fallersIn at fallen
  rw [Nat.mul_comm] at fallen
  omega

/-- From PQ, over any number of epochs, the total rise of a set is booked, up to two bands each.

The total effective balance of `S` at `y` is at most four amounts.

They are its total at `R`, the credits of its risers, and two bands for each riser.

The fourth is the opening surplus of the risers that start at their cap.

The left side also holds the debits of the risers that start below their cap. -/
theorem window_rise_sum {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (bands : preset.IncrementWithinUpwardBand)
    (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    {events : List (BalanceEvent preset)}
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    (S : Finset Nat) :
    ∑ i ∈ S, effectiveAt y i + ∑ i ∈ risersIn S R y, debits i events ≤
      ∑ i ∈ S, effectiveAt R i + ∑ i ∈ risersIn S R y, credits i events +
        ∑ i ∈ cappedRisersIn S R y, (credits i events + openingSurplusAt R i) +
        windowTerm preset * ((risersIn S R y).card + (cappedRisersIn S R y).card) := by
  have risen : ∑ i ∈ risersIn S R y, (effectiveAt y i + debits i events) ≤
      ∑ i ∈ risersIn S R y, (effectiveAt R i + credits i events + windowTerm preset) :=
    Finset.sum_le_sum fun i member =>
      window_rise genesis history seg pq atR atY replayed (Finset.mem_filter.mp member).2.2
  have capped : ∑ i ∈ cappedRisersIn S R y, effectiveAt y i ≤
      ∑ i ∈ cappedRisersIn S R y,
        (effectiveAt R i + (credits i events + openingSurplusAt R i) + windowTerm preset) :=
    Finset.sum_le_sum fun i _ => by
      have one := window_rise_charged seg pq (history.invariant genesis.invariant).balancesMatch
        ((history.append seg).invariant genesis.invariant).balancesMatch bands atY replayed i
      omega
  have kept : ∑ i ∈ S.filter (fun i => ¬ effectiveAt R i < effectiveAt y i), effectiveAt y i ≤
      ∑ i ∈ S.filter (fun i => ¬ effectiveAt R i < effectiveAt y i), effectiveAt R i :=
    Finset.sum_le_sum fun i member => Nat.le_of_not_lt (Finset.mem_filter.mp member).2
  -- The risers split into those below their cap at `R` and those at it.
  have splitRisers (f : Nat → Nat) :
      ∑ i ∈ S.filter (fun i => effectiveAt R i < effectiveAt y i), f i =
        ∑ i ∈ risersIn S R y, f i + ∑ i ∈ cappedRisersIn S R y, f i := by
    rw [sum_split (S.filter fun i => effectiveAt R i < effectiveAt y i)
      (fun i => effectiveAt R i < capAt R i) f, Finset.filter_filter, Finset.filter_filter]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at risen
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at capped
  rw [sum_split S (fun i => effectiveAt R i < effectiveAt y i) (effectiveAt R),
    sum_split S (fun i => effectiveAt R i < effectiveAt y i) (effectiveAt y),
    splitRisers (effectiveAt R), splitRisers (effectiveAt y)]
  rw [Nat.mul_comm] at risen capped
  rw [Nat.mul_add]
  omega

/-- From PQ, a set active at `y` falls by its fallers' penalties and partials, two bands each.

Each faller also adds its sweep excess at `R`.

Neither credits nor other debits enter: this is the form for the stayers of a core.

At `R` every holder of a derived key has exited, as `run_floor` asks. -/
theorem window_fall_charged_sum {g R y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R` and on to `y`, and `R` is at Izar or later.
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    -- The preset orders its caps, and both `R` and `y` are within the bands of hysteresis.
    (caps : CapOrder preset) (atR : Hysteresis R.state) (atY : Hysteresis y.state)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    -- The run from `R` to `y` replays to the balance events `events`.
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    -- At `R` each unslashed holder of a derived key has exited, and `S` is a set of positions.
    (derivedExited : DerivedKeysExited R.state) (S : Finset Nat)
    -- Each member of `S` is in the registry of `R` and active at `y`.
    (members : ∀ i ∈ S, i < R.state.validators.data.size ∧ activeAt y i) :
    -- The effective balances of `S` fall from `R` to `y` by at most the charges of its fallers.
    ∑ i ∈ S, effectiveAt R i ≤
      ∑ i ∈ S, effectiveAt y i +
        -- Each faller pays its penalties and its partials.
        ∑ i ∈ fallersIn S R y, (penalties i events + partials i events) +
        -- Each faller also pays the window term and its sweep excess at `R`.
        windowTerm preset * (fallersIn S R y).card +
        ∑ i ∈ fallersIn S R y, openingSweepExcessAt R i := by
  have fallen : ∑ i ∈ fallersIn S R y, effectiveAt R i ≤
      ∑ i ∈ fallersIn S R y,
        (effectiveAt y i + (penalties i events + partials i events) + windowTerm preset +
          openingSweepExcessAt R i) :=
    Finset.sum_le_sum fun i member => by
      obtain ⟨inS, -⟩ := Finset.mem_filter.mp member
      have one := window_fall_charged genesis history seg pq caps atR atY within replayed
        derivedExited (members i inS).1 (members i inS).2
      omega
  have kept : ∑ i ∈ S.filter (fun i => ¬ effectiveAt y i < effectiveAt R i), effectiveAt R i ≤
      ∑ i ∈ S.filter (fun i => ¬ effectiveAt y i < effectiveAt R i), effectiveAt y i :=
    Finset.sum_le_sum fun i member => Nat.le_of_not_lt (Finset.mem_filter.mp member).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at fallen
  rw [sum_split S (fun i => effectiveAt y i < effectiveAt R i) (effectiveAt R),
    sum_split S (fun i => effectiveAt y i < effectiveAt R i) (effectiveAt y)]
  unfold fallersIn at fallen ⊢
  rw [Nat.mul_comm] at fallen
  omega

/-! ## The controls

`sweep_witness_lowered` shows why the sweep's payout is a debit.

A compounding validator at 2,048 ETH of balance and effective balance gets a top-up of 10 ETH.

Its effective balance is at its cap, so the sweep pays the 10 ETH back.

A queued partial withdrawal of 10 ETH matures after that sweep and is paid in a later payload.

Within one payload the queued partial withdrawals precede the sweep.

It leaves 2,038 ETH, and the update lowers the effective balance to 2,038 ETH.

Over that window, penalties and queued partial withdrawals less credits are 0, but it fell 10 ETH.

`window_witness_kept` shows that the two bands are tight.

At `R` a validator has 64 ETH of effective balance over 63.75 ETH of balance.

The update keeps it (`residual_witness_kept`).

A partial of 0.750000001 ETH leaves 62.999999999 ETH, then 62 ETH (`residual_witness_lowered`).

Then a block pays a separately matured partial of 0.749999999 ETH, which leaves 62.25 ETH.

At the next epoch transition an already eligible deposit of 1 ETH is credited first.

The effective-balance updates come after it in that transition, and read 63.25 ETH.

That is 62 ETH and the upward band, so the update keeps 62 ETH.

The fall is 2 ETH against 0.5 ETH of debits less credits: the two bands exactly.

The order matters: a top-up credited at an earlier transition shows the update 63.999999999 ETH.

That raises 62 ETH to 63 ETH before the partial is paid.

The validator is an old, non-legacy compounding key, active and unexited, outside the attesting set.

So it takes no rewards or other debits in between.

It books its partial withdrawals in advance, with distinct maturities.

That is `pq/beacon-chain.md:2751-2789` at b4a00e5ab.

Each is paid in full once mature, as 32 ETH of activation balance leaves excess enough.

That is `electra/beacon-chain.md:1393-1405` at b4a00e5ab.

The deposit needs enough deposit churn and finality to be applied at that transition.

Both controls check arithmetic and the update's results, not reached runs.
-/

/-- At 2,038 ETH of balance, the update lowers 2,048 ETH to 2,038 ETH. -/
theorem sweep_witness_lowered :
    updatedEffectiveBalance Preset.mainnet 2048000000000 2038000000000 2048000000000 =
      .ok 2038000000000 := by
  rfl

/-- The swept witness falls 10 ETH, more than its charges less its credits and the two bands. -/
theorem sweep_witness_exceeds :
    10000000000 - 10000000000 + windowTerm Preset.mainnet < 2048000000000 - 2038000000000 := by
  decide

/-- At the upward band's edge, the update keeps 62 ETH. -/
theorem window_witness_kept :
    updatedEffectiveBalance Preset.mainnet 2048000000000 63250000000 62000000000 =
      .ok 62000000000 := by
  rfl

/-- The window witness falls by its debits less its credits and exactly the two bands. -/
theorem window_witness_tight :
    64000000000 - 62000000000 =
      (1500000000 - 1000000000) + windowTerm Preset.mainnet ∧
    63750000000 - 1500000000 + 1000000000 = 63250000000 := by
  decide

/-- The mainnet one-time term of a core: 7,168 validators at 1.5 ETH, 10,752 ETH.

It replaces the per-epoch residual of up to 10,559.999991552 ETH (`residualPerEpoch_mainnet`). -/
theorem windowTerm_core_mainnet :
    windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat = 10752000000000 := by
  decide

end EthLib.Consensus.StakeFall
