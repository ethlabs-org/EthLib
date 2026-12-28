module

public import EthLib.Consensus.Proofs.Transition.SlashingAssessment
public import EthLib.Consensus.Proofs.Transition.JustificationCoreReads
public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Proofs: a slashed third of a full core, and slashed members that block justification

On mainnet take a full core of 7,168 members at 2,048 ETH, and slash a third of it in epoch `s`.

A third is the smallest set whose loss blocks justification, `CORE_SIZE / 3 + 1`: 2,390 members.

Only that third is in the vector, so `3 S` is just over the stake of the core.

With the full core and the orbit at the charge, the charge per increment is near the core's share.

That is about 87.5% with an orbit at 2,048 ETH, and about 99.8% with one at 32 ETH.

With the 32 ETH orbit the exit churn is 449 ETH an epoch.

On a fresh exit queue the third books 10,902 epochs, and its last member exits at `s + 10,906`.

That is within the bound of 12,031 epochs, with 505,403 ETH of exit stake to spare.

In that scenario, 449 ETH at booking, 897 members have exited by the first charge at `s + 4,096`.

With 512 ETH at booking, the 2,048 ETH orbit, 1,023 have.

If no one refills the exited seats and the other weights stay, the charge is a snapshot.

It is about 98.3% and 100% after 897 exits, and 100% after 1,023 with the heavy orbit.

None of these predicts balances after leak penalties.

From PQ a slashed member counts in its core's stake but cannot vote.

Let the current core hold at least two increments.

Then the current epoch is not justified while slashed members hold over a third of its stake.

The previous epoch's test needs its own bound on the tested core's unslashed stake.

A floor third does not block: 4,779 votes of 7,168 equal members meet the test.

A slashed member leaves the core no later than its exit epoch.

During a leak no one enters a nonempty core, so it stays exactly while it is active.

Once the slashed stake falls to a third, that obstruction ends; justification still needs votes.

Source: pq-orbit c9ff9d9a8.

There `process_slashings` and `compute_exit_epoch_and_update_churn` are in electra/beacon-chain.md.

The exit churn they read is that of gloas/beacon-chain.md (EIP-8061).

`compute_core_indices_and_update_churn` is in pq/beacon-chain.md.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {config : Config} {fork : Base.Fork}

/-! ## The exit queue, from its own fields -/

/-- An amount booked on the queue leaves by epoch `L` exactly when that epoch's churn covers it.

The queue opens at `max(earliest_exit_epoch, f)`, for the first exit epoch `f`.

There it has the full churn `C` when it opens a new epoch, and else `exit_balance_to_consume`.

Each later epoch up to `L` adds one churn. -/
theorem placeInChurnQueue_epoch_le_iff {E f C R X x l : UInt64}
    (computed : placeInChurnQueue { epoch := E, churnLeft := R } f C X =
      .ok { epoch := x, churnLeft := l }) (L : Nat) :
    x.toNat ≤ L ↔ (max E f).toNat ≤ L ∧
      X.toNat ≤ (if E < max E f then C else R).toNat + (L - (max E f).toNat) * C.toNat := by
  obtain ⟨placed, spent, tight⟩ := placeInChurnQueue_spend computed
  have placed := UInt64.le_iff_toNat_le.mp placed
  have tight : x.toNat = (max E f).toNat ∨ l.toNat < C.toNat :=
    tight.imp (congrArg UInt64.toNat) id
  generalize (if E < max E f then C else R).toNat = available at spent ⊢
  generalize (max E f).toNat = first at placed spent tight ⊢
  constructor
  · intro le
    have more : (x.toNat - first) * C.toNat ≤ (L - first) * C.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    exact ⟨by omega, by omega⟩
  · rintro ⟨firstLe, fits⟩
    rcases tight with same | small
    · omega
    · refine Nat.le_of_not_lt fun over => ?_
      have more : (L - first + 1) * C.toNat ≤ (x.toNat - first) * C.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at more
      omega

/-- Amounts booked in turn: the last leaves by epoch `L` exactly when the churn covers their sum.

The churn is counted from the queue's fields before the first amount. -/
theorem placeInChurnQueue_foldlM_epoch_le_iff {f C : UInt64} :
    ∀ {amounts : List UInt64} {E R x l : UInt64}, amounts ≠ [] →
      amounts.foldlM (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
          { epoch := E, churnLeft := R } = .ok { epoch := x, churnLeft := l } →
      ∀ L : Nat, x.toNat ≤ L ↔ (max E f).toNat ≤ L ∧
        (amounts.map UInt64.toNat).sum ≤
          (if E < max E f then C else R).toNat + (L - (max E f).toNat) * C.toNat
  | [], _, _, _, _, nonempty, _, _ => absurd rfl nonempty
  | [amount], E, R, x, l, _, computed, L => by
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at computed
    obtain ⟨⟨middle, middleLeft⟩, step, done⟩ := computed
    rw [Except.ok.injEq] at done
    cases done
    simpa using placeInChurnQueue_epoch_le_iff step L
  | amount :: next :: rest, E, R, x, l, _, computed, L => by
    rw [List.foldlM_cons] at computed
    obtain ⟨⟨middle, middleLeft⟩, step, folded⟩ := bind_ok_iff.mp computed
    have later := placeInChurnQueue_foldlM_epoch_le_iff (amounts := next :: rest)
      (List.cons_ne_nil _ _) folded L
    obtain ⟨placed, spent, -⟩ := placeInChurnQueue_spend step
    have first := placeInChurnQueue_epoch_le_iff step L
    -- After the first amount the queue is open at its epoch, with what that one left.
    have opened : max middle f = middle := by
      apply UInt64.toNat_inj.mp
      have below := UInt64.le_iff_toNat_le.mp placed
      rw [UInt64.toNat_max] at below ⊢
      omega
    rw [opened] at later
    simp only [UInt64.lt_irrefl, ↓reduceIte] at later
    rw [later, first]
    simp only [List.map_cons, List.sum_cons] at spent ⊢
    have placed := UInt64.le_iff_toNat_le.mp placed
    generalize ((next :: rest).map UInt64.toNat).sum = others at *
    generalize (if E < max E f then C else R).toNat = available at *
    generalize (max E f).toNat = start at *
    by_cases reached : middle.toNat ≤ L
    · have split : (L - start) * C.toNat =
          (middle.toNat - start) * C.toNat + (L - middle.toNat) * C.toNat := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [split]
      constructor
      · rintro ⟨⟨startLe, -⟩, othersLe⟩
        exact ⟨startLe, by omega⟩
      · rintro ⟨startLe, sumLe⟩
        exact ⟨⟨startLe, by omega⟩, by omega⟩
    · constructor
      · rintro ⟨⟨startLe, fits⟩, -⟩
        exact absurd (first.mpr ⟨startLe, fits⟩) reached
      · rintro ⟨startLe, sumLe⟩
        exact absurd (first.mpr ⟨startLe, by omega⟩) reached

/-! ## A slashed third of a full core, on mainnet -/

namespace SlashedThird

/-- The effective balance of a full member: `MAX_EFFECTIVE_BALANCE_ELECTRA`, 2,048 ETH. -/
def memberBalance : Nat := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- The stake of a full core: `CORE_SIZE` members at 2,048 ETH. -/
def coreStake : Nat := Config.mainnet.CORE_SIZE.toNat * memberBalance

/-- The stake of a third of the core: the smallest set whose loss blocks justification. -/
def thirdStake : Nat := (Config.mainnet.CORE_SIZE.toNat / 3 + 1) * memberBalance

/-- The stake of an orbit of `ORBIT_SIZE` members at 2,048 ETH. -/
def heavyOrbitStake : Nat := Config.mainnet.ORBIT_SIZE.toNat * memberBalance

/-- The stake of an orbit of `ORBIT_SIZE` members at `MIN_ACTIVATION_BALANCE`, 32 ETH. -/
def lightOrbitStake : Nat :=
  Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat

/-- The increment of effective balance, 1 ETH. -/
def increment : Nat := Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- The multiplier of the slashings from PQ, 3. -/
def multiplier : Nat := (parameters Preset.mainnet .pq).PROPORTIONAL_SLASHING_MULTIPLIER.toNat

/-- The members of the third that have exited by the first charge, `s + 4,096`, on a fresh queue.

This is the scenario with 449 ETH of exit churn at booking, the 32 ETH orbit. -/
def exitedByCharge : Nat := 897

/-- The same count with 512 ETH of exit churn at booking, the 2,048 ETH orbit. -/
def exitedByChargeHeavy : Nat := 1023

/-- The third is 2,390 members, and three times its stake is above the stake of the core. -/
theorem third_eq : Config.mainnet.CORE_SIZE.toNat / 3 + 1 = 2390 ∧
    coreStake < thirdStake * multiplier ∧ memberBalance = 2048 * 10 ^ 9 := by decide

/-- With an orbit at 2,048 ETH the charge is about 87.5%: the core is 7/8 of the attesting stake.

This reads the full core and orbit at the charge. -/
theorem charge_heavyOrbit :
    slashingPerIncrement increment (coreStake + heavyOrbitStake) thirdStake multiplier =
        875244140 ∧
      coreStake * 8 = (coreStake + heavyOrbitStake) * 7 := by decide

/-- With an orbit at 32 ETH the charge is about 99.81% per ETH.

The core is 448/449 of the attesting stake. -/
theorem charge_lightOrbit :
    slashingPerIncrement increment (coreStake + lightOrbitStake) thirdStake multiplier =
        998051224 ∧
      coreStake * 449 = (coreStake + lightOrbitStake) * 448 := by decide

/-- A snapshot: the 2,048 ETH orbit with the 897 exited members not replaced, about 98.3%.

The 897 exits are the scenario with 449 ETH of churn at booking. -/
theorem charge_heavyOrbit_unrefilled :
    slashingPerIncrement increment
        (coreStake - exitedByCharge * memberBalance + heavyOrbitStake) thirdStake multiplier =
      982864976 := by decide

/-- With the 32 ETH orbit and the 897 exited members not replaced, the stake falls below `3 S`.

So the charge is the whole effective balance. -/
theorem charge_lightOrbit_unrefilled :
    coreStake - exitedByCharge * memberBalance + lightOrbitStake ≤ thirdStake * multiplier ∧
      slashingPerIncrement increment
          (coreStake - exitedByCharge * memberBalance + lightOrbitStake) thirdStake multiplier =
        increment := by decide

/-- With the 2,048 ETH orbit at booking and at the charge, 1,023 exits, not replaced.

The stake falls below `3 S`, so the charge is the whole effective balance. -/
theorem charge_heavyOrbit_heavyChurn_unrefilled :
    coreStake - exitedByChargeHeavy * memberBalance + heavyOrbitStake ≤ thirdStake * multiplier ∧
      slashingPerIncrement increment
          (coreStake - exitedByChargeHeavy * memberBalance + heavyOrbitStake) thirdStake
          multiplier =
        increment := by decide

/-- The exit churn of Gloas for the attesting stake of each orbit: 449 ETH and 512 ETH. -/
theorem exitChurn :
    roundToIncrement Preset.mainnet (max Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        ((coreStake + lightOrbitStake).toUInt64 / Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS)) =
      .ok (449 * 10 ^ 9 : Nat).toUInt64 ∧
    roundToIncrement Preset.mainnet (max Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
        ((coreStake + heavyOrbitStake).toUInt64 / Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS)) =
      .ok (512 * 10 ^ 9 : Nat).toUInt64 := by
  simp only [roundToIncrement_ok_iff]
  decide

/-- The exit stake that may wait ahead of the third with all of it retained, at 449 ETH:

`12,027 · 449 ETH - 2,390 · 2,048 ETH = 505,403 ETH`. -/
theorem stakeAhead : 12027 * (449 * 10 ^ 9) = 2390 * memberBalance + 505403 * 10 ^ 9 := by decide

/-- Member `k` of the third, booked in turn after the first `k - 1` at churn `C`.

It leaves by epoch `L` exactly when that epoch's churn covers `k` members. -/
theorem member_exit_le_iff {f C E R x l : UInt64} {k : Nat} (positive : 0 < k)
    (computed : (List.replicate k Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA).foldlM
      (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
        { epoch := E, churnLeft := R } = .ok { epoch := x, churnLeft := l }) (L : Nat) :
    x.toNat ≤ L ↔ (max E f).toNat ≤ L ∧
      k * memberBalance ≤
        (if E < max E f then C else R).toNat + (L - (max E f).toNat) * C.toNat := by
  rw [placeInChurnQueue_foldlM_epoch_le_iff (by simpa using Nat.pos_iff_ne_zero.mp positive)
    computed L]
  simp [List.map_replicate, List.sum_replicate, memberBalance]

/-- On a fresh queue at 449 ETH, from `f = s + 5`, member `k` exits at `f + ⌈2,048 k / 449⌉ - 1`.

So the third books 10,902 epochs: its last member exits at `s + 10,906`, its first at `s + 9`.

Member `k` has exited by the first charge, `s + 4,096`, exactly when `k ≤ 897`.

Its charge is at `s + 4,096` exactly when `k ≤ 1,738`: then `x + W ≤ s + V`.

Every member is retained, the delay to its exit at most 12,031. -/
theorem freshQueue {s : Nat} {f C E R x l : UInt64} {k : Nat} (positive : 0 < k)
    -- The first exit epoch `f` is `s + 1 + MAX_SEED_LOOKAHEAD`.
    (first : f.toNat = s + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat)
    -- The churn is 449 ETH per epoch, and the queue starts at an epoch `E` before `f`.
    (churn : C.toNat = 449 * 10 ^ 9) (fresh : E < f)
    -- Placing `k` members of 2,048 ETH in the queue, in turn, leaves it at the epoch `x`.
    (computed : (List.replicate k Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA).foldlM
      (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
        { epoch := E, churnLeft := R } = .ok { epoch := x, churnLeft := l }) :
    -- Member 2,390 exits at `s + 10,906`, and member 1 at `s + 9`.
    (k = 2390 → x.toNat = s + 10906) ∧ (k = 1 → x.toNat = s + 9) ∧
      -- Member `k` exits by `s + 4,096` exactly when `k` is at most `exitedByCharge`.
      (x.toNat ≤ s + 4096 ↔ k ≤ exitedByCharge) ∧
      -- It is withdrawable by `s + EPOCHS_PER_SLASHINGS_VECTOR` exactly when `k ≤ 1,738`.
      (x.toNat + Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          s + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat ↔ k ≤ 1738) ∧
      -- Up to member 2,390, the delay to the exit is at most the retention bound.
      (k ≤ 2390 → x.toNat ≤ s + slashingRetentionBound Preset.mainnet Config.mainnet) := by
  have opened : max E f = f := by
    apply UInt64.toNat_inj.mp
    have below := UInt64.lt_iff_toNat_lt.mp fresh
    rw [UInt64.toNat_max]
    omega
  have exitIff := member_exit_le_iff positive computed
  simp only [opened, fresh, ↓reduceIte, churn, first] at exitIff
  have lookahead : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have vector : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have balance : memberBalance = 2048 * 10 ^ 9 := by decide
  rw [lookahead] at exitIff
  rw [balance] at exitIff
  rw [delay, vector, slashingRetentionBound_mainnet]
  unfold exitedByCharge
  -- Each bound on the exit epoch is a bound on the churn up to it.
  have atMost := fun L => (exitIff L)
  refine ⟨fun last => ?_, fun one => ?_, ?_, ?_, fun within => ?_⟩
  · subst last
    have high := (atMost (s + 10906)).mpr ⟨by omega, by omega⟩
    have low := mt (atMost (s + 10905)).mp (by omega)
    omega
  · subst one
    have high := (atMost (s + 9)).mpr ⟨by omega, by omega⟩
    have low := mt (atMost (s + 8)).mp (by omega)
    omega
  · rw [atMost (s + 4096)]
    omega
  · rw [show x.toNat + 256 ≤ s + 8192 ↔ x.toNat ≤ s + 7936 by omega, atMost (s + 7936)]
    omega
  · exact (atMost (s + 12031)).mpr ⟨by omega, by omega⟩

/-- On a fresh queue at 512 ETH, from `f = s + 5`, member `k` exits at `s + 4 + 4 k`.

So member `k` has exited by the first charge, `s + 4,096`, exactly when `k ≤ 1,023`.

Its charge is at `s + 4,096` exactly when `k ≤ 1,983`. -/
theorem freshQueue_heavy {s : Nat} {f C E R x l : UInt64} {k : Nat} (positive : 0 < k)
    -- The first exit epoch `f` is `s + 1 + MAX_SEED_LOOKAHEAD`.
    (first : f.toNat = s + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat)
    -- The churn is 512 ETH per epoch, and the queue starts at an epoch `E` before `f`.
    (churn : C.toNat = 512 * 10 ^ 9) (fresh : E < f)
    -- Placing `k` members of 2,048 ETH in the queue, in turn, leaves it at the epoch `x`.
    (computed : (List.replicate k Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA).foldlM
      (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
        { epoch := E, churnLeft := R } = .ok { epoch := x, churnLeft := l }) :
    -- Member `k` exits at `s + 4 + 4 * k`, by `s + 4,096` exactly up to `exitedByChargeHeavy`.
    x.toNat = s + 4 + 4 * k ∧ (x.toNat ≤ s + 4096 ↔ k ≤ exitedByChargeHeavy) ∧
      -- It is withdrawable by `s + EPOCHS_PER_SLASHINGS_VECTOR` exactly when `k ≤ 1,983`.
      (x.toNat + Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          s + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat ↔ k ≤ 1983) := by
  have opened : max E f = f := by
    apply UInt64.toNat_inj.mp
    have below := UInt64.lt_iff_toNat_lt.mp fresh
    rw [UInt64.toNat_max]
    omega
  have exitIff := member_exit_le_iff positive computed
  simp only [opened, fresh, ↓reduceIte, churn, first] at exitIff
  have lookahead : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have vector : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have balance : memberBalance = 2048 * 10 ^ 9 := by decide
  rw [lookahead, balance] at exitIff
  rw [delay, vector]
  unfold exitedByChargeHeavy
  have exact : x.toNat = s + 4 + 4 * k := by
    have high := (exitIff (s + 4 + 4 * k)).mpr ⟨by omega, by omega⟩
    have low := mt (exitIff (s + 3 + 4 * k)).mp (by omega)
    omega
  refine ⟨exact, ?_, ?_⟩ <;> omega

/-- On any queue at 449 ETH, from `f = s + 5`, the whole third is retained exactly when it fits.

It fits when the queue's fields leave room for it by epoch `s + 12,031`.

Let the queue be open at `E ≥ f` with `R` left there.

Then it fits when `(E + 1 - f) · 449 ETH - R ≤ 505,403 ETH`, the exit stake ahead of the third.

That form needs `R ≤ C`, which holds unless the churn fell since the queue was last booked. -/
theorem third_retained_iff {s : Nat} {f C E R x l : UInt64}
    -- The first exit epoch `f` is `s + 1 + MAX_SEED_LOOKAHEAD`.
    (first : f.toNat = s + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat)
    -- The churn is 449 ETH per epoch.
    (churn : C.toNat = 449 * 10 ^ 9)
    -- Placing 2,390 members of 2,048 ETH in the queue, in turn, leaves it at the epoch `x`.
    (computed : (List.replicate 2390 Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA).foldlM
      (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
        { epoch := E, churnLeft := R } = .ok { epoch := x, churnLeft := l }) :
    -- The delay to `x` is within the retention bound exactly when the two facts below hold.
    (x.toNat ≤ s + slashingRetentionBound Preset.mainnet Config.mainnet ↔
      -- The queue opens for the members by `s + 12,031`.
      (max E f).toNat ≤ s + 12031 ∧
        -- The balance of that epoch and the churn of the later ones cover the 2,390 members.
        2390 * memberBalance ≤ (if E < max E f then C else R).toNat +
          (s + 12031 - (max E f).toNat) * C.toNat) ∧
    -- Assume that the queue starts at `f` or later, with at most one churn left.
    (f ≤ E → R.toNat ≤ C.toNat →
      -- Then the delay is within the bound exactly when the inequality below holds.
      (x.toNat ≤ s + slashingRetentionBound Preset.mainnet Config.mainnet ↔
        -- The churn of the epochs from `f` to `E` is at most 505,403 ETH plus the balance left.
        (E.toNat + 1 - f.toNat) * (449 * 10 ^ 9) ≤ 505403 * 10 ^ 9 + R.toNat)) := by
  have exitIff := member_exit_le_iff (by decide) computed
  rw [slashingRetentionBound_mainnet]
  refine ⟨exitIff _, fun opened room => ?_⟩
  have openedMax : max E f = E := by
    apply UInt64.toNat_inj.mp
    have below := UInt64.le_iff_toNat_le.mp opened
    rw [UInt64.toNat_max]
    omega
  have notFresh : ¬ E < E := UInt64.lt_irrefl E
  rw [exitIff, openedMax]
  simp only [notFresh, ↓reduceIte, churn]
  have lookahead : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have balance : 2390 * memberBalance = 4894720000000000 := by decide
  have openedNat := UInt64.le_iff_toNat_le.mp opened
  rw [lookahead] at first
  rw [churn] at room
  rw [balance, show (449 * 10 ^ 9 : Nat) = 449000000000 from rfl,
    show (505403 * 10 ^ 9 : Nat) = 505403000000000 from rfl]
  -- The epochs ahead of the third and those left to the bound add up to 12,027.
  generalize hahead : E.toNat + 1 - f.toNat = ahead
  generalize hleft : s + 12031 - E.toNat = left
  constructor
  · rintro ⟨within, fits⟩
    omega
  · intro fits
    refine ⟨by omega, ?_⟩
    omega

/-- The last exit epoch and the churn left after booking the third, from a queue's fields. -/
def bookThird (f C E R : UInt64) : Except ArithError ChurnQueue :=
  (List.replicate 2390 Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA).foldlM
    (fun (queue : ChurnQueue) amount => placeInChurnQueue queue f C amount)
    { epoch := E, churnLeft := R }

/-- Whether a booking succeeded with a given last exit epoch and churn left. -/
def bookedAt (booked : Except ArithError ChurnQueue) (epoch left : UInt64) : Bool :=
  match booked with
  | .ok queue => queue.epoch == epoch && queue.churnLeft == left
  | .error _ => false

/-- Controls of the fold, at `s = 10`, `f = 15` and 449 ETH: the queue is computed in the kernel.

A fresh queue books the third with its last exit at `f + 10,901`, 278 ETH left.

With `E = f + 1,125` and `R = 171 ETH`, exactly 505,403 ETH wait ahead.

Then the last exit is `s + 12,031`, retained.

With one Gwei less in `R` it is `s + 12,032`, past the bound. -/
theorem foldControls :
    bookedAt (bookThird 15 449000000000 0 0) (15 + 10901) 278000000000 = true ∧
    bookedAt (bookThird 15 449000000000 (15 + 1125) 171000000000) (10 + 12031) 0 = true ∧
    bookedAt (bookThird 15 449000000000 (15 + 1125) 170999999999) (10 + 12032) 448999999999 =
      true ∧
    (1125 + 1) * 449 - 171 = 505403 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SlashedThird

/-! ## Slashed members block justification -/

/-- The stake of a core's members that are not slashed. -/
def unslashedCoreStake (state : BeaconState preset fork) (attestingSet : AttestingSet preset) :
    Nat :=
  stake (fun index => balanceAt state index.toNat)
    (attestingSet.core.data.toList.toFinset.filter fun index =>
      state.validators.data[index.toNat]?.any (!·.slashed) = true)

/-- The stake of a core's members that are slashed. -/
def slashedCoreStake (state : BeaconState preset fork) (attestingSet : AttestingSet preset) :
    Nat :=
  stake (fun index => balanceAt state index.toNat)
    (attestingSet.core.data.toList.toFinset.filter fun index =>
      state.validators.data[index.toNat]?.any (·.slashed) = true)

/-- A core's target voters are among its unslashed members. -/
theorem coreTargetStake_le_unslashedCoreStake (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (epoch : Epoch) (attestingSet : AttestingSet preset) :
    coreTargetStake state pq epoch attestingSet ≤ unslashedCoreStake state attestingSet := by
  unfold coreTargetStake unslashedCoreStake stake
  apply Finset.sum_le_sum_of_subset
  intro index member
  simp only [Finset.mem_filter] at member ⊢
  refine ⟨member.1, ?_⟩
  have voter := member.2
  unfold coreTargetVoter at voter
  simp only [Bool.and_eq_true] at voter
  exact voter.2

/-- A core's slashed and unslashed members weigh at most its stake together. -/
theorem slashed_add_unslashed_le (state : BeaconState preset fork)
    (attestingSet : AttestingSet preset) :
    slashedCoreStake state attestingSet + unslashedCoreStake state attestingSet ≤
      coreStake state attestingSet := by
  unfold slashedCoreStake unslashedCoreStake coreStake stake
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset
    intro index member
    rcases Finset.mem_union.mp member with inside | inside <;>
      exact (Finset.mem_filter.mp inside).1
  · rw [Finset.disjoint_left]
    intro index slashed unslashed
    have one := (Finset.mem_filter.mp slashed).2
    have two := (Finset.mem_filter.mp unslashed).2
    cases read : state.validators.data[index.toNat]? with
    | none => simp [read] at one
    | some validator => simp [read] at one two; simp [one] at two

/-- From PQ, no checkpoint is justified while the tested core's unslashed members hold too little.

That is less than two thirds of the current core's stake.

The current core must hold at least two increments. -/
theorem not_stepJustifies_of_unslashed (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (recent : Bool) {now tested : AttestingSet preset} {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (testedHeld : getAttestingSet state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok tested)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok balance)
    (large : 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ coreStake state now)
    (blocked : 3 * unslashedCoreStake state tested < 2 * coreStake state now) :
    ¬ StepJustifies state recent := by
  rw [stepJustifies_iff_of_two_increments_le pq recent nowHeld testedHeld totalOk balanceOk large]
  rintro ⟨-, passed⟩
  have voters := coreTargetStake_le_unslashedCoreStake pq state
    (if recent then getCurrentEpoch state else getPreviousEpoch state) tested
  omega

/-- From PQ, the current epoch is not justified while slashed members hold over a third of its core.

The stake is the current core's.

The current core must hold at least two increments: at one increment no votes still pass.

This rules out the current test only; the previous test needs `not_stepJustifies_of_unslashed`.
-/
theorem not_stepJustifies_current_of_slashed (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {now : AttestingSet preset} {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq (getCurrentEpoch state) = .ok balance)
    (large : 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ coreStake state now)
    (third : coreStake state now < 3 * slashedCoreStake state now) :
    ¬ StepJustifies state true := by
  have parts := slashed_add_unslashed_le state now
  exact not_stepJustifies_of_unslashed pq true nowHeld (by simpa using nowHeld) totalOk
    (by simpa using balanceOk) large (by omega)

/-- A floor third does not block.

With 7,168 equal members and 2,389 slashed, the other 4,779 voting meet `2 B ≤ 3 V`.

With 2,390 slashed, the other 4,778 do not.

So the slashed-stake obstruction ends below `CORE_SIZE / 3 + 1`; justification still needs votes.
-/
theorem slashedThird_votes_suffice :
    2 * (7168 * SlashedThird.memberBalance) ≤ 3 * (4779 * SlashedThird.memberBalance) ∧
      3 * (4778 * SlashedThird.memberBalance) < 2 * (7168 * SlashedThird.memberBalance) := by
  decide

/-! ## How long a slashed member stays in the core -/

/-- A slashed member of a core computed for an epoch was in the core before and is still active.

So the epoch is before its exit epoch: it leaves the core by then.

This is one computed update; outside a leak an entrant can displace it earlier.

The exit queue gives its scheduled exit, not necessarily its departure from the core. -/
theorem computeCoreIndicesAndUpdateChurn_slashed_mem {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch : Epoch} {core : List ValidatorIndex}
    (computed : computeCoreIndicesAndUpdateChurn config state pq epoch = .ok (after, core))
    {index : ValidatorIndex} (member : index ∈ core) {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator)
    (slashed : validator.slashed = true) :
    (∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      index ∈ previousSet.core.data.toList) ∧
    isActiveValidator validator epoch = true ∧ epoch < validator.exitEpoch := by
  unfold computeCoreIndicesAndUpdateChurn at computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  rcases (computeCoreIndicesFrom_spec computed).2.2 index member with candidate |
    ⟨previousEpoch, previousSet, read, previousEpochOk, previousOk, inPrevious, readOk, active⟩
  · obtain ⟨read, readOk, -, unslashed⟩ :=
      (getAttestingCandidates_spec candidatesOk).2 index candidate
    rw [found, Option.some.injEq] at readOk
    subst readOk
    simp [slashed] at unslashed
  · rw [found, Option.some.injEq] at readOk
    subst readOk
    refine ⟨⟨previousEpoch, previousSet, previousEpochOk, previousOk, inPrevious⟩, active, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.2

/-- During a leak a slashed member of the previous core stays exactly while it is active.

This is one computed update; over a leak of several epochs it stays until its exit epoch. -/
theorem computeCoreIndicesAndUpdateChurn_leak_slashed_mem_iff
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch previousEpoch : Epoch}
    {core : List ValidatorIndex} {previousSet : AttestingSet preset}
    (computed : computeCoreIndicesAndUpdateChurn config state pq epoch = .ok (after, core))
    (leak : inInactivityLeak state = .ok true)
    (previousEpochOk : liftArith (subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    {index : ValidatorIndex} (inPrevious : index ∈ previousSet.core.data.toList)
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    (slashed : validator.slashed = true) :
    index ∈ core ↔ isActiveValidator validator epoch = true := by
  refine ⟨fun member =>
    (computeCoreIndicesAndUpdateChurn_slashed_mem computed member found slashed).2.1,
    fun isActive => ?_⟩
  unfold computeCoreIndicesAndUpdateChurn at computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch', previousEpochOk', computed⟩ := bind_ok_iff.mp computed
  rw [previousEpochOk, Except.ok.injEq] at previousEpochOk'
  subst previousEpochOk'
  obtain ⟨previousSet', previousOk', computed⟩ := bind_ok_iff.mp computed
  rw [previousOk, Except.ok.injEq] at previousOk'
  subst previousOk'
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, activeMem⟩ := activeKept_spec activeOk
  obtain ⟨leak', leakOk, computed⟩ := bind_ok_iff.mp computed
  rw [leak, Except.ok.injEq] at leakOk
  subst leakOk
  -- The member is active, so the previous core keeps a member, and the leak keeps that core.
  have inActive : index ∈ active := (activeMem index).mpr ⟨inPrevious, validator, found, isActive⟩
  have nonempty : active.eraseDups ≠ [] := fun empty => by
    have := List.mem_eraseDups.mpr inActive
    rw [empty] at this
    simp at this
  have branch : (true && !(active.eraseDups.isEmpty)) = true := by
    simp [nonempty]
  simp only [branch, ↓reduceIte] at computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨-, rfl⟩ := computed
  refine List.mem_filter.mpr ⟨inPrevious, ?_⟩
  simp only [List.contains_iff_mem, List.mem_eraseDups]
  exact inActive

end EthLib.Consensus
