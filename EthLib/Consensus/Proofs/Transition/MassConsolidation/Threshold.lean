module

public import Std

/-!
# Sweep thresholds at the PQ fork

`get_upgrade_max_effective_balance` uses the post-transfer balance (fork.md:143–165 at 05eaf56ec).

Only a gap strictly larger than one increment triggers a raise.

At equality a target can lose one whole increment of weight even below the protocol maximum.

The amounts below are natural numbers in Gwei, except for the request in increments.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Threshold

/-- Read the request, falling back to the Heze maximum outside the inclusive range. -/
def requested (raw : UInt16) (inc low high fallback : Nat) : Nat :=
  let amount := raw.toNat * inc
  if low ≤ amount ∧ amount ≤ high then amount else fallback

/-- The cap written for an eligible self-registration, given the resolved request `base`. -/
def cap (inc high base balance : Nat) : Nat :=
  if base + inc < balance then min (balance - balance % inc) high else base

/-- Only a transfer target takes its weight from the new balance (fork.md:218–232 at 05eaf56ec). -/
def weight (target : Bool) (inc high base balance old : Nat) : Nat :=
  min (if target then balance - balance % inc else old) (cap inc high base balance)

variable {inc low high fallback base balance old : Nat}

/-- The fallback and protocol maximum must be whole increments for storage. -/
theorem requested_bounds (raw : UInt16) (lo : low ≤ fallback) (hi : fallback ≤ high)
    (aligned : inc ∣ fallback) :
    low ≤ requested raw inc low high fallback ∧ requested raw inc low high fallback ≤ high ∧
      inc ∣ requested raw inc low high fallback := by
  unfold requested
  dsimp only
  split
  · exact ⟨by omega, by omega, Nat.dvd_mul_left _ _⟩
  · exact ⟨lo, hi, aligned⟩

/-- The raise cannot lower the resolved request or exceed the protocol maximum. -/
theorem bounds (pos : 0 < inc) (le : base ≤ high) (balance : Nat) :
    base ≤ cap inc high base balance ∧ cap inc high base balance ≤ high := by
  have := Nat.mod_lt balance pos
  unfold cap
  split <;> omega

/-- The stored number of increments fits in two bytes and recovers the cap exactly. -/
theorem storage (pos : 0 < inc) (le : base ≤ high) (aligned : inc ∣ base)
    (top : inc ∣ high) (fits : high < inc * 2 ^ 16) (balance : Nat) :
    let c := cap inc high base balance
    c / inc < 2 ^ 16 ∧ (UInt16.ofNat (c / inc)).toNat * inc = c := by
  let c := cap inc high base balance
  have small : c / inc < 2 ^ 16 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (bounds pos le balance).2 fits)
  have dvd : inc ∣ c := by
    unfold c cap
    split
    · have h := Nat.mod_add_div balance inc
      have eq : balance - balance % inc = inc * (balance / inc) := by omega
      rw [eq, Nat.min_def]
      split
      · exact Nat.dvd_mul_right _ _
      · exact top
    · exact aligned
  refine ⟨small, ?_⟩
  change c / inc % 2 ^ 16 * inc = c
  rw [Nat.mod_eq_of_lt small, Nat.mul_comm, Nat.mul_div_cancel' dvd]

/-- The cap fits in two bytes of increments and stays inside the compounding credential range.

See `get_max_effective_balance` (pq/beacon-chain.md:1235–1251 at 05eaf56ec).

Outside that range the reader would return the Electra maximum. -/
theorem readBack (raw : UInt16) (pos : 0 < inc) (lo : low ≤ fallback) (hi : fallback ≤ high)
    (aligned : inc ∣ fallback) (top : inc ∣ high) (fits : high < inc * 2 ^ 16) (balance : Nat) :
    let c := cap inc high (requested raw inc low high fallback) balance
    low ≤ c ∧ c ≤ high ∧ c / inc < 2 ^ 16 ∧ (UInt16.ofNat (c / inc)).toNat * inc = c := by
  obtain ⟨lower, upper, whole⟩ := requested_bounds raw lo hi aligned
  obtain ⟨raised, bounded⟩ := bounds pos upper balance
  exact ⟨Nat.le_trans lower raised, bounded, storage pos upper whole top fits balance⟩

private theorem floor_le (aligned : inc ∣ base) (h : balance < base + inc) :
    balance - balance % inc ≤ base := by
  have hd : balance / inc < base / inc + 1 := by
    apply Nat.div_lt_of_lt_mul
    rwa [Nat.mul_add, Nat.mul_div_cancel' aligned, Nat.mul_one]
  have := Nat.mul_le_mul_left inc (Nat.le_of_lt_succ hd)
  rw [Nat.mul_div_cancel' aligned] at this
  have := Nat.mod_add_div balance inc
  omega

/-- The exact target weight differs from ordinary capped rounding only at the strict boundary. -/
theorem targetWeight (pos : 0 < inc) (aligned : inc ∣ base) (le : base ≤ high) (balance : Nat) :
    weight true inc high base balance old =
      if balance = base + inc then base else min (balance - balance % inc) high := by
  have rem := Nat.mod_lt balance pos
  have upper := floor_le (balance := balance) aligned
  simp only [weight, cap, ↓reduceIte]
  split <;> split <;> omega

/-- The strict comparison separates unraised excess from rounding and protocol overflow. -/
theorem excess (inc high base balance : Nat) :
    balance - cap inc high base balance =
      if balance ≤ base + inc then balance - base else max (balance % inc) (balance - high) := by
  have := Nat.mod_le balance inc
  unfold cap
  split <;> split <;> omega

/-- With an execution address, a target meets the sweep's weight test whenever it has excess. -/
theorem targetSweep (aligned : inc ∣ base)
    (above : cap inc high base balance < balance) :
    weight true inc high base balance old = cap inc high base balance := by
  simp only [weight, cap, ↓reduceIte] at above ⊢
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at above
  · omega
  · have hd : base / inc ≤ balance / inc := Nat.div_le_div_right (by omega)
    have := Nat.mul_le_mul_left inc hd
    rw [Nat.mul_div_cancel' aligned] at this
    have := Nat.mod_add_div balance inc
    omega

/-- A self-registration without an incoming transfer loses exactly the weight above the cap. -/
theorem selfLoss (inc high base balance old : Nat) :
    old - weight false inc high base balance old = old - cap inc high base balance := by
  simp only [weight, Bool.false_eq_true, ↓reduceIte]
  omega

/-- The only possible excess over the cap comes from an untouched validator's old weight. -/
theorem staleExcess (registered target moved : Bool) (inc high base balance old stored : Nat) :
    (if registered then weight target inc high base balance old else if moved then 0 else old) -
      (if registered then cap inc high base balance else stored) =
      if registered || moved then 0 else old - stored := by
  cases registered <;> cases moved <;> simp [weight] <;> omega

/-- Two preset bounds suffice for both checked operations before the raise. -/
theorem arithmetic (raw : UInt16) (scale : 65535 * inc < 2 ^ 64) (room : high + inc < 2 ^ 64)
    (hi : fallback ≤ high) (low : Nat) :
    raw.toNat * inc < 2 ^ 64 ∧ requested raw inc low high fallback + inc < 2 ^ 64 := by
  have limit := raw.toNat_lt
  have product := Nat.mul_le_mul_right inc (show raw.toNat ≤ 65535 by omega)
  unfold requested
  dsimp only
  split <;> omega

/-- Below the maximum, a whole increment can escape the cap only at the equality boundary. -/
theorem wholeExcess (pos : 0 < inc) (within : balance ≤ high) :
    inc ≤ balance - cap inc high base balance ↔ balance = base + inc := by
  rw [excess]
  have := Nat.mod_lt balance pos
  split <;> omega

/-- A larger request can lower the cap when it lands exactly one increment below the balance.

At 65 ETH with one-ETH increments, requesting 63 gives a cap of 65, but requesting 64 gives 64. -/
theorem boundaryDrop (pos : 0 < inc) (aligned : inc ∣ balance) (within : balance ≤ high)
    (smaller : base + inc < balance) :
    cap inc high base balance = cap inc high (balance - inc) balance + inc := by
  unfold cap
  rw [Nat.mod_eq_zero_of_dvd aligned]
  split <;> split <;> omega

/-! ## Alternative policy: not the pin (05eaf56ec)

Raising at equality would remove the drop without changing any other comparison.
-/

namespace Alternative

/-- Raise when the balance reaches the next increment. -/
def inclusive (inc high base balance : Nat) : Nat :=
  if base + inc ≤ balance then min (balance - balance % inc) high else base

/-- The two policies agree off the boundary. -/
theorem agrees (ne : balance ≠ base + inc) :
    inclusive inc high base balance = cap inc high base balance := by
  unfold inclusive cap
  split <;> split <;> omega

/-- For aligned requests the alternative just takes the larger of two amounts. -/
theorem formula (pos : 0 < inc) (aligned : inc ∣ base) (le : base ≤ high) (balance : Nat) :
    inclusive inc high base balance = max base (min (balance - balance % inc) high) := by
  unfold inclusive
  split
  · have := Nat.mod_lt balance pos
    omega
  · have := floor_le (balance := balance) aligned (by omega)
    omega

/-- A larger resolved request never lowers the cap. -/
theorem monotone {other : Nat} (pos : 0 < inc) (a : inc ∣ base) (b : inc ∣ other)
    (order : base ≤ other) (le : other ≤ high) (balance : Nat) :
    inclusive inc high base balance ≤ inclusive inc high other balance := by
  rw [formula pos a (Nat.le_trans order le), formula pos b le]
  omega

end Alternative

end EthLib.Consensus.MassConsolidation.Threshold
