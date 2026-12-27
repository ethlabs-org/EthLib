module

public import EthLib.Consensus.Proofs.StakeChurn
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
public import EthLib.Consensus.Proofs.StakeFall.RunPath
public import EthLib.Consensus.Proofs.StakeFall.Rise
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# What the attesting stake of a window can reach, read from its first state

From Izar the churn limits read the stake of the attesting set, the core and the orbit.

This module reads, at a state `x`, what bounds that stake over the next `W` epochs.

The orbit counts at the largest reserves that `x` leaves to the draw, not at 8,192 ETH a seat.

`ringCeiling` is the least stake that this growth does not pass.

**It is not a bound on a run yet.** `RingCeiling` states the parts that would make it one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What a key can count without a credit: the larger of its balance and its effective balance. -/
def reserveAt (x : ForkedBeaconState preset) (i : Nat) : Nat :=
  max (actualBalanceAt x i) (effectiveAt x i)

/-- **S1.** A key counts at most its reserve at `x` and its credits since. -/
theorem effectiveAt_le_reserveAt_add_credits {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    {i : Nat} (inside : i < x.state.validators.data.size) :
    effectiveAt y i ≤ reserveAt x i + credits i events := by
  obtain ⟨a, paid, path⟩ := run_balancePath run pq cover replayed i inside
  have funded := path.funded
  simp only [pointAt] at funded
  unfold reserveAt
  omega

/-- What a state shows that the growth of the attesting stake reads, in Gwei or as a count. -/
structure StakeSeen where
  /-- The core and the `ORBIT_SIZE` largest reserves outside it, for the larger of two epochs. -/
  ring : Nat
  /-- The `ORBIT_SIZE` largest reserves that the next core leaves to the draw. -/
  seats : Nat
  /-- The reserves of the orbits of the previous and the current epoch. -/
  heldOrbits : Nat
  /-- The reserves of the whole registry. -/
  registry : Nat
  /-- The backed stake of the validators that are active, unslashed and not exiting. -/
  steady : Nat
  /-- The effective stake of the same validators, which the inactivity penalties read. -/
  steadyEffective : Nat
  /-- The count of those validators. -/
  steadyCount : Nat
  /-- The count of the validators that can still be drawn. -/
  drawable : Nat
  /-- The largest count of candidates per seat among the orbits that the state holds. -/
  heldUplift : Nat
  /-- The core entry budget that the state carries. -/
  bank : Nat
  /-- The deposit balance that the state carries to process. -/
  depositCarry : Nat
  /-- The reserves of the queued sources that can withdraw within a count of epochs. -/
  queuedBy : Nat → Nat
  /-- The epochs until a consolidation booked from now on can first land. -/
  landing : Nat
  /-- The consolidation balance that the state carries to consume. -/
  consolidationCarry : Nat
  /-- The pending partial withdrawals and the exit balance carried. -/
  exitBacklog : Nat
  /-- The largest inactivity score. -/
  maxScore : Nat
  /-- The balances above the effective balance plus the upward band, over the registry.

  A source booked before its next effective-balance update moves this part without a credit. -/
  surplus : Nat

/-- The reserves of a finite set of registry positions. -/
def reserveOf (x : ForkedBeaconState preset) (S : Finset Nat) : Nat := ∑ i ∈ S, reserveAt x i

/-- The largest reserve of at most `k` positions of a set. -/
noncomputable def largestReserve (x : ForkedBeaconState preset) (k : Nat) (S : Finset Nat) : Nat :=
  (S.powerset.filter fun T => T.card ≤ k).sup (reserveOf x)

/-- The positions of the held core of an epoch. -/
def corePositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) : Finset Nat :=
  (Models.Network.heldCore pq x.state epoch).image (·.toNat)

/-- The positions of the held orbit of an epoch. -/
def orbitPositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) :
    Finset Nat :=
  match getAttestingSet x.state pq epoch with
  | .ok set => (set.orbit.data.toList.map (·.toNat)).toFinset
  | .error _ => ∅

/-- The positions that can still be drawn: unslashed, and with an exit after the current epoch. -/
def drawable (x : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?).any fun v =>
      !v.slashed && decide (getCurrentEpoch x.state < v.exitEpoch)

/-- The positions that are active, unslashed and not exiting. -/
def steady (x : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?).any fun v =>
      isActiveValidator v (getCurrentEpoch x.state) && !v.slashed && v.exitEpoch == FAR_FUTURE_EPOCH

/-- The candidates per seat of the held orbit of an epoch, rounded up. -/
def upliftAt (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) : Nat :=
  match getAttestingSet x.state pq epoch with
  | .ok set => (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) / set.orbit.data.size
  | .error _ => 0

/-- What `x` shows, as a function of `x`. -/
noncomputable def stakeSeen (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) :
    StakeSeen :=
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
  have altair : .altair ≤ x.fork := Nat.le_trans (by decide) pq
  let now := getCurrentEpoch x.state
  let all := Finset.range x.state.validators.data.size
  let seatsAt := fun epoch => largestReserve x config.ORBIT_SIZE.toNat
    ((drawable x ∪ orbitPositions x pq epoch) \ corePositions x pq epoch)
  let ringAt := fun epoch => reserveOf x (corePositions x pq epoch) + seatsAt epoch
  { ring := max (ringAt now) (ringAt (now + 1))
    seats := seatsAt (now + 1)
    heldOrbits := reserveOf x (orbitPositions x pq (getPreviousEpoch x.state)) +
      reserveOf x (orbitPositions x pq now)
    registry := reserveOf x all
    steady := ∑ i ∈ steady x, min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i))
    steadyEffective := ∑ i ∈ steady x, effectiveAt x i
    steadyCount := (steady x).card
    drawable := (drawable x).card
    heldUplift := max (upliftAt x pq (getPreviousEpoch x.state))
      (max (upliftAt x pq now) (upliftAt x pq (now + 1)))
    bank := (x.state.coreEntryBalance pq).toNat
    depositCarry := (x.state.depositBalanceToConsume electra).toNat
    queuedBy := fun W => (((x.state.pendingConsolidations electra).data.toList.filter fun entry =>
      (x.state.validators.data[entry.sourceIndex.toNat]?).any fun v =>
        decide (v.withdrawableEpoch.toNat ≤ now.toNat + W)).map
      fun entry => reserveAt x entry.sourceIndex.toNat).sum
    landing := max (x.state.earliestConsolidationEpoch electra).toNat
      (now.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - now.toNat
    consolidationCarry := (x.state.consolidationBalanceToConsume electra).toNat
    exitBacklog := ((x.state.pendingPartialWithdrawals electra).data.toList.map
      (·.amount.toNat)).sum + (x.state.exitBalanceToConsume electra).toNat
    maxScore := ((x.state.inactivityScores altair).data.toList.map (·.toNat)).foldr max 0
    surplus := ∑ i ∈ all, StakeFall.surplus preset (StakeFall.pointAt x i) }

/-! ## The growth -/

/-- What enters the core in `W` epochs, at most, by the entry budget. -/
def entriesWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.bank + W * exitChurnAt config preset (UInt64.ofNat A)

/-- What the consolidations booked in the window can land in it, at their booked price.

It counts the epochs of the consolidation queue whose sources can withdraw by the end.

A booking before `landing` cannot land, however far ahead the queue reaches. -/
def landedWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.consolidationCarry + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (W + 1 - o.landing) * consolidationChurnAt config preset (UInt64.ofNat A)

/-- What the sources booked in the window can take out of the total, at their booked price.

A source leaves the total at its exit, long before its balance lands. -/
def leftWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.consolidationCarry + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * consolidationChurnAt config preset (UInt64.ofNat A)

/-- What the sources booked in the window rise by after the booking, without a credit.

Each rises by at most the upward band.

A payload names at most a few sources, and one booked too late does not land. -/
def sourceRise (config : Config) (preset : Preset) (W : Nat) : Nat :=
  preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
    (W - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * preset.upwardBand

/-- What deposits and consolidations credit in the window, at most, apart from passed rewards. -/
def fundedWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.depositCarry + W * depositChurnCap config .pq + o.queuedBy W +
    landedWithin config preset o W A + sourceRise config preset W + o.surplus

/-- The candidates per orbit seat, at most.

From Gloas the registry grows by at most `MAX_PENDING_DEPOSITS_PER_EPOCH` validators an epoch.

So the window adds at most `W` times that to the candidates that `x` can draw. -/
def upliftWithin (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) : Nat :=
  max (max 1 o.heldUplift) ((o.drawable + W * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
    config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat)

/-- The part of the root of the total stake that rewards on earlier rewards use up.

Every key earns on what the rewards of the window added to it, and an orbit seat `uplift` times.

A slashing pays back `1 / 4096` of a slashed stake, which the rewards can have raised too. -/
def rootSpend (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) : Nat :=
  let all := (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W
  all + all / (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) + 1

/-- What the rewards of the window are earned on, before anything the window itself paid. -/
def earned (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let F := preset.BASE_REWARD_FACTOR.toNat
  let uplift := upliftWithin config preset o W
  let funded := fundedWithin config preset o W A
  -- An orbit seat holds an opening reserve, a displaced core member and its band, or credits.
  let orbit := o.seats + entriesWithin config preset o W A / 2 +
    config.ORBIT_SIZE.toNat * preset.upwardBand + funded
  (W + 2) * F * (o.registry + funded) + (W + 2) * F * (uplift - 1) * orbit +
    2 * F * (uplift - 1) * o.heldOrbits

/-- What the rewards of the window are paid on, before the division by the root. -/
def rewardBase (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  earned config preset o W A +
    (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
      ((o.registry + fundedWithin config preset o W A) /
        (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) + 1)

/-- What the rewards pass and the proposers pay in the window, at a root of the total stake.

Without enough root it is `2^64`, which no total reaches.

That value is not a bound on the payments, and no part claims it. -/
def paidWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A root : Nat) : Nat :=
  if root ≤ rootSpend config preset o W then 2 ^ 64 else
    rewardBase config preset o W A / (root - rootSpend config preset o W)

/-- The whistleblower rewards of the window, at most, each validator slashed once.

A slashed stake can hold earlier whistleblower rewards too.

With `S` such rewards, `slashed * (q - 1) ≤ B + S` and `S * (q - 2) ≤ B`.

So `B / (q - 2)` covers both. -/
def slashingWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A root : Nat) : Nat :=
  (o.registry + fundedWithin config preset o W A + paidWithin config preset o W A root) /
    (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2)

/-- The steady stake at `x` that stays in the total, before the flag and slashing penalties. -/
def keptBeforeFlags (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let D := config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat
  let leak := min D (W * o.maxScore + config.INACTIVITY_SCORE_BIAS.toNat * (W * (W + 1) / 2))
  if preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W then 0 else
    -- The leak is charged on effective balances, which can run ahead of the balances.
    o.steady - o.steadyEffective * leak / D -
      2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * o.steadyCount -
      o.exitBacklog - W * exitChurnAt config preset (UInt64.ofNat A) -
      leftWithin config preset o W A

/-- The share of the kept stake that the growth takes as the floor, as a divisor. -/
def floorDivisor : Nat := 4

/-- A floor on the total active stake at each state of the window, for a divisor of 2 or more.

If earlier totals are above it, the flag and slashing penalties take at most half of the kept stake.

So the next total is above it too.

It is 0 when they could take more than half, or when the root is too small. -/
def totalFloor (config : Config) (preset : Preset) (d : Nat) (o : StakeSeen) (W A : Nat) :
    Nat :=
  let kept := keptBeforeFlags config preset o W A
  let root := Nat.sqrt (kept / d)
  let lost := paidWithin config preset o W A root + slashingWithin config preset o W A root
  if root ≤ rootSpend config preset o W ∨ kept / 2 < lost then 0 else kept / d

/-- **What the attesting stake can reach over `W` epochs, when the churns read a stake `A`.**

The rewards are cut at `2^64`, which no total reaches, so the growth stays monotone in `A`.

A total balance is never below one increment, so neither is the growth. -/
def ringGrowth (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let root := Nat.sqrt (totalFloor config preset floorDivisor o W A)
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (o.ring + preset.upwardBand * config.CORE_SIZE.toNat + entriesWithin config preset o W A +
      fundedWithin config preset o W A +
      min (2 ^ 64) (slashingWithin config preset o W A root + paidWithin config preset o W A root))

/-! ## The growth is monotone in the stake that the churns read -/

variable {o : StakeSeen} {W A A' : Nat}

private theorem read_le (le : A ≤ A') (fits : A' < 2 ^ 64) :
    (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le fits), UInt64.toNat_ofNat_of_lt' fits]
  exact le

theorem entriesWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    entriesWithin config preset o W A ≤ entriesWithin config preset o W A' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left W (exitChurnAt_mono config (read_le le fits))) _

theorem landedWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    landedWithin config preset o W A ≤ landedWithin config preset o W A' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (consolidationChurnAt_mono config (read_le le fits))) _

theorem leftWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    leftWithin config preset o W A ≤ leftWithin config preset o W A' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left W (consolidationChurnAt_mono config (read_le le fits))) _

theorem fundedWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    fundedWithin config preset o W A ≤ fundedWithin config preset o W A' :=
  Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (landedWithin_mono le fits) _) _) _

theorem rewardBase_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    rewardBase config preset o W A ≤ rewardBase config preset o W A' := by
  have funded := fundedWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  have entries := Nat.div_le_div_right (c := 2)
    (entriesWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits)
  unfold rewardBase earned
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.le_refl _)) ?_
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_left funded _)) 1)

/-- Cut at `2^64`, the rewards grow with the stake read and shrink with the root. -/
theorem paidWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) {root root' : Nat}
    (lower : root' ≤ root) :
    min (2 ^ 64) (paidWithin config preset o W A root) ≤
      min (2 ^ 64) (paidWithin config preset o W A' root') := by
  have base := rewardBase_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  unfold paidWithin
  by_cases small : root' ≤ rootSpend config preset o W
  · simp only [small, ↓reduceIte]; omega
  · have large : ¬ root ≤ rootSpend config preset o W := by omega
    simp only [small, large, ↓reduceIte]
    have := Nat.div_le_div base (show root' - rootSpend config preset o W ≤
      root - rootSpend config preset o W by omega) (by omega)
    omega

/-- With enough root, the rewards themselves are monotone, without the cut. -/
theorem paidWithin_mono_of_root (le : A ≤ A') (fits : A' < 2 ^ 64) {root root' : Nat}
    (lower : root' ≤ root) (enough : rootSpend config preset o W < root') :
    paidWithin config preset o W A root ≤ paidWithin config preset o W A' root' := by
  have base := rewardBase_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  unfold paidWithin
  simp only [Nat.not_le.mpr enough, Nat.not_le.mpr (Nat.lt_of_lt_of_le enough lower), ↓reduceIte]
  exact Nat.div_le_div base (by omega) (by omega)

theorem keptBeforeFlags_anti (le : A ≤ A') (fits : A' < 2 ^ 64) :
    keptBeforeFlags config preset o W A' ≤ keptBeforeFlags config preset o W A := by
  have exits := Nat.mul_le_mul_left W (exitChurnAt_mono (preset := preset) config (read_le le fits))
  have left := leftWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  unfold keptBeforeFlags
  dsimp only
  split <;> omega

theorem slashingWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) {root root' : Nat}
    (paid : paidWithin config preset o W A root ≤ paidWithin config preset o W A' root') :
    slashingWithin config preset o W A root ≤ slashingWithin config preset o W A' root' := by
  have funded := fundedWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  exact Nat.div_le_div_right (by omega)

/-- The floor shrinks as the stake read grows. -/
theorem totalFloor_anti {d : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    totalFloor config preset d o W A' ≤ totalFloor config preset d o W A := by
  have kept := keptBeforeFlags_anti (config := config) (preset := preset) (o := o) (W := W) le fits
  have root := Nat.sqrt_le_sqrt (Nat.div_le_div_right (c := d) kept)
  have halves := Nat.div_le_div_right (c := 2) kept
  have shares := Nat.div_le_div_right (c := d) kept
  unfold totalFloor
  dsimp only
  by_cases cut : Nat.sqrt (keptBeforeFlags config preset o W A' / d) ≤ rootSpend config preset o W ∨
      keptBeforeFlags config preset o W A' / 2 <
        paidWithin config preset o W A' (Nat.sqrt (keptBeforeFlags config preset o W A' / d)) +
        slashingWithin config preset o W A' (Nat.sqrt (keptBeforeFlags config preset o W A' / d))
  · simp only [cut, ↓reduceIte]; exact Nat.zero_le _
  · obtain ⟨enough, half⟩ := not_or.mp cut
    have paid := paidWithin_mono_of_root (config := config) (preset := preset) (o := o) (W := W)
      le fits root (Nat.lt_of_not_le enough)
    have slashed := slashingWithin_mono le fits paid
    have open_ : ¬ (Nat.sqrt (keptBeforeFlags config preset o W A / d) ≤
        rootSpend config preset o W ∨ keptBeforeFlags config preset o W A / 2 <
        paidWithin config preset o W A (Nat.sqrt (keptBeforeFlags config preset o W A / d)) +
        slashingWithin config preset o W A
          (Nat.sqrt (keptBeforeFlags config preset o W A / d))) := by
      rintro (small | small) <;> omega
    simp only [cut, open_, ↓reduceIte]
    omega

/-- **The growth does not shrink as the stake read grows**, while the stakes fit a `Gwei`. -/
theorem ringGrowth_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    ringGrowth config preset o W A ≤ ringGrowth config preset o W A' := by
  have entries := entriesWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  have funded := fundedWithin_mono (config := config) (preset := preset) (o := o) (W := W) le fits
  have root := Nat.sqrt_le_sqrt (totalFloor_anti (d := floorDivisor) (config := config)
    (preset := preset) (o := o) (W := W) le fits)
  unfold ringGrowth
  dsimp only
  generalize Nat.sqrt (totalFloor config preset floorDivisor o W A) = r at root ⊢
  generalize Nat.sqrt (totalFloor config preset floorDivisor o W A') = r' at root ⊢
  have rewards : min (2 ^ 64)
      (slashingWithin config preset o W A r + paidWithin config preset o W A r) ≤
      min (2 ^ 64)
        (slashingWithin config preset o W A' r' + paidWithin config preset o W A' r') := by
    by_cases small : r' ≤ rootSpend config preset o W
    · have full : paidWithin config preset o W A' r' = 2 ^ 64 := by
        unfold paidWithin
        exact ite_eq_left small
      omega
    · have paid := paidWithin_mono_of_root (config := config) (preset := preset) (o := o) (W := W)
        le fits root (Nat.lt_of_not_le small)
      have slashed := slashingWithin_mono le fits paid
      omega
  omega

/-! ## The arithmetic that the reward and floor parts use -/

/-- **Rewards on earlier rewards.** Two recurrences on what is paid give `paidWithin`.

Attesters earn on their base, on what they were paid and on what slashings paid them.

A slashing pays a fixed share of a stake that the payments can have raised.

That stake can hold earlier whistleblower rewards, so the share is read at `q - 2`. -/
theorem le_paidWithin_of_recurrence {paid slashed root : Nat} {o : StakeSeen} {W A : Nat}
    -- The whistleblower quotient is above 2.
    (quotientTwo : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2)
    -- The root of the total exceeds what rewards on earlier rewards use up.
    (enough : rootSpend config preset o W < root)
    -- The rewards times the root fit what the window earned and what it paid.
    (rewards : paid * root ≤ earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
        (paid + slashed))
    -- Whistleblower rewards times `q - 2` fit the registry, the funded credits and the payments.
    (slashings : slashed * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) ≤
      o.registry + fundedWithin config preset o W A + paid) :
    -- The rewards fit `paidWithin` at that root.
    paid ≤ paidWithin config preset o W A root ∧
      -- The whistleblower rewards fit `slashingWithin` at that root.
      slashed ≤ slashingWithin config preset o W A root := by
  have quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2 := quotientTwo
  have first : paid ≤ paidWithin config preset o W A root := by
    unfold paidWithin
    simp only [Nat.not_le.mpr enough, ↓reduceIte]
    rw [Nat.le_div_iff_mul_le (by omega)]
    unfold rootSpend at enough ⊢
    unfold rewardBase
    dsimp only at enough ⊢
    generalize (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W = all
      at rewards enough ⊢
    generalize preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2 = q
      at quotient slashings enough ⊢
    generalize o.registry + fundedWithin config preset o W A = B at slashings ⊢
    generalize earned config preset o W A = N at rewards ⊢
    -- The slashed share, rounded up, and its part of the root.
    have share : slashed ≤ B / q + 1 + paid / q := by
      refine Nat.le_trans ((Nat.le_div_iff_mul_le quotient).mpr slashings) ?_
      have hB := Nat.lt_div_mul_add (a := B) quotient
      have hP := Nat.lt_div_mul_add (a := paid) quotient
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul quotient).mpr ?_)
      have : (B / q + 1 + paid / q).succ * q = B / q * q + paid / q * q + q + q := by
        rw [Nat.succ_eq_add_one]
        ring
      omega
    have cost : all * slashed ≤ all * (B / q + 1) + paid * (all / q + 1) := by
      have scaled := Nat.mul_le_mul_left all share
      have inner : all * (paid / q) ≤ paid * (all / q + 1) := by
        have over : all ≤ (all / q + 1) * q := by
          have := Nat.lt_div_mul_add (a := all) quotient
          have : (all / q + 1) * q = all / q * q + q := by ring
          omega
        calc all * (paid / q) ≤ (all / q + 1) * q * (paid / q) := Nat.mul_le_mul_right _ over
          _ = (all / q + 1) * (paid / q * q) := by ring
          _ ≤ (all / q + 1) * paid := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          _ = paid * (all / q + 1) := Nat.mul_comm _ _
      have : all * (B / q + 1 + paid / q) = all * (B / q + 1) + all * (paid / q) := by ring
      omega
    have expand : all * (paid + slashed) = paid * all + all * slashed := by ring
    have total : paid * (all + all / q + 1) = paid * all + paid * (all / q + 1) := by ring
    rw [Nat.mul_sub]
    omega
  refine ⟨first, ?_⟩
  unfold slashingWithin
  rw [Nat.le_div_iff_mul_le quotient]
  omega

/-- **The step of the floor.** If a total misses the kept stake by the priced losses, it holds.

The divisor can be any number from 2 on. -/
theorem totalFloor_le_of_lost {d total : Nat} {o : StakeSeen} {W A : Nat} (two : 2 ≤ d)
    (loss : let root := Nat.sqrt (keptBeforeFlags config preset o W A / d)
      rootSpend config preset o W < root →
        keptBeforeFlags config preset o W A ≤ total + paidWithin config preset o W A root +
          slashingWithin config preset o W A root) :
    totalFloor config preset d o W A ≤ total := by
  unfold totalFloor
  dsimp only at loss ⊢
  split
  · exact Nat.zero_le _
  · rename_i kept
    obtain ⟨enough, half⟩ := not_or.mp kept
    have := loss (Nat.lt_of_not_le enough)
    have := Nat.div_le_div_left two (by omega) (a := keptBeforeFlags config preset o W A)
    omega

/-- What the largest ring can hold, as `pinCoreTotal` bounds it.

So at the room the ceiling is the one that `windowCeiling_pinCoreTotal` proves. -/
def ringRoom (config : Config) (preset : Preset) : Nat :=
  (Models.Network.pinCoreTotal config preset).toNat

/-- The least stake that the growth does not pass, or the room of the ring. -/
noncomputable def ringCeiling (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) :
    Nat := by
  classical
  exact if h : ∃ A, A ≤ ringRoom config preset ∧ ringGrowth config preset o W A ≤ A then
    Nat.find h else ringRoom config preset

/-! ## The two cases of the ceiling -/

/-- The ceiling is at most the room of the ring. -/
theorem ringCeiling_le (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) :
    ringCeiling config preset o W ≤ ringRoom config preset := by
  classical
  unfold ringCeiling
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · exact Nat.le_refl _

/-- Either the ceiling is a stake that the growth does not pass, or it is the room of the ring.

In the second case no stake up to the room of the ring has that property. -/
theorem ringCeiling_spec (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) :
    ringGrowth config preset o W (ringCeiling config preset o W) ≤
        ringCeiling config preset o W ∨
      (ringCeiling config preset o W = ringRoom config preset ∧
        ∀ A, A ≤ ringRoom config preset → A < ringGrowth config preset o W A) := by
  classical
  unfold ringCeiling
  split
  · rename_i h
    exact .inl (Nat.find_spec h).2
  · rename_i none
    refine .inr ⟨rfl, fun A le => ?_⟩
    by_contra not
    exact none ⟨A, le, Nat.le_of_not_lt not⟩

/-- The ceiling is the least stake up to the room of the ring that the growth does not pass. -/
theorem ringCeiling_le_of_growth {config : Config} {preset : Preset} {o : StakeSeen}
    {W A : Nat}
    (le : A ≤ ringRoom config preset) (held : ringGrowth config preset o W A ≤ A) :
    ringCeiling config preset o W ≤ A := by
  classical
  unfold ringCeiling
  have h : ∃ A, A ≤ ringRoom config preset ∧ ringGrowth config preset o W A ≤ A :=
    ⟨A, le, held⟩
  simp only [h, ↓reduceDIte]
  exact Nat.find_min' h ⟨le, held⟩

/-- When the growth at the room of the ring does not pass it, the ceiling is not the fallback.

The room of the ring is then a stake that the growth does not pass, so the least one is below it. -/
theorem ringCeiling_growth_le {config : Config} {preset : Preset} {o : StakeSeen} {W : Nat}
    (held : ringGrowth config preset o W (ringRoom config preset) ≤
      ringRoom config preset) :
    ringGrowth config preset o W (ringCeiling config preset o W) ≤
      ringCeiling config preset o W := by
  rcases ringCeiling_spec config preset o W with held' | ⟨_, none⟩
  · exact held'
  · exact absurd (none _ (Nat.le_refl _)) (Nat.not_lt_of_le held)

/-- The ceiling fits a `Gwei` when the room of the ring does. -/
theorem ringCeiling_lt (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat)
    (fits : ringRoom config preset < 2 ^ 64) :
    ringCeiling config preset o W < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (ringCeiling_le config preset o W) fits

/-- If the ceiling is at least `C`, it is at least each `B` that the growth at `C` reaches.

The `B` must be at most the room of the ring, since the fallback is the room of the ring. -/
theorem le_ringCeiling_of_growth {config : Config} {preset : Preset} {o : StakeSeen}
    {W B C : Nat}
    (fits : ringRoom config preset < 2 ^ 64)
    (below : C ≤ ringCeiling config preset o W) (step : B ≤ ringGrowth config preset o W C)
    (le : B ≤ ringRoom config preset) : B ≤ ringCeiling config preset o W := by
  rcases ringCeiling_spec config preset o W with held | ⟨capacity, -⟩
  · have mono := ringGrowth_mono (config := config) (preset := preset) (o := o) (W := W) below
      (Nat.lt_of_le_of_lt (ringCeiling_le config preset o W) fits)
    omega
  · omega

/-- The ceiling is at least the growth at a stake of 0, or the room of the ring. -/
theorem le_ringCeiling_zero {config : Config} {preset : Preset} {o : StakeSeen} {W : Nat}
    (fits : ringRoom config preset < 2 ^ 64)
    (le : ringGrowth config preset o W 0 ≤ ringRoom config preset) :
    ringGrowth config preset o W 0 ≤ ringCeiling config preset o W :=
  le_ringCeiling_of_growth fits (Nat.zero_le _) (Nat.le_refl _) le

/-- The growth applied `k` times from a stake of 0, each step cut at the room of the ring.

It rises toward the ceiling from below, so a value of it is a lower bound on the ceiling. -/
def ringIter (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    min (ringRoom config preset)
      (ringGrowth config preset o W (ringIter config preset o W k))

/-- Each value of `ringIter` is at most the ceiling. -/
theorem ringIter_le_ringCeiling {config : Config} {preset : Preset} {o : StakeSeen} {W : Nat}
    (fits : ringRoom config preset < 2 ^ 64) :
    ∀ k, ringIter config preset o W k ≤ ringCeiling config preset o W
  | 0 => Nat.zero_le _
  | k + 1 =>
    le_ringCeiling_of_growth fits (ringIter_le_ringCeiling fits k) (Nat.min_le_right _ _)
      (Nat.min_le_left _ _)

end EthLib.Consensus.DirectSafety
