module

public import EthLib.Consensus.Proofs.StakeChurn
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
public import EthLib.Consensus.Proofs.StakeFall.RunPath
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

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
    maxScore := ((x.state.inactivityScores altair).data.toList.map (·.toNat)).foldr max 0 }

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
    landedWithin config preset o W A + sourceRise config preset W

/-- The candidates per orbit seat, at most. -/
def upliftWithin (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) : Nat :=
  max (max 1 o.heldUplift) ((o.drawable + (o.depositCarry + W * depositChurnCap config .pq) /
    preset.MIN_ACTIVATION_BALANCE.toNat + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat)

/-- The part of the root of the total stake that rewards on earlier rewards use up.

Every key earns on what the rewards of the window added to it, and an orbit seat `uplift` times.

A slashing pays back `1 / 4096` of a slashed stake, which the rewards can have raised too. -/
def rootSpend (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) : Nat :=
  let all := (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W
  all + all / (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) + 1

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
        (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) + 1)

/-- What the rewards pass and the proposers pay in the window, at a root of the total stake.

Without enough root it is `2^64`, which no total reaches.

That value is not a bound on the payments, and no part claims it. -/
def paidWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A root : Nat) : Nat :=
  if root ≤ rootSpend config preset o W then 2 ^ 64 else
    rewardBase config preset o W A / (root - rootSpend config preset o W)

/-- The whistleblower rewards of the window, at most, each validator slashed once. -/
def slashingWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A root : Nat) : Nat :=
  (o.registry + fundedWithin config preset o W A + paidWithin config preset o W A root) /
    (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1)

/-- The steady stake at `x` that stays in the total, before the flag and slashing penalties. -/
def keptBeforeFlags (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let D := config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat
  let leak := min D (W * o.maxScore + config.INACTIVITY_SCORE_BIAS.toNat * (W * (W + 1) / 2))
  if preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W then 0 else
    o.steady * (D - leak) / D -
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

The rewards are cut at `2^64`, which no total reaches, so the growth stays monotone in `A`. -/
def ringGrowth (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let root := Nat.sqrt (totalFloor config preset floorDivisor o W A)
  o.ring + preset.upwardBand * config.CORE_SIZE.toNat + entriesWithin config preset o W A +
    fundedWithin config preset o W A +
    min (2 ^ 64) (slashingWithin config preset o W A root + paidWithin config preset o W A root)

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
  Nat.add_le_add_right (Nat.add_le_add_left (landedWithin_mono le fits) _) _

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

A slashing pays a fixed share of a stake that the payments can have raised. -/
theorem le_paidWithin_of_recurrence {paid slashed root : Nat} {o : StakeSeen} {W A : Nat}
    (quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1)
    (enough : rootSpend config preset o W < root)
    (rewards : paid * root ≤ earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
        (paid + slashed))
    (slashings : slashed * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) ≤
      o.registry + fundedWithin config preset o W A + paid) :
    paid ≤ paidWithin config preset o W A root ∧
      slashed ≤ slashingWithin config preset o W A root := by
  have first : paid ≤ paidWithin config preset o W A root := by
    unfold paidWithin
    simp only [Nat.not_le.mpr enough, ↓reduceIte]
    rw [Nat.le_div_iff_mul_le (by omega)]
    unfold rootSpend at enough ⊢
    unfold rewardBase
    dsimp only at enough ⊢
    generalize (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W = all
      at rewards enough ⊢
    generalize preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 = q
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

/-- What the largest ring can hold. -/
def ringRoom (config : Config) (preset : Preset) : Nat :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- The least stake that the growth does not pass, or the room of the ring. -/
noncomputable def ringCeiling (config : Config) (preset : Preset) (o : StakeSeen) (W : Nat) :
    Nat := by
  classical
  exact if h : ∃ A, A ≤ ringRoom config preset ∧ ringGrowth config preset o W A ≤ A then
    Nat.find h else ringRoom config preset

end EthLib.Consensus.DirectSafety


namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- `TailCeiling` of `WindowExits`, copied for this check only. -/
def Bounded {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) : Prop :=
  (∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (post : Run config checks m u),
    pre.append post = tail →
      ∀ total, getTotalActiveBalance m.state = .ok total → total.toNat ≤ A.toNat) ∧
  (∀ {fork : Fork} {mid update : BeaconState preset fork},
    Models.Network.Run.UpdateAt tail mid update →
    ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat)

/-- `Bounded` for each part of a run that ends before the run does.

The end is left out, since its bound is what the parts prove.

Every churn that a later total reads was read at such a part. -/
def BoundedBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail → Bounded pre A

/-- The total active stake is at least `T` at each state of a run before its end. -/
def FlooredBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (T : Nat) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat

/-- The positions of the attesting set of the current epoch. -/
def ringPositions (y : ForkedBeaconState preset) (pq : .pq ≤ y.fork) : Finset Nat :=
  corePositions y pq (getCurrentEpoch y.state) ∪ orbitPositions y pq (getCurrentEpoch y.state)

/-- A statement on each tail from a PQ state of a run from genesis.

It may assume the ceiling only before the end of the tail. -/
def OnWindow (config : Config) (checks : SignatureChecks) (preset : Preset)
    (claim : ∀ {x y : ForkedBeaconState preset} (_ : Run config checks x y)
      (_ : .pq ≤ x.fork) (_ : .pq ≤ y.fork) (_ : Nat) (_ : Nat) (_ : List (BalanceEvent preset)),
      Prop) : Prop :=
  ∀ {g x y : ForkedBeaconState preset}, Genesis config checks g → Run config checks g x →
    ∀ (tail : Run config checks x y) (px : .pq ≤ x.fork) (py : .pq ≤ y.fork) (high A : Nat)
      (events : List (BalanceEvent preset)),
      A < 2 ^ 64 → (getCurrentEpoch y.state).toNat ≤ high + 1 →
      tail.balanceEvents high = .ok events → BoundedBefore tail (UInt64.ofNat A) →
      claim tail px py (high + 1 - (getCurrentEpoch x.state).toNat) A events

/-- **S2.** The total of a later state splits into the ring at `x`, entrants and credits. -/
def Split (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W A events =>
    ∑ i ∈ ringPositions y py, effectiveAt y i ≤
      (stakeSeen config x px).ring + preset.upwardBand * config.CORE_SIZE.toNat +
        entriesWithin config preset (stakeSeen config x px) W A +
        ∑ i ∈ ringPositions y py, credits i events

/-- The credits of the events of one source, over all keys. -/
def creditsOf (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.credits else 0).sum

/-- **S3.** The ring's members gain at most deposits, consolidations and what is newly paid.

A source moves at most its booked price, the upward band and its own credits since the booking.

Along a chain, each credit goes back to the booking or the credit that paid it.

The booked amounts are read by the epoch of the consolidation queue, not by the time of booking.

A source can pass on what it earned, and it has left the ring by then.

So a reward counts once, for the source or for a member. -/
def Funded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W A events =>
    ∑ i ∈ ringPositions y py, credits i events ≤
      fundedWithin config preset (stakeSeen config x px) W A +
        creditsOf .rewards events + creditsOf .slashings events

/-- **S4.** The orbit of each later epoch has at most this many candidates per seat. -/
def Uplifted (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W _ _ =>
    ∀ epoch set, getAttestingSet y.state py epoch = .ok set →
      set.orbitCandidateCount.toNat ≤
        upliftWithin config preset (stakeSeen config x px) W * set.orbit.data.size

/-- **S5, S6.** Rewards and whistleblower payments, given a floor `T` on the total.

The root of the floor must pass what rewards on earlier rewards use up. -/
def Paid (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} tail px _ W A events =>
    let o := stakeSeen config x px
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      creditsOf .rewards events ≤
          paidWithin config preset o W A (Nat.sqrt T) ∧
        creditsOf .slashings events ≤
          slashingWithin config preset o W A (Nat.sqrt T)

/-- **S7.** The total active stake stays above the floor, for every divisor from 2 on. -/
def Floored (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px _ W A _ =>
    ∀ d, 2 ≤ d → ∀ total, getBaseRewardTotal config y.state = .ok total →
      totalFloor config preset d (stakeSeen config x px) W A ≤ total.toNat

/-- **The parts fit the growth**, at a state whose earlier totals stay above the floor. -/
theorem ringStake_le_growth (split : Split config checks preset)
    (funded : Funded config checks preset) (paid : Paid config checks preset)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    (py : .pq ≤ y.fork) {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events) (bounded : BoundedBefore tail (UInt64.ofNat A))
    (total : ∑ i ∈ ringPositions y py, effectiveAt y i < 2 ^ 64)
    (floor : FlooredBefore tail (totalFloor config preset floorDivisor (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)) :
    ∑ i ∈ ringPositions y py, effectiveAt y i ≤
      ringGrowth config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A := by
  have one := split genesis shared tail px py high A events fits cover replayed bounded
  have two := funded genesis shared tail px py high A events fits cover replayed bounded
  by_cases enough : rootSpend config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) <
      Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A)
  · obtain ⟨three, four⟩ :=
      paid genesis shared tail px py high A events fits cover replayed bounded _ enough floor
    unfold ringGrowth
    dsimp only at one two three four ⊢
    omega
  · -- Without enough root the growth passes every total.
    have full : paidWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A
        (Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A)) = 2 ^ 64 := by
      unfold paidWithin
      exact ite_eq_left (Nat.le_of_not_lt enough)
    unfold ringGrowth
    dsimp only
    omega

/-- The state of the example. -/
def exampleSeen (candidates seat : Nat) : StakeSeen where
  ring := (7168 * 2048 + 1024 * seat) * 10 ^ 9
  seats := 1024 * seat * 10 ^ 9
  heldOrbits := 2 * 1024 * seat * 10 ^ 9
  registry := (7168 * 2048 + 1024 * seat + (candidates - 1024) * 32) * 10 ^ 9
  steady := (7168 * 2048 + 1024 * seat + (candidates - 1024) * 32) * 10 ^ 9
  steadyCount := 7168 + candidates
  drawable := 7168 + candidates
  heldUplift := (candidates + 1023) / 1024
  bank := 3 * 8192 * 10 ^ 9
  depositCarry := 0
  queuedBy := fun _ => 0
  landing := 261
  consolidationCarry := 0
  exitBacklog := 0
  maxScore := 0

--EX
/-- `directChargesPqAt` of `WsPeriod`, copied for this check only. -/
def chargesCopy (config : Config) (preset : Preset) (W : Nat) (A : Gwei) : Nat :=
  W * (6 * exitChurnAt config preset A + 4 * consolidationChurnAt config preset A) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat

example {V W : Nat} (within : V ≤ W) (A : Gwei) :
    chargesCopy config preset V A ≤ chargesCopy config preset W A := by
  unfold chargesCopy
  have := Nat.mul_le_mul_right
    (6 * exitChurnAt config preset A + 4 * consolidationChurnAt config preset A) within
  omega
end EthLib.Consensus.DirectSafety
