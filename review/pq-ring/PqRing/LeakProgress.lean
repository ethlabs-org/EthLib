import PqRing.Model
import PqRing.EnterCoreControl

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-- Observations before one successful core update: `i` is first in the actual entrant order
and beats the cutoff (or has an open seat). The next state's credit is the update's output. -/
structure HeadUpdate (s next : RingState preset) (i : ValidatorIndex) (fresh : Gwei)
    (config : Config) (rc : RingConfig) where
  epoch : Epoch
  prev : Epoch
  set : AttestingSet
  candidates : List ValidatorIndex
  tail : List ValidatorIndex
  final : List ValidatorIndex
  out : RingState preset
  pred : arith (subChecked epoch 1) = .ok prev
  read : getAttestingSet s prev = .ok set
  first : getCoreEntrants s ((set.core.filter (candidates.contains ·)).dedup) candidates = i :: tail
  can : ¬ (set.core.filter (candidates.contains ·)).dedup.length < rc.CORE_SIZE.toNat →
    canEnterCore s ((set.core.filter (candidates.contains ·)).dedup) i = .ok true
  churn : getCoreEntryChurnLimit config s = .ok fresh
  ok : updateCore config rc s epoch candidates = .ok (out, final)
  carry : next.coreEntryBalance = out.coreEntryBalance

/-- Admission is one iteration: a free seat takes the head without a debit, or a full seat
takes it through `enterCore` and debits its effective balance. -/
def HeadUpdate.Admits {s next : RingState preset} {i fresh} (u : HeadUpdate s next i fresh config rc) : Prop :=
  let core := (u.set.core.filter (u.candidates.contains ·)).dedup
  if core.length < rc.CORE_SIZE.toNat then
    ∃ last saved, admitEntrants rc s (core.insert i) u.tail (s.coreEntryBalance + fresh) =
      .ok (last, saved) ∧ u.final = last.mergeSort (· ≤ ·)
  else
  ∃ (newCore last : List ValidatorIndex) (saved : Option Gwei),
    enterCore s core i = .ok newCore ∧
    admitEntrants rc s newCore u.tail (s.coreEntryBalance + fresh - effectiveBalanceOf s i) =
      .ok (last, saved) ∧ u.final = last.mergeSort (· ≤ ·)

private theorem HeadUpdate.waits {s next : RingState preset} {i fresh}
    (u : HeadUpdate s next i fresh config rc) (noLeak : isInInactivityLeak s.beacon = .ok false)
    (wait : ¬ u.Admits) : next.coreEntryBalance.toNat = s.coreEntryBalance.toNat + fresh.toNat ∧
      next.coreEntryBalance < effectiveBalanceOf s i ∧
      ¬ (u.set.core.filter (u.candidates.contains ·)).dedup.length < rc.CORE_SIZE.toNat := by
  have ok := u.ok
  simp only [updateCore, u.pred, u.read, transition, noLeak, Except.mapError, u.churn, u.first,
    bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at ok
  by_cases fits : s.coreEntryBalance.toNat + fresh.toNat < 2 ^ 64
  · simp only [arith, addChecked, fits, ↓reduceIte, Except.mapError, admitEntrants] at ok
    by_cases free : (u.set.core.filter (u.candidates.contains ·)).dedup.length < rc.CORE_SIZE.toNat
    · exfalso
      apply wait
      simp only [HeadUpdate.Admits, free, ↓reduceIte]
      simp only [free, ↓reduceIte, pure, Except.pure] at ok
      split at ok <;> try contradiction
      rename_i pair h
      obtain ⟨last, saved⟩ := pair
      exact ⟨_, _, h, (congrArg Prod.snd (Except.ok.inj ok)).symm⟩
    simp only [free, ↓reduceIte, u.can free] at ok
    by_cases short : s.coreEntryBalance + fresh < effectiveBalanceOf s i
    · simp [short, bind, Except.bind, pure, Except.pure] at ok
      rw [u.carry, ← ok.1]
      exact ⟨(UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt fits), short, free⟩
    · exfalso
      apply wait
      simp only [HeadUpdate.Admits, free, ↓reduceIte]
      simp only [short, ↓reduceIte, bind, Except.bind] at ok
      split at ok <;> try contradiction
      rename_i pair h
      obtain ⟨last, saved⟩ := pair
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> try contradiction
      exact ⟨_, last, saved, by assumption, h, (congrArg Prod.snd (Except.ok.inj ok)).symm⟩
  · simp [arith, addChecked, fits, Except.mapError] at ok

/-- A leak-free update admits the first entrant into an open seat even if its credit is zero. -/
theorem head_admitted_free {s next : RingState preset} {i fresh} (u : HeadUpdate s next i fresh config rc)
    (noLeak : isInInactivityLeak s.beacon = .ok false)
    (free : (u.set.core.filter (u.candidates.contains ·)).dedup.length < rc.CORE_SIZE.toNat) : u.Admits :=
  Classical.byContradiction fun wait => (u.waits noLeak wait).2.2 free

/-- A persistently eligible first entrant cannot wait through `k` consecutive leak-free updates
whose actual credits cover its balance. With constant balance `b`, zero initial credit and
fresh credit `r > 0`, the first such `k` is `ceil(b/r)`. A leak resets the clock. -/
theorem head_admitted_without_leak {k : Nat} {s : Nat → RingState preset} {i : ValidatorIndex}
    {fresh : Nat → Gwei} (u : ∀ t < k, HeadUpdate (s t) (s (t+1)) i (fresh t) config rc)
    (noLeak : ∀ t < k, isInInactivityLeak (s t).beacon = .ok false) (positive : 0 < k)
    (enough : (effectiveBalanceOf (s (k-1)) i).toNat ≤ (s 0).coreEntryBalance.toNat +
      ((List.range k).map fun t => (fresh t).toNat).sum) : ∃ t, ∃ h : t < k, (u t h).Admits := by
  by_contra absent
  push Not at absent
  have acc (n : Nat) (hn : n ≤ k) : (s n).coreEntryBalance.toNat = (s 0).coreEntryBalance.toNat +
      ((List.range n).map fun t => (fresh t).toNat).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : n < k := by omega
      rw [((u n h).waits (noLeak n h) (absent n h)).1, ih (by omega)]
      simp [List.range_succ, Nat.add_assoc]
  cases k with
  | zero => omega
  | succ n =>
    have h := ((u n (by omega)).waits (noLeak n (by omega)) (absent n (by omega))).2.1
    rw [← acc _ (by omega)] at enough
    exact (Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp h)) enough

/-- The two current-epoch reads of Altair justification at the ring pin: both read the same
epoch's set. The previous target balance is independent of the current target test. -/
def weighRingCurrent (s : RingState preset) (previous : Gwei) := do
  let total ← getTotalActiveBalance s
  let voters ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX (getCurrentEpoch s.beacon)
  let target ← accessor (getTotalBalance s.beacon voters)
  transition (weighJustificationAndFinalization s.beacon total previous target)

/-- Raw stake counts registry members once, before the one-increment floor in `getTotalBalance`. -/
def rawStake (s : RingState preset) (indices : List ValidatorIndex) :=
  sumMarked s.beacon.validators.data (markIndices s.beacon.validators.data.size indices)

private theorem balance_floor {s : RingState preset} {indices : List ValidatorIndex} {b : Gwei}
    (ok : accessor (getTotalBalance s.beacon indices) = .ok b) :
    b.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (rawStake s indices) := by
  unfold accessor getTotalBalance at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  have fits : rawStake s indices < 2 ^ 64 := by unfold rawStake; omega
  change (max _ (rawStake s indices).toUInt64).toNat = _
  simp [UInt64.toNat_max, Nat.mod_eq_of_lt fits]

/-- In one successful inner weighing with a supplied previous balance, two thirds of raw
current-set stake with timely, unslashed target flags suffices to justify the current checkpoint.
A genuine quorum also needs positive raw set stake. The converse fails for floored balances.
This step runs no outer genesis skip and the theorem gives no finalization guarantee. -/
theorem current_justified_of_target_quorum {s : RingState preset} {after : BeaconState preset .pq}
    {previous : Gwei} {active voters : List ValidatorIndex}
    (setRead : getActiveValidatorIndices s (getCurrentEpoch s.beacon) = .ok active)
    (votes : getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX (getCurrentEpoch s.beacon) =
      .ok voters) (quorum : rawStake s active * 2 ≤ rawStake s voters * 3)
    (ok : weighRingCurrent s previous = .ok after) :
    after.currentJustifiedCheckpoint.epoch = getCurrentEpoch s.beacon ∧
      getBlockRoot s.beacon (getCurrentEpoch s.beacon) = .ok after.currentJustifiedCheckpoint.root := by
  simp only [weighRingCurrent, getTotalActiveBalance, setRead, votes, bind, Except.bind] at ok
  split at ok <;> try contradiction
  rename_i total ht
  split at ok <;> try contradiction
  rename_i target hv
  have enough : total.toNat * 2 ≤ target.toNat * 3 := by
    rw [balance_floor ht, balance_floor hv]
    omega
  unfold transition at ok
  cases weigh : weighJustificationAndFinalization s.beacon total previous target with
  | error => simp [weigh, Except.mapError] at ok
  | ok result =>
    simp only [weigh, Except.mapError, Except.ok.injEq] at ok
    subst after
    simp only [weighJustificationAndFinalization, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at weigh
    obtain ⟨_, _, threshold, th, _, _, weight, wt, checkpoint, justified, _, _, _, _, _, _, _, _, rfl⟩ := weigh
    simp only [liftAccessor, liftArith, mulChecked] at th wt
    split at th <;> try contradiction
    split at wt <;> try contradiction
    cases th; cases wt
    have pass : total * 2 ≤ target * 3 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_mul, UInt64.toNat_mul, Nat.mod_eq_of_lt (by assumption : total.toNat * (2 : UInt64).toNat < 2^64),
        Nat.mod_eq_of_lt (by assumption : target.toNat * (3 : UInt64).toNat < 2^64)]
      exact enough
    simp only [pass, decide_true, justifyCheckpoint, ↓reduceIte, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at justified
    obtain ⟨root, read, rfl⟩ := justified
    exact ⟨rfl, by cases h : getBlockRoot s.beacon (getCurrentEpoch s.beacon) <;>
      simp_all [liftAccessor, Except.mapError]⟩

namespace LeakControl

/- Constructed states, not genesis traces. At slot 87 (end of epoch 10) the last finalized
epoch is 0. Keys 0 and 2 have balances 32 and 64 ETH. Only key 2 can have a target flag. -/
private def state (orbit : List ValidatorIndex) (voted : Bool) : RingState Preset.minimal :=
  let beacon := { EnterCoreControl.s0 with
    slot := 87
    finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
    currentEpochParticipation := fun _ => ⟨#[0, 0, if voted then 2 else 0], by
      cases voted <;> decide⟩ }
  (initialRingState beacon).withSet 10 ⟨10, [], orbit, orbit.length.toUInt64⟩

private def observe (orbit : List ValidatorIndex) (voted : Bool) := do
  let s := state orbit voted
  let leaking ← transition (isInInactivityLeak s.beacon)
  let active ← getActiveValidatorIndices s 10
  let voters ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX 10
  let total ← getTotalActiveBalance s
  let target ← accessor (getTotalBalance s.beacon voters)
  let after ← weighRingCurrent s Preset.minimal.EFFECTIVE_BALANCE_INCREMENT
  return (leaking, active, voters, total, target, after.currentJustifiedCheckpoint.epoch)

private theorem active_two (voted : Bool) : getActiveValidatorIndices (state [0, 2] voted) 10 =
    .ok [0, 2] := by
  change Except.ok (([0, 2] : List ValidatorIndex).mergeSort (· ≤ ·)) = _
  rw [List.mergeSort_of_pairwise (by decide)]

private theorem epoch_ten (voted : Bool) : getCurrentEpoch (state [0, 2] voted).beacon = 10 := by
  cases voted <;> decide +kernel

/-- Orbit alone reaches equality: the 64 ETH vote out of 96 ETH justifies epoch 10. -/
theorem orbit_only_justifies : (observe [0, 2] true).toOption =
    some (true, [0, 2], [2], 96000000000, 64000000000, 10) := by
  simp only [observe, weighRingCurrent, getTotalActiveBalance, getUnslashedParticipatingIndices,
    epoch_ten, active_two]
  decide +kernel

/-- With the same stake and no included target vote, the old checkpoint (epoch zero) stays. -/
theorem orbit_only_no_votes : (observe [0, 2] false).toOption =
    some (true, [0, 2], [], 96000000000, 1000000000, 0) := by
  simp only [observe, weighRingCurrent, getTotalActiveBalance, getUnslashedParticipatingIndices,
    epoch_ten, active_two]
  decide +kernel

/-- An entirely empty set has no voters. Both balance reads return one increment, so the
FFG arithmetic actually justifies; this is not evidence that any honest validator voted. -/
theorem empty_justifies_without_votes : (observe [] false).toOption =
    some (true, [], [], 1000000000, 1000000000, 10) := by decide +kernel

end LeakControl
end EthLib.Consensus.Ring
