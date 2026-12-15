module

public import EthLib.Consensus.Proofs.Transition.RewardDeltas
import EthLib.Consensus.Proofs.Transition.Block

/-!
# From PQ, the rewards keep the balance of a validator that is not eligible

From PQ the flag deltas of the previous epoch's orbit are scaled, and a zero delta scales to zero.

So a validator that is not eligible keeps its balance through the rewards and penalties.

The deep pin reads it for a key that is not yet active (pq-orbit-swarm task 350).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A fold that keeps a property at each step keeps it to the end. -/
private theorem foldlM_keeps {α β ε : Type} (P : α → Prop) (f : α → β → Except ε α)
    (step : ∀ acc b res, f acc b = .ok res → P acc → P res) :
    ∀ (l : List β) (start result : α), P start → l.foldlM f start = .ok result → P result
  | [], start, result, holds, done => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
    exact done ▸ holds
  | b :: rest, start, result, holds, done => by
    rw [List.foldlM_cons] at done
    obtain ⟨mid, midOk, restOk⟩ := bind_ok_iff.mp done
    exact foldlM_keeps P f step rest mid result (step start b mid midOk holds) restOk

/-- One scaling of an entry keeps a zero entry at zero, at every position. -/
private theorem scale_getD_zero {values result : Array Gwei} {index : ValidatorIndex}
    {count : UInt64} {size : Nat} {j : Nat}
    (computed : (if inside : index.toNat < values.size then do
        let scaled ← liftAccessor (liftArith do
          divChecked (← mulChecked values[index.toNat] count) (← ofNatChecked size))
        return values.set index.toNat scaled inside
      else throw (TransitionError.accessor (.indexOutOfRange index)) :
        Except TransitionError (Array Gwei)) = .ok result)
    (zero : values.getD j 0 = 0) : result.getD j 0 = 0 := by
  split at computed
  · rename_i inside
    obtain ⟨value, valueOk, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_set]
    split
    · rename_i same
      subst same
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem inside,
        Option.getD_some] at zero
      have arith := liftAccessor_ok.mp valueOk
      simp only [liftArith] at arith
      have arith' := mapError_ok_iff.mp arith
      obtain ⟨product, productOk, rest⟩ := bind_ok_iff.mp arith'
      obtain ⟨bound, boundOk, quotientOk⟩ := bind_ok_iff.mp rest
      obtain ⟨-, productEq⟩ := mulChecked_ok_iff.mp productOk
      obtain ⟨-, quotientEq⟩ := divChecked_ok_iff.mp quotientOk
      rw [zero, UInt64.toNat_zero, Nat.zero_mul] at productEq
      rw [productEq, Nat.zero_div] at quotientEq
      simp only [Option.getD_some]
      exact UInt64.toNat_inj.mp (by rw [quotientEq, UInt64.toNat_zero])
    · rw [← Array.getD_eq_getD_getElem?]
      exact zero
  · cases computed

/-- Scaling the orbit's deltas keeps a zero entry at zero, at every position. -/
theorem scaleOrbitDeltas_getD_zero {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {deltas scaled : Array Gwei × Array Gwei}
    (ok : scaleOrbitDeltas state pq deltas = .ok scaled) {j : Nat}
    (reward : deltas.1.getD j 0 = 0) (penalty : deltas.2.getD j 0 = 0) :
    scaled.1.getD j 0 = 0 ∧ scaled.2.getD j 0 = 0 := by
  unfold scaleOrbitDeltas at ok
  obtain ⟨set, -, folded⟩ := bind_ok_iff.mp ok
  rw [← Array.foldlM_toList] at folded
  refine foldlM_keeps (fun d : Array Gwei × Array Gwei => d.1.getD j 0 = 0 ∧ d.2.getD j 0 = 0)
    _ (fun acc index res computed holds => ?_) _ deltas scaled ⟨reward, penalty⟩ folded
  obtain ⟨rewards, rewardsOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨penalties, penaltiesOk, done⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  exact ⟨scale_getD_zero rewardsOk holds.1, scale_getD_zero penaltiesOk holds.2⟩

/-- Scaling the orbit's deltas keeps a zero reward at zero, whatever the penalty. -/
theorem scaleOrbitDeltas_reward_getD_zero {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {deltas scaled : Array Gwei × Array Gwei}
    (ok : scaleOrbitDeltas state pq deltas = .ok scaled) {j : Nat}
    (reward : deltas.1.getD j 0 = 0) : scaled.1.getD j 0 = 0 := by
  unfold scaleOrbitDeltas at ok
  obtain ⟨set, -, folded⟩ := bind_ok_iff.mp ok
  rw [← Array.foldlM_toList] at folded
  refine foldlM_keeps (fun d : Array Gwei × Array Gwei => d.1.getD j 0 = 0)
    _ (fun acc index res computed holds => ?_) _ deltas scaled reward folded
  obtain ⟨rewards, rewardsOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨penalties, -, done⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  exact scale_getD_zero rewardsOk holds

/-- From PQ, the rewards and penalties keep the balance of a validator that is not eligible.

Its flag deltas and its inactivity deltas are zero, and scaling keeps them zero. -/
theorem processRewardsAndPenalties_balance_of_ineligible_pq {state after : BeaconState preset fork}
    (pq : .pq ≤ fork) (indexable : state.RegistryIndexable)
    (ok : processRewardsAndPenalties config state = .ok after) {i : Nat}
    (inside : i < state.validators.data.size)
    (ineligible : eligibleAtPosition state state.validators.data[i] i = false) {b : Gwei}
    (read : state.balances.data[i]? = some b) : after.balances.data[i]? = some b := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact read
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨raw, flags, inactivity, rawOk, scaledOk, -, inactivityOk, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis ok
  -- Each raw flag delta is zero at the validator, and so is its scaled form.
  have rawZero : ∀ delta ∈ raw, delta.1.getD i 0 = 0 ∧ delta.2.getD i 0 = 0 := by
    intro delta member
    obtain ⟨flag, _, computed⟩ := mapM_ok_mem rawOk _ member
    obtain ⟨_, _, _, _, _, _, _, _, entries⟩ := getFlagIndexDeltas_getD indexable computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact empty tested.symm
  have flagZero : ∀ delta ∈ flags, delta.1.getD i 0 = 0 ∧ delta.2.getD i 0 = 0 := by
    intro delta member
    obtain ⟨source, sourceIn, computed⟩ := mapM_ok_mem (scaledOk pq) _ member
    exact scaleOrbitDeltas_getD_zero pq computed (rawZero source sourceIn).1
      (rawZero source sourceIn).2
  have inactivityZero : inactivity.1.getD i 0 = 0 ∧ inactivity.2.getD i 0 = 0 := by
    obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
      inactivityOk
    obtain ⟨eligible, tested, reward, penalty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact ⟨reward, penalty (.inl tested.symm)⟩
  have zero : ∀ delta ∈ flags ++ [inactivity],
      delta.1.getD i 0 = 0 ∧ delta.2.getD i 0 = 0 := by
    intro delta member
    rcases List.mem_append.mp member with flag | last
    · exact flagZero delta flag
    · obtain rfl := List.mem_singleton.mp last
      exact inactivityZero
  have unchanged : ∀ (ds : List (Array Gwei × Array Gwei)),
      (∀ d ∈ ds, d.1.getD i 0 = 0 ∧ d.2.getD i 0 = 0) →
      ds.foldl (fun balance delta =>
        saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) b = b := by
    intro ds
    induction ds with
    | nil => exact fun _ => rfl
    | cons d ds ih =>
      intro empty
      obtain ⟨reward, penalty⟩ := empty d List.mem_cons_self
      simp only [List.foldl_cons, reward, penalty, UInt64.add_zero]
      have same : saturatingSub b 0 = b := by
        simp [saturatingSub]
        exact fun zero => zero.symm
      rw [same]
      exact ih (fun d member => empty d (List.mem_cons_of_mem _ member))
  have value := (balances i).1 inside
  rw [read, Option.map_some, unchanged _ zero] at value
  exact value

/-- **From PQ, the rewards and penalties do not raise the balance of a slashed validator.**

A slashed validator is outside every set of unslashed participants, so each flag reward is zero.

Scaling keeps those rewards zero, and the inactivity deltas hold no reward.

Only penalties remain, and a penalty stops the balance at zero. -/
theorem processRewardsAndPenalties_balance_le_of_slashed_pq
    {state after : BeaconState preset fork}
    (pq : .pq ≤ fork) (indexable : state.RegistryIndexable)
    (ok : processRewardsAndPenalties config state = .ok after) {i : Nat}
    (inside : i < state.validators.data.size)
    (slashed : state.validators.data[i].slashed = true) {b : Gwei}
    (read : state.balances.data[i]? = some b) :
    ∃ b', after.balances.data[i]? = some b' ∧ b'.toNat ≤ b.toNat := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact ⟨b, read, Nat.le_refl _⟩
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨raw, flags, inactivity, rawOk, scaledOk, -, inactivityOk, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis ok
  have index : i.toUInt64.toNat = i := by
    unfold BeaconState.RegistryIndexable at indexable
    have size : UInt64.size = 2 ^ 64 := rfl
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  -- The validator is outside every set of unslashed participants.
  have outside : ∀ {flagIndex : UInt64} {epoch : Epoch} {participating : List ValidatorIndex},
      getUnslashedParticipatingIndices state altair flagIndex epoch = .ok participating →
      i.toUInt64 ∉ participating := by
    intro _ _ _ computed member
    obtain ⟨-, ⟨validator, found, unslashed⟩, -⟩ :=
      mem_getUnslashedParticipatingIndices computed _ member
    rw [getValidator_eq_ok_iff, index, Array.getElem?_eq_getElem inside,
      Option.some.injEq] at found
    rw [← found, slashed] at unslashed
    exact Bool.noConfusion unslashed
  -- Each raw flag reward is zero at the validator, and so is its scaled form.
  have rawZero : ∀ delta ∈ raw, delta.1.getD i 0 = 0 := by
    intro delta member
    obtain ⟨flag, _, computed⟩ := mapM_ok_mem rawOk _ member
    obtain ⟨participating, _, _, _, participatingOk, _, _, _, entries⟩ :=
      getFlagIndexDeltas_getD indexable computed
    obtain ⟨eligible, -, empty, present⟩ := entries i inside
    cases eligible
    · exact (empty rfl).1
    · obtain ⟨_, _, -, absent⟩ := present rfl
      exact (absent (outside participatingOk)).1
  have zero : ∀ delta ∈ flags ++ [inactivity], delta.1.getD i 0 = 0 := by
    intro delta member
    rcases List.mem_append.mp member with flag | last
    · obtain ⟨source, sourceIn, computed⟩ := mapM_ok_mem (scaledOk pq) _ flag
      exact scaleOrbitDeltas_reward_getD_zero pq computed (rawZero source sourceIn)
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
        inactivityOk
      obtain ⟨_, _, reward, _⟩ := entries i inside
      exact reward
  have lowered : ∀ (ds : List (Array Gwei × Array Gwei)) (start : Gwei),
      (∀ d ∈ ds, d.1.getD i 0 = 0) →
      (ds.foldl (fun balance delta =>
        saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) start).toNat ≤
        start.toNat := by
    intro ds
    induction ds with
    | nil => exact fun _ _ => Nat.le_refl _
    | cons d ds ih =>
      intro start empty
      simp only [List.foldl_cons, empty d List.mem_cons_self, UInt64.add_zero]
      refine Nat.le_trans (ih _ (fun d member => empty d (List.mem_cons_of_mem _ member))) ?_
      unfold saturatingSub
      split
      · rename_i lt
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
        omega
      · simp
  have value := (balances i).1 inside
  rw [read, Option.map_some] at value
  exact ⟨_, value, lowered _ _ zero⟩

end EthLib.Consensus
