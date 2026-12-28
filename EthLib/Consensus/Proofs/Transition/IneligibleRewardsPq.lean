module

public import EthLib.Consensus.Proofs.Transition.RewardDeltas
import EthLib.Consensus.Proofs.Transition.Block

/-!
# From PQ, the rewards keep the balance of a validator that is not eligible

From PQ the flag deltas of the previous epoch's unslashed orbit members are scaled.

A zero delta scales to zero.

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
    {deltas scaled : RewardsAndPenalties}
    (ok : scaleOrbitDeltas state pq deltas = .ok scaled) {j : Nat}
    (reward : deltas.rewards.getD j 0 = 0) (penalty : deltas.penalties.getD j 0 = 0) :
    scaled.rewards.getD j 0 = 0 ∧ scaled.penalties.getD j 0 = 0 := by
  unfold scaleOrbitDeltas at ok
  obtain ⟨set, -, folded⟩ := bind_ok_iff.mp ok
  rw [← Array.foldlM_toList] at folded
  refine foldlM_keeps
    (fun d : RewardsAndPenalties => d.rewards.getD j 0 = 0 ∧ d.penalties.getD j 0 = 0) _
    (fun acc index res computed holds => ?_) _ deltas scaled ⟨reward, penalty⟩ folded
  obtain ⟨validator, -, computed⟩ := bind_ok_iff.mp computed
  -- A slashed member keeps both arrays; any other member is scaled.
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  obtain ⟨rewards, rewardsOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨penalties, penaltiesOk, done⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  exact ⟨scale_getD_zero rewardsOk holds.1, scale_getD_zero penaltiesOk holds.2⟩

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
  have rawZero : ∀ delta ∈ raw, delta.rewards.getD i 0 = 0 ∧ delta.penalties.getD i 0 = 0 := by
    intro delta member
    obtain ⟨flag, _, computed⟩ := mapM_ok_mem rawOk _ member
    obtain ⟨_, _, _, _, _, _, _, _, entries⟩ := getFlagIndexDeltas_getD indexable computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact empty tested.symm
  have flagZero : ∀ delta ∈ flags, delta.rewards.getD i 0 = 0 ∧ delta.penalties.getD i 0 = 0 := by
    intro delta member
    obtain ⟨source, sourceIn, computed⟩ := mapM_ok_mem (scaledOk pq) _ member
    exact scaleOrbitDeltas_getD_zero pq computed (rawZero source sourceIn).1
      (rawZero source sourceIn).2
  have inactivityZero : inactivity.rewards.getD i 0 = 0 ∧ inactivity.penalties.getD i 0 = 0 := by
    obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
      inactivityOk
    obtain ⟨eligible, tested, reward, penalty, _⟩ := entries i inside
    rw [ineligible] at tested
    exact ⟨reward, penalty (.inl tested.symm)⟩
  have zero : ∀ delta ∈ flags ++ [inactivity],
      delta.rewards.getD i 0 = 0 ∧ delta.penalties.getD i 0 = 0 := by
    intro delta member
    rcases List.mem_append.mp member with flag | last
    · exact flagZero delta flag
    · obtain rfl := List.mem_singleton.mp last
      exact inactivityZero
  have unchanged : ∀ (ds : List RewardsAndPenalties),
      (∀ d ∈ ds, d.rewards.getD i 0 = 0 ∧ d.penalties.getD i 0 = 0) →
      ds.foldl (fun balance delta =>
        saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0)) b = b := by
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

end EthLib.Consensus
