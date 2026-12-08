module

public import EthLib.Consensus.Proofs.Transition.Totality.PotentialSteps
public import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Transition.Totality.Supply

/-!
# Proofs: from PQ, the pending deposits move the supply potential

A deposit to a known key credits its amount, and may book a seat.

A deposit to a new key adds a validator with the amount, which books a seat or starts its exit.

A booking writes only the churn and the epochs of activation and eligibility, which no share reads.

So each deposit raises the supply potential by at most its amount, and the stage does not raise it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A state keeps what each share of another reads.

It keeps the size of the registry, the balances, the slashings and the queue.

Each validator keeps its flag, its epochs of exit and withdrawal and its effective balance. -/
private def SharesKept (s t : BeaconState preset fork) : Prop :=
  t.validators.data.size = s.validators.data.size ∧ t.balances = s.balances ∧
    t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
    ∀ (j : Nat) (v : Validator), s.validators.data[j]? = some v → ∃ w : Validator,
      t.validators.data[j]? = some w ∧
      w.slashed = v.slashed ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch ∧ w.effectiveBalance = v.effectiveBalance

private theorem SharesKept.refl (s : BeaconState preset fork) : SharesKept s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ v read => ⟨v, read, rfl, rfl, rfl, rfl⟩⟩

private theorem SharesKept.trans {a b c : BeaconState preset fork} (one : SharesKept a b)
    (two : SharesKept b c) : SharesKept a c := by
  obtain ⟨size, balances, slashings, pending, each⟩ := one
  obtain ⟨size', balances', slashings', pending', each'⟩ := two
  refine ⟨size'.trans size, balances'.trans balances, slashings'.trans slashings,
    pending'.trans pending, fun j v read => ?_⟩
  obtain ⟨w, atB, s1, e1, w1, f1⟩ := each j v read
  obtain ⟨x, atC, s2, e2, w2, f2⟩ := each' j w atB
  exact ⟨x, atC, s2.trans s1, e2.trans e1, w2.trans w1, f2.trans f1⟩

/-- A kept state has the same supply potential, and one balance for each validator. -/
private theorem SharesKept.potential {s t : BeaconState preset fork} (kept : SharesKept s t)
    (matched : BalancesMatch s) (epoch : Nat) :
    BalancesMatch t ∧ supplyPotential t epoch = supplyPotential s epoch := by
  obtain ⟨size, balances, slashings, pending, each⟩ := kept
  refine ⟨by unfold BalancesMatch at matched ⊢; rw [balances, size, matched], ?_⟩
  rw [supplyPotential_eq, supplyPotential_eq, size, slashedBalanceSum_eq_of_slashings slashings,
    pendingDepositSum_eq_of_pendingDeposits pending]
  congr 2
  refine List.map_congr_left fun j member => ?_
  unfold potentialShareAt
  rw [balances]
  cases read : s.validators.data[j]? with
  | none =>
    have outside : s.validators.data.size ≤ j := Array.getElem?_eq_none_iff.mp read
    have none : t.validators.data[j]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
    rw [none]
  | some v =>
    obtain ⟨w, atT, slashed, exit, withdrawable, effective⟩ := each j v read
    rw [atT]
    simp only [Option.map_some, Option.getD_some]
    exact potentialShare_congr slashed exit withdrawable effective _ epoch

/-- A write of a validator that keeps what its share reads. -/
private theorem SharesKept.setValidatorAt {s t : BeaconState preset fork} {i : Nat}
    {v w : Validator} (found : s.validators.data[i]? = some v)
    (set : s.setValidatorAt i w = .ok t) (slashed : w.slashed = v.slashed)
    (exit : w.exitEpoch = v.exitEpoch) (withdrawable : w.withdrawableEpoch = v.withdrawableEpoch)
    (effective : w.effectiveBalance = v.effectiveBalance) : SharesKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨by simp [BeaconState.putValidator], rfl, rfl, rfl, fun j u read => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  by_cases same : j = i
  · subst same
    rw [found, Option.some.injEq] at read
    subst read
    exact ⟨w, Array.getElem?_set_self inside, slashed, exit, withdrawable, effective⟩
  · rw [Array.getElem?_set_ne inside (Ne.symm same)]
    exact ⟨u, read, rfl, rfl, rfl, rfl⟩

/-- A write of a validator by index that keeps what its share reads. -/
private theorem SharesKept.setValidator {s t : BeaconState preset fork} {i : ValidatorIndex}
    {v w : Validator} (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (slashed : w.slashed = v.slashed) (exit : w.exitEpoch = v.exitEpoch)
    (withdrawable : w.withdrawableEpoch = v.withdrawableEpoch)
    (effective : w.effectiveBalance = v.effectiveBalance) : SharesKept s t := by
  rw [setValidator_eq_setValidatorAt] at set
  exact SharesKept.setValidatorAt (getValidator_eq_ok_iff.mp found) set slashed exit withdrawable
    effective

/-- From PQ, a booking of an activation writes only the churn and the epochs of activation. -/
private theorem sharesKept_moveToActiveValidator {s t : BeaconState preset fork}
    {perEpoch : Gwei} {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    {forkEpoch epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : SharesKept s t := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, _, found, _, set, rfl, _⟩ := moved
  refine SharesKept.trans ?_ (SharesKept.setValidator found set rfl rfl rfl rfl)
  -- The booking writes only the churn.
  exact ⟨rfl, rfl, rfl, rfl, fun _ v read => ⟨v, read, rfl, rfl, rfl, rfl⟩⟩

/-- From PQ, a replacement writes only the churn and the epochs of activation and eligibility. -/
private theorem sharesKept_replaceSmallest {s t : BeaconState preset fork} {perEpoch : Gwei}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    {path : PqDeposits.Admission} {forkEpoch : Epoch} {won : Bool}
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) : SharesKept s t := by
  unfold PqDeposits.replaceSmallest at replaced
  simp only [bind, Except.bind, pure, Except.pure] at replaced
  repeat' (split at replaced <;> try cases replaced)
  all_goals try exact SharesKept.refl _
  rename_i _ _ old i chosen _ moved scheduled _ set
  obtain ⟨entered, epoch⟩ := moved
  have booked : SharesKept s entered := by
    unfold PqDeposits.schedule at scheduled
    obtain ⟨⟨first, bookedEpoch⟩, firstOk, rest⟩ := bind_ok_iff.mp scheduled
    have kept := sharesKept_moveToActiveValidator firstOk
    cases path with
    | fromReserve =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      exact rest.1 ▸ kept
    | newValidator =>
      obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, write, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, -⟩ := rest
      exact kept.trans (SharesKept.setValidator found write rfl rfl rfl rfl)
  -- The replaced signer keeps what its share reads.
  obtain ⟨current, atCurrent, slashed, exit, withdrawable, effective⟩ :=
    booked.2.2.2.2 i old (PqDeposits.replacementTarget_best chosen).1
  exact booked.trans (SharesKept.setValidatorAt atCurrent set slashed.symm exit.symm
    withdrawable.symm effective.symm)

/-- From PQ, a pending deposit raises the supply potential by at most its amount.

A top-up credits the amount, and may book a seat, which writes no share.

A new key adds a validator with the amount, which then books a seat or starts its exit. -/
theorem applyPendingDepositPq_potential {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {deposit : PendingDeposit} (computed : applyPendingDepositPq config checks s pq deposit = .ok t)
    (matched : BalancesMatch s) (epoch : Nat) :
    BalancesMatch t ∧ t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + deposit.amount.toNat := by
  -- A step that adds at most the amount, then a kept state.
  have close {mid : BeaconState preset fork} (one : BalancesMatch mid ∧
      mid.slashings = s.slashings ∧ mid.pendingDeposits = s.pendingDeposits ∧
      supplyPotential mid epoch ≤ supplyPotential s epoch + deposit.amount.toNat)
      (kept : SharesKept mid t) :
      BalancesMatch t ∧ t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
        supplyPotential t epoch ≤ supplyPotential s epoch + deposit.amount.toNat := by
    obtain ⟨matchedMid, slashings, pending, bound⟩ := one
    obtain ⟨matchedT, same⟩ := kept.potential matchedMid epoch
    exact ⟨matchedT, kept.2.2.1.trans slashings, kept.2.2.2.1.trans pending, same ▸ bound⟩
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    obtain ⟨_, slashings, pending, bound⟩ := increaseBalance_potential credit epoch
    have matchedCredited : BalancesMatch credited := by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
      unfold BalancesMatch at matched ⊢
      simpa [BeaconState.putBalance] using matched
    refine close ⟨matchedCredited, slashings, pending, bound⟩ ?_
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      exact sharesKept_replaceSmallest replace
    · cases rest
      exact SharesKept.refl _
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest
    exact ⟨matched, rfl, rfl, Nat.le_add_right _ _⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
  have first := addValidatorToRegistry_potential matched add epoch
  have matchedAdded : BalancesMatch added := by
    obtain ⟨validators, balances⟩ := addValidatorToRegistry_push add matched
    unfold BalancesMatch at matched ⊢
    rw [validators, balances, Array.size_push, Array.size_push, matched]
  -- A validator that does not take a seat starts to exit, from no exit.
  have refund {u : BeaconState preset fork} (fast : (do
      let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      BalancesMatch u ∧ u.slashings = s.slashings ∧ u.pendingDeposits = s.pendingDeposits ∧
        supplyPotential u epoch ≤ supplyPotential s epoch + deposit.amount.toNat := by
    simp only [bind_ok_iff, liftAccessor_ok] at fast
    obtain ⟨withdrawable, _, set⟩ := fast
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    -- The validator at the new index is the one of the deposit, which has no exit.
    have stored : added.validators.data[index.toNat] = v := by
      have read := getValidator_eq_ok_iff.mp found
      rw [Array.getElem?_eq_getElem inside] at read
      exact Option.some.inj read
    have fresh : v.exitEpoch = FAR_FUTURE_EPOCH := by
      have read := getValidator_eq_ok_iff.mp found
      rw [addValidatorToRegistry_validators_eq_push add,
        (getIndexForNewValidator_ok_iff.mp indexOk).2, Array.getElem?_push_size] at read
      rw [← Option.some.inj read]
      rfl
    have lowered := supplyPotential_putValidator added inside
      { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := withdrawable } epoch
      fun balance => by
        rw [stored]
        refine potentialShare_le_of_far fresh ?_ ?_ balance epoch <;> rfl
    refine ⟨?_, first.1, first.2.1, Nat.le_trans lowered first.2.2⟩
    unfold BalancesMatch at matchedAdded ⊢
    simpa [BeaconState.putValidator] using matchedAdded
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨_, won⟩, replace, finish⟩ := branch
    cases won
    · exact refund finish
    cases finish
    -- The registration of the key writes no share.
    exact close ⟨matchedAdded, first⟩
      ((sharesKept_replaceSmallest replace).trans ⟨rfl, rfl, rfl, rfl,
        fun _ v read => ⟨v, read, rfl, rfl, rfl, rfl⟩⟩)
  · exact refund branch

/-- From PQ, the pending deposits of an epoch do not raise the supply potential.

An applied deposit moves its amount from the queue to the shares, or less.

A postponed deposit stays in the queue, and the slashings stay. -/
theorem supplyPotential_processPendingDepositsPq {a b : BeaconState preset fork}
    {pq : .pq ≤ fork} {electra : .pectra ≤ fork} (matched : BalancesMatch a)
    (computed : processPendingDeposits config checks a electra
      (fun s => applyPendingDepositPq config checks s pq) = .ok b) (epoch : Nat) :
    BalancesMatch b ∧ slashedBalanceSum b = slashedBalanceSum a ∧
      supplyPotential b epoch ≤ supplyPotential a epoch := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Deposits applied in order raise the potential by at most their amounts.
  have raised := foldlM_ok_weighted
    (fun (s : BeaconState preset fork) c => BalancesMatch s ∧ s.slashings = a.slashings ∧
      s.pendingDeposits = a.pendingDeposits ∧ supplyPotential s epoch ≤ supplyPotential a epoch + c)
    (·.amount.toNat)
    (fun _ _ _ _ ⟨holds, slashings, pending, bound⟩ step => by
      obtain ⟨holds', slashings', pending', bound'⟩ :=
        applyPendingDepositPq_potential step holds epoch
      exact ⟨holds', slashings'.trans slashings, pending'.trans pending,
        (Nat.le_trans bound' (Nat.add_le_add_right bound _)).trans
          (Nat.le_of_eq (Nat.add_assoc _ _ _))⟩)
    (c := 0) ⟨matched, rfl, rfl, by omega⟩ run.applies
  obtain ⟨matchedNext, slashings, pending, bound⟩ := raised
  have sameSlashed : slashedBalanceSum run.result = slashedBalanceSum a :=
    slashedBalanceSum_eq_of_slashings slashings
  refine ⟨matchedNext, sameSlashed, ?_⟩
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  -- The queue before is the prefix that the epoch reads, then the rest.
  have queued : pendingDepositSum run.next = pendingAmount run.read + pendingAmount run.rest := by
    rw [pendingDepositSum_eq_of_pendingDeposits pending, pendingDepositSum_of_electra electra,
      run.split]
    simp only [pendingAmount, List.map_append, List.sum_append_nat]
  -- The result has the shares of the state after the deposits, and the new queue.
  have shares : supplyPotential run.result epoch + pendingDepositSum run.next =
      supplyPotential run.next epoch + pendingAmount run.pending.data.toList := by
    have pendingResult : pendingDepositSum run.result = pendingAmount run.pending.data.toList := by
      rw [pendingDepositSum_of_electra electra]
    have slashedSame : slashedBalanceSum run.result = slashedBalanceSum run.next := rfl
    have sharesSame : ((List.range run.result.validators.data.size).map
        (potentialShareAt run.result epoch)).sum =
        ((List.range run.next.validators.data.size).map (potentialShareAt run.next epoch)).sum :=
      rfl
    rw [supplyPotential_eq, supplyPotential_eq, pendingResult, slashedSame, sharesSame]
    omega
  have before : pendingDepositSum a = pendingDepositSum run.next :=
    (pendingDepositSum_eq_of_pendingDeposits pending).symm
  rw [run.pushed] at shares
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts queued shares bound
  omega

end EthLib.Consensus
