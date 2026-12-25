module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# Proofs: a supply potential that bounds the slashed balances

The slashings record the effective balance of each validator that is slashed.

The supply does not bound them.

From Electra a block can lower a balance far below its effective balance.

A slashing later in that epoch records the effective balance.

The potential counts each validator that can still be slashed at the larger of the two.

It counts the slashed validators by the slashings that recorded them, while they are kept.

It also counts the pending deposits.

A validator with an exit, at or past its withdrawable epoch, cannot be slashed.

It counts at its balance: only a slashing moves a withdrawable epoch that is set.

That keeps the potential from rising when a consolidation moves the balance of its source.

From Izar a validator whose key is derived from a BLS key counts at its balance too.

A late registration can move that whole balance to the queue at once, so nothing else may count.

Nobody can sign for a derived key, so a slashing of such a validator is an excluded case.

So the potential should rise only by what flows in: deposits, rewards and whistleblower rewards.

The upgrade to Electra also adds, once, what it queues for slashed validators.

The potential is read at the current epoch during the blocks of an epoch.

It is read at the next epoch across the epoch transition, and it falls as the epoch grows.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The share of one validator in the supply potential, at an epoch.

A slashed validator has none, since the slashings counted it when it was slashed.

A validator with an exit, at or past its withdrawable epoch, has its balance.

Any other one has the larger of its balance and its effective balance. -/
def potentialShare (validator : Validator) (balance epoch : Nat) : Nat :=
  if validator.slashed then 0
  else if validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ validator.withdrawableEpoch.toNat ≤ epoch then
    balance
  else max balance validator.effectiveBalance.toNat

open Classical in
/-- The share of one validator in the supply potential, at a fork.

From Izar an unslashed validator with a derived key has only its balance.

A late registration moves that balance to the queue, whatever its effective balance is. -/
noncomputable def forkShare (fork : Fork) (validator : Validator) (balance epoch : Nat) : Nat :=
  if .pq ≤ fork ∧ DerivedKey validator.pubkey then if validator.slashed then 0 else balance
  else potentialShare validator balance epoch

/-- Before Izar the share does not read the key. -/
theorem forkShare_of_lt_pq (early : fork < .pq) (validator : Validator) (balance epoch : Nat) :
    forkShare fork validator balance epoch = potentialShare validator balance epoch :=
  ite_eq_right fun both => Nat.not_le_of_lt early both.1

/-- From Izar the share of an unslashed validator with a derived key is its balance. -/
theorem forkShare_of_derived (pq : .pq ≤ fork) {validator : Validator}
    (derived : DerivedKey validator.pubkey) (unslashed : validator.slashed = false)
    (balance epoch : Nat) : forkShare fork validator balance epoch = balance := by
  simp [forkShare, pq, derived, unslashed]

/-- The share of a validator with another key does not read the fork. -/
theorem forkShare_of_not_derived {validator : Validator}
    (other : .pq ≤ fork → ¬ DerivedKey validator.pubkey) (balance epoch : Nat) :
    forkShare fork validator balance epoch = potentialShare validator balance epoch :=
  ite_eq_right fun both => other both.1 both.2

/-- A slashed validator has no share. -/
theorem forkShare_of_slashed {validator : Validator} (slashed : validator.slashed = true)
    (balance epoch : Nat) : forkShare fork validator balance epoch = 0 := by
  simp [forkShare, potentialShare, slashed]

/-- The share at a fork is at most the share that reads no key. -/
theorem forkShare_le (fork : Fork) (validator : Validator) (balance epoch : Nat) :
    forkShare fork validator balance epoch ≤ potentialShare validator balance epoch := by
  unfold forkShare potentialShare
  split
  · split
    · exact Nat.zero_le _
    · split <;> omega
  · exact Nat.le_refl _

/-- The share of a validator does not grow from one fork to a later one. -/
theorem forkShare_le_of_fork_le {fork post : Fork} (later : fork ≤ post) (validator : Validator)
    (balance epoch : Nat) :
    forkShare post validator balance epoch ≤ forkShare fork validator balance epoch := by
  by_cases both : .pq ≤ fork ∧ DerivedKey validator.pubkey
  · have reached : .pq ≤ post := Nat.le_trans both.1 later
    simp [forkShare, both, reached]
  · exact (forkShare_le post validator balance epoch).trans_eq (ite_eq_right both).symm

/-- A new record with the key and the flag of the old one has at most its share.

The two shares that read no key must be in that order. -/
theorem forkShare_le_of {old new : Validator} (key : new.pubkey = old.pubkey)
    (slashed : new.slashed = old.slashed) {balance epoch : Nat}
    (le : potentialShare new balance epoch ≤ potentialShare old balance epoch) :
    forkShare fork new balance epoch ≤ forkShare fork old balance epoch := by
  unfold forkShare
  rw [key, slashed]
  split
  · exact Nat.le_refl _
  · exact le

/-- The supply potential of a state, at an epoch.

It is the slashed balances, the pending deposits, and the share of each validator.

During the blocks of an epoch it is read at that epoch.

Across the epoch transition it is read at the next one. -/
noncomputable def supplyPotential (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  slashedBalanceSum state + pendingDepositSum state +
    ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map fun validator =>
        forkShare fork validator ((state.balances.data[j]?).map (·.toNat) |>.getD 0) epoch).getD
          0).sum

/-- The share of a validator does not grow with the epoch. -/
theorem potentialShare_anti (validator : Validator) (balance : Nat) {early late : Nat}
    (le : early ≤ late) :
    potentialShare validator balance late ≤ potentialShare validator balance early := by
  unfold potentialShare
  split
  · exact Nat.le_refl _
  · by_cases exited : validator.exitEpoch = FAR_FUTURE_EPOCH
    · simp [exited]
    · simp only [ne_eq, exited, not_false_eq_true, true_and]
      split <;> split <;> omega

/-- The share at a fork does not grow with the epoch. -/
theorem forkShare_anti (fork : Fork) (validator : Validator) (balance : Nat) {early late : Nat}
    (le : early ≤ late) :
    forkShare fork validator balance late ≤ forkShare fork validator balance early := by
  unfold forkShare
  split
  · exact Nat.le_refl _
  · exact potentialShare_anti validator balance le

/-- The supply potential does not grow with the epoch. -/
theorem supplyPotential_anti (state : BeaconState preset fork) {early late : Nat}
    (le : early ≤ late) : supplyPotential state late ≤ supplyPotential state early := by
  unfold supplyPotential
  refine Nat.add_le_add_left (sum_map_le_sum_map fun j _ => ?_) _
  cases state.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some validator => exact forkShare_anti fork validator _ le

/-- The slashed balances are at most the supply potential. -/
theorem slashedBalanceSum_le_supplyPotential (state : BeaconState preset fork) (epoch : Nat) :
    slashedBalanceSum state ≤ supplyPotential state epoch := by
  unfold supplyPotential
  omega

end EthLib.Consensus
