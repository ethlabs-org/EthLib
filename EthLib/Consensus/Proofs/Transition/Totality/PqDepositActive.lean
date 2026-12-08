module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame
public import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt

/-!
# The active set that PQ pending deposits leave

A PQ credit never changes which positions of the registry are active at the current epoch.

It also keeps the effective balance at every position.

So the active total that sets the churn of a credit stays below its value at the epoch input.
-/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Each validator active at an epoch after is active before, with at most its effective balance. -/
def ActiveDominated (epoch : Epoch) (before after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), after.validators.data[i]? = some v →
    isActiveValidatorAtFork fork v epoch = true →
    ∃ w, before.validators.data[i]? = some w ∧ isActiveValidatorAtFork fork w epoch = true ∧
      v.effectiveBalance.toNat ≤ w.effectiveBalance.toNat

theorem ActiveDominated.refl (epoch : Epoch) (state : BeaconState preset fork) :
    ActiveDominated epoch state state :=
  fun _ _ found active => ⟨_, found, active, Nat.le_refl _⟩

theorem ActiveDominated.trans {epoch : Epoch} {a b c : BeaconState preset fork}
    (first : ActiveDominated epoch a b) (second : ActiveDominated epoch b c) :
    ActiveDominated epoch a c := by
  intro i v found active
  obtain ⟨w, foundB, activeB, le⟩ := second i v found active
  obtain ⟨x, foundA, activeA, le'⟩ := first i w foundB activeB
  exact ⟨x, foundA, activeA, le.trans le'⟩

/-- Appending an inactive validator keeps the active set. -/
private theorem ActiveDominated.of_push {epoch : Epoch} {a b : BeaconState preset fork}
    {new : Validator} (pushed : b.validators.data = a.validators.data.push new)
    (inactive : isActiveValidatorAtFork fork new epoch = false) : ActiveDominated epoch a b := by
  intro i v found active
  rw [pushed, Array.getElem?_push] at found
  split at found
  · cases found
    rw [inactive] at active
    cases active
  · exact ⟨v, found, active, Nat.le_refl _⟩

/-- The active total is at most the input's sum of effective balances.

No active index may have more effective balance than at the input. -/
private theorem activeTotal_le_input {s input : BeaconState preset fork} {total : Gwei}
    (active : getTotalActiveBalance s = .ok total)
    (kept : ∀ i ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      balanceAt s i.toNat ≤ balanceAt input i.toNat) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  obtain ⟨_, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok active)
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  apply max_le_max le_rfl
  let indices := getActiveValidatorIndices s (getCurrentEpoch s)
  have compare : Models.stake (fun i : UInt64 => balanceAt s i.toNat) indices.toFinset ≤
      Models.stake (fun i : UInt64 => balanceAt input i.toNat) indices.toFinset :=
    Finset.sum_le_sum fun i hi => kept i (List.mem_toFinset.mp hi)
  rw [sumMarked_markIndices_eq_stake]
  apply compare.trans
  rw [← sumMarked_markIndices_eq_stake, sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
  apply sum_map_le_sum_map
  intro j _
  split <;> omega

/-- The active total of a state whose active set the input dominates is at most the input's sum.

The sum is that of the effective balances. -/
theorem activeTotal_le_of_dominated {epoch : Epoch} {input s : BeaconState preset fork}
    {total : Gwei} (within : s.RegistryWithinLimit) (same : getCurrentEpoch s = epoch)
    (dominated : ActiveDominated epoch input s) (active : getTotalActiveBalance s = .ok total) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  refine activeTotal_le_input active fun i hi => ?_
  simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists] at hi
  obtain ⟨v, position, found, isActive, rfl⟩ := hi
  have found : s.validators.data[position]? = some v := by simpa using found
  have inside : position < s.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  rw [toNat_toUInt64_of_lt within inside]
  obtain ⟨w, foundInput, _, le⟩ := dominated position v found (same ▸ isActive)
  simp only [balanceAt, found, foundInput, Option.map_some, Option.getD_some]
  exact le

end EthLib.Consensus.PqDeposits

namespace EthLib.Consensus

open Base Uint64 PqDeposits

variable {preset : Preset} {fork : Base.Fork}

/-- A PQ credit adds no validator to the active set of the current epoch.

It keeps activity at every position, and the effective balance at every position of the registry.
-/
theorem applyPendingDepositPq_activeDominated {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (ok : applyPendingDepositPq config checks s pq d = .ok t) :
    ActiveDominated (getCurrentEpoch s) s t := by
  intro i v found active
  have same := (applyPendingDepositPq_forkActiveAt ok).2 i
  have activeAfter : isActiveAtFork t (getCurrentEpoch s) i = true := by
    simp [isActiveAtFork, found, active]
  rw [same] at activeAfter
  obtain ⟨w, foundBefore, activeBefore⟩ : ∃ w, s.validators.data[i]? = some w ∧
      isActiveValidatorAtFork fork w (getCurrentEpoch s) = true := by
    cases h : s.validators.data[i]? with
    | none => simp [isActiveAtFork, h] at activeAfter
    | some w =>
      simp only [isActiveAtFork, h, Option.map_some, Option.getD_some] at activeAfter
      exact ⟨w, rfl, activeAfter⟩
  obtain ⟨v', foundAfter, eff⟩ := applyPendingDepositPq_effectiveBalance_at ok i w foundBefore
  rw [found] at foundAfter
  cases foundAfter
  exact ⟨w, foundBefore, activeBefore, Nat.le_of_eq (congrArg UInt64.toNat eff)⟩

/-- The active total after a new validator is at most the input's sum of effective balances.

The active set of the state before it must be dominated by the input. -/
theorem activeTotal_addValidator_le_input {input s added : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei} {total : Gwei}
    (dominated : ActiveDominated (getCurrentEpoch s) input s) (within : added.RegistryWithinLimit)
    (add : addValidatorToRegistry s pubkey credentials amount = .ok added)
    (active : getTotalActiveBalance added = .ok total) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  have slot : getCurrentEpoch added = getCurrentEpoch s := by
    simp only [getCurrentEpoch, addValidatorToRegistry_slot add]
  refine activeTotal_le_of_dominated within slot (dominated.trans
    (ActiveDominated.of_push (addValidatorToRegistry_validators_eq_push add)
      (active_false_of_far rfl))) active

end EthLib.Consensus
