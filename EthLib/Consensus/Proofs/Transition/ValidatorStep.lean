module

public import EthLib.Consensus.Proofs.Transition.Totality.Genesis
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Proposers
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Card
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.DepositCarryCore
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.SlotCap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Data.UInt

/-!
# The facts that one step keeps for every validator

One induction over the steps of a run carries the facts about each validator that later proofs read.

They cover the cap of the effective balance, the assigned exits and the withdrawable epochs.

They also cover the balance that a validator holds before its activation.

The topic modules state them for a run, a block and an epoch.

The declarations here serve those modules only, in a namespace that is not a stable interface.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Before Izar the pointwise order of activation and exit has no exception. -/
private theorem activationExitOrder_of_lt_pq {f : Fork} {s : BeaconState preset f}
    (early : f < .izar)
    (ordered : ∀ v ∈ s.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.izar ≤ f ∧ PqUnqueuedExit config v)) :
    ActivationExitOrder s := fun v member =>
  (ordered v member).resolve_right fun escaped => absurd escaped.1 (Nat.not_le_of_lt early)

/-- At genesis, each validator's effective balance is at most the cap of its credentials. -/
theorem Genesis.effectiveBalance_capped {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ∀ validator ∈ g.state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset g.fork validator := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact (initializeBeaconStateFromEth1_withinBudget 0 (Nat.le_refl _) initialized).capped

namespace Internal

/-- Unassigned validators retain their effective-balance funding and eligibility threshold. -/
def UnassignedEligibleBalance {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH →
    (∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) ∧ v.slashed = false

/-- From Electra, an eligible key that is not yet active keeps its activation reserve. -/
def ScheduledEligibleBalanceElectra {f : Fork} (s : BeaconState preset f) : Prop :=
  .pectra ≤ f → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) →
    getCurrentEpoch s < v.activationEpoch →
    ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧ v.slashed = false

/-- Before Electra, a scheduled key keeps its activation reserve until it becomes active. -/
def ScheduledEligibleBalance {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat) : Prop :=
  f < .pectra → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

/-- A scheduled key keeps its activation reserve until it becomes active. -/
private def ScheduledFree {f : Fork} (s : BeaconState preset f)
    (cutoff : Nat := (getCurrentEpoch s).toNat) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    cutoff < v.activationEpoch.toNat → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance ∧
      ((getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
        ∃ balance, s.balances.data[i]? = some balance ∧ v.effectiveBalance ≤ balance) ∧
      v.slashed = false

private theorem ScheduledFree.restrict {f : Fork} {s : BeaconState preset f}
    {before after : Nat} (held : ScheduledFree s before) (later : before ≤ after) :
    ScheduledFree s after := by
  intro i v found future assigned
  exact held i v found (Nat.lt_of_le_of_lt later future) assigned

private theorem ScheduledFree.reframe {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {before after : Nat}
    (held : ScheduledFree s before) (later : before ≤ after)
    (forward : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (validators : t.validators.data = s.validators.data)
    (balances : t.balances.data = s.balances.data) :
    ScheduledFree t after := by
  intro i v found future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held
    i v (validators ▸ found) (Nat.lt_of_le_of_lt later future) assigned
  refine ⟨minimum, ?_, unslashed⟩
  intro distant
  obtain ⟨b, located, low⟩ := funding (by omega)
  exact ⟨b, by rw [balances]; exact located, low⟩

/-- A live candidate owns capped funding; assignment replaces it by a permanent MEB charge. -/
def preKeyCharge {f : Fork} (candidate : Nat → Bool)
    (s : BeaconState preset f) (i : Nat) : Nat :=
  if candidate i then
    ((s.validators.data[i]?).map fun v =>
      if v.activationEpoch = FAR_FUTURE_EPOCH then
        max v.effectiveBalance.toNat
          (min ((s.balances.data[i]?.map UInt64.toNat).getD 0)
            (maxEffectiveBalanceAtFork preset f v).toNat)
      else preset.MAX_EFFECTIVE_BALANCE.toNat).getD 0
  else 0

private theorem preKeyCharge_balance {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (credit : Nat → Nat)
    (growth : ∀ i, ((t.balances.data[i]?.map UInt64.toNat).getD 0) ≤
      ((s.balances.data[i]?.map UInt64.toNat).getD 0) + credit i) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i + credit i := by
  intro i
  have paid := growth i
  unfold preKeyCharge
  rw [same]
  split
  · cases found : s.validators.data[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      split <;> omega
  · omega

private theorem preKeyCharge_same {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (balances : t.balances = s.balances) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  intro i
  simp only [preKeyCharge, same, balances]

private theorem preKeyCharge_sum_range {f : Fork} (candidate : Nat → Bool)
    (s : BeaconState preset f) {size : Nat} (contains : s.validators.data.size ≤ size) :
    (∑ i ∈ Finset.range size, preKeyCharge candidate s i) =
      ∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i := by
  symm
  apply Finset.sum_subset (Finset.range_mono contains)
  intro i _ outside
  have absent : s.validators.data[i]? = none := Array.getElem?_eq_none (by
    simpa only [Finset.mem_range, not_lt] using outside)
  simp only [preKeyCharge, absent, Option.map_none, Option.getD_none, ite_self]

private theorem preKeyCharge_notRaised {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (lowered : ∀ i, BalanceNotRaised i s t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  have growth := preKeyCharge_balance candidate same (fun _ => 0) (by
    intro i
    cases after : t.balances.data[i]? with
    | none => simp only [Option.map_none, Option.getD_none, Nat.zero_le]
    | some b =>
      obtain ⟨a, before, low⟩ := lowered i b after
      simpa only [after, before, Option.map_some, Option.getD_some, Nat.add_zero] using
        UInt64.le_iff_toNat_le.mp low)
  simpa only [Nat.add_zero] using growth

private theorem preKeyCharge_of_live_balances {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (same : t.validators.data = s.validators.data)
    (matched : BalancesMatch s)
    (balances : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ balance,
      s.balances.data[i]? = some balance → t.balances.data[i]? = some balance) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, same, found, Option.map_none, Option.getD_none]
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · have inside : i < s.balances.data.size := by
        rw [matched]
        exact (Array.getElem?_eq_some_iff.mp found).1
      have read := Array.getElem?_eq_getElem inside
      simp only [preKeyCharge, same, found, pending, ↓reduceIte, Option.map_some,
        Option.getD_some, read, balances i v found pending _ read]
    · simp only [preKeyCharge, same, found, pending, ↓reduceIte, Option.map_some,
        Option.getD_some]

/-- At genesis, unassigned validators are funded and none is eligible yet. -/
private theorem genesis_unassigned_eligible_balance {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    UnassignedEligibleBalance g.state := by
  intro i v found pending
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨funded, unassigned, unslashed⟩ := initializeBeaconStateFromEth1_unassigned_eligibility
    initialized i v found pending
  refine ⟨funded, ?_, unslashed⟩
  exact fun assigned => False.elim (assigned unassigned)

private theorem UnassignedEligibleBalance.transfer
    -- Two states, possibly at two different forks.
    {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- An unassigned validator funded in `s` stays funded in `t`.
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v → v.activationEpoch = FAR_FUTURE_EPOCH →
      s.balances.data[i]? = some b → v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    -- The unassigned validators of `t` keep them too.
    UnassignedEligibleBalance t := by
  intro i v found pending
  have before := same ▸ found
  obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held i v before pending
  exact ⟨balances i v b before pending read low, eligible, unslashed⟩

private theorem UnassignedEligibleBalance.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  apply held.transfer (t := s.putBalance index.toNat inside amount) rfl
  intro i v b found pending read low
  by_cases same : index.toNat = i
  · subst i
    exact ⟨amount, by simp [BeaconState.putBalance], floor v found pending⟩
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem UnassignedEligibleBalance.increase {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (ok : increaseBalance s index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (s.balances.data[index.toNat] + amount)) rfl
  intro i v b _ _ read low
  by_cases same : index.toNat = i
  · subst i
    have equal := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
    subst b
    refine ⟨s.balances.data[index.toNat] + amount, by simp [BeaconState.putBalance], ?_⟩
    apply UInt64.le_trans low
    apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem UnassignedEligibleBalance.decrease {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : UnassignedEligibleBalance s)
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : decreaseBalance s index amount = .ok t) : UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (Uint64.saturatingSub s.balances.data[index.toNat] amount)) rfl
  intro i v b found pending read low
  have different : index.toNat ≠ i := by
    rintro rfl
    exact assigned v found pending
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem UnassignedEligibleBalance.add {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : UnassignedEligibleBalance s) (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.validators.data.size = s.balances.data.size := matched.symm
  intro i v found pending
  rw [validators, Array.getElem?_push] at found
  split at found
  · rename_i equal
    cases found
    refine ⟨⟨amount, ?_, ?_⟩, fun impossible => (impossible rfl).elim, rfl⟩
    · simp [balances, equal, sizes]
    · apply UInt64.le_iff_toNat_le.mpr
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply Nat.le_trans (Nat.min_le_left _ _)
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
  · rename_i different
    obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held i v found pending
    exact ⟨⟨b, by simpa [balances, Array.getElem?_push, ← sizes, different] using read, low⟩,
      eligible, unslashed⟩

private theorem UnassignedEligibleBalance.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validators before and after it.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- If `w` is unassigned, then `v` was unassigned too.
    (kept : w.activationEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧
      -- The effective balance of `w` is at most that of `v`.
      w.effectiveBalance ≤ v.effectiveBalance ∧
      -- If `w` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) ∧
      -- And `w` is not slashed.
      w.slashed = false) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    obtain ⟨before, lower, eligible, unslashed⟩ := kept pending
    obtain ⟨⟨b, located, funded⟩, _, _⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) before
    exact ⟨⟨b, located, UInt64.le_trans lower funded⟩, eligible, unslashed⟩
  · exact held j old read pending

private theorem queueForActivation_eligibility
    -- A state, and a validator `v` before and `w` after the activation queue.
    {f : Fork} {s : BeaconState preset f}
    {v w : Validator}
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- If `v` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance)
    -- The activation queue turns `v` into `w`.
    (ok : queueForActivation s v = .ok w) :
    -- The effective balance stays.
    w.effectiveBalance = v.effectiveBalance ∧
      -- The activation epoch stays.
      w.activationEpoch = v.activationEpoch ∧
      -- The slashed flag stays.
      w.slashed = v.slashed ∧
      -- If `w` has an eligibility epoch, its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) := by
  obtain ⟨_, rfl, -, kept⟩ := queueForActivation_ok ok
  refine ⟨rfl, rfl, rfl, fun assigned => ?_⟩
  cases queued : isEligibleForActivationQueue preset f v
  · exact eligible (kept queued ▸ assigned)
  · unfold isEligibleForActivationQueue at queued
    split at queued
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at queued
      exact UInt64.le_trans activation queued.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at queued
      exact UInt64.le_of_eq queued.2.symm

/-- A whole minimum effective balance survives an update backed by that much balance. -/
private theorem updatedEffectiveBalance_minimum {cap balance effective result : Gwei}
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (old : preset.MAX_EFFECTIVE_BALANCE ≤ effective)
    (funded : preset.MAX_EFFECTIVE_BALANCE ≤ balance)
    (capped : preset.MAX_EFFECTIVE_BALANCE ≤ cap)
    (updated : updatedEffectiveBalance preset cap balance effective = .ok result) :
    preset.MAX_EFFECTIVE_BALANCE ≤ result := by
  rcases updatedEffectiveBalance_cases updated with rfl | rfl
  · exact old
  · apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_min, toNat_rounded]
    apply Nat.le_min.mpr
    constructor
    · have whole := congrArg UInt64.toNat aligned
      simp only [UInt64.toNat_mod, UInt64.toNat_zero] at whole
      simpa only [whole, Nat.sub_zero] using
        Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          (UInt64.le_iff_toNat_le.mp funded)
    · exact UInt64.le_iff_toNat_le.mp capped

private theorem ScheduledFree.transfer
    -- Two states, possibly at two different forks.
    {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- The current epoch of `t` is at or after that of `s`.
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- A key scheduled after the next epoch of `s` that is funded in `s` is still funded in `t`.
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v →
      (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → s.balances.data[i]? = some b →
      v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
    -- In `t`, each key scheduled after its current epoch keeps its activation reserve.
    ScheduledFree t := by
  intro i v found future assigned
  have before := same ▸ found
  have pending : (getCurrentEpoch s).toNat < v.activationEpoch.toNat :=
    Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp forward) future
  obtain ⟨minimum, funding, unslashed⟩ :=
    held i v before pending assigned
  refine ⟨minimum, ?_, unslashed⟩
  intro distant
  have pendingFar : (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat := by
    have mono := UInt64.le_iff_toNat_le.mp forward
    omega
  obtain ⟨b, read, low⟩ := funding pendingFar
  exact balances i v b before pendingFar assigned read low

private theorem ScheduledFree.increase {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (ok : increaseBalance s index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (s.balances.data[index.toNat] + amount)) (UInt64.le_refl _) rfl
  intro i v b _ _ _ read low
  by_cases same : index.toNat = i
  · subst i
    have equal := Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
    subst b
    refine ⟨s.balances.data[index.toNat] + amount, by simp [BeaconState.putBalance], ?_⟩
    apply UInt64.le_trans low
    apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem ScheduledFree.decrease {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (active : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≤ getCurrentEpoch s)
    (ok : decreaseBalance s index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  apply held.transfer (t := s.putBalance index.toNat inside
    (Uint64.saturatingSub s.balances.data[index.toNat] amount))
    (UInt64.le_refl _) rfl
  intro i v b found future _ read low
  have different : index.toNat ≠ i := by
    rintro rfl
    have le := UInt64.le_iff_toNat_le.mp (active v found)
    omega
  refine ⟨b, ?_, low⟩
  simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, different] using read

private theorem ScheduledFree.setBalance {f : Fork}
    {s t : BeaconState preset f} {index amount : UInt64}
    (held : ScheduledFree s)
    (floor : ∀ v, s.validators.data[index.toNat]? = some v →
      getCurrentEpoch s < v.activationEpoch → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      v.effectiveBalance ≤ amount)
    (ok : s.setBalance index amount = .ok t) : ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := setBalance_ok ok
  apply held.transfer (t := s.putBalance index.toNat inside amount) (UInt64.le_refl _) rfl
  intro i v b found distant assigned read low
  by_cases same : index.toNat = i
  · subst i
    exact ⟨amount, by simp [BeaconState.putBalance],
      floor v found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned⟩
  · refine ⟨b, ?_, low⟩
    simpa [BeaconState.putBalance, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same] using read

private theorem ScheduledFree.effective
    -- A state `s`, the state `t` after one update, the validator `v`, its balance and the result.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    -- In `s`, each key scheduled after the next epoch keeps its activation reserve.
    (held : ScheduledFree s ((getCurrentEpoch s).toNat + 1))
    -- `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The cap of each validator of `s` is at least `MAX_EFFECTIVE_BALANCE`.
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- The balance at the position `i` of `s` is `balance`.
    (read : getBalanceAt s i = .ok balance)
    -- The update reads a cap `cap`.
    {cap : Gwei}
    -- The cap of the update is the effective balance of `v` or the cap of `v`.
    (capOf : cap = v.effectiveBalance ∨ cap = maxEffectiveBalanceAtFork preset f v)
    -- The update of the effective balance of `v`, under that cap, gives `result`.
    (scalar : updatedEffectiveBalance preset cap balance v.effectiveBalance = .ok result)
    -- Writing `v` with the effective balance `result` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    -- In `t`, each key scheduled after the next epoch of `s` keeps its activation reserve.
    ScheduledFree t ((getCurrentEpoch s).toNat + 1) := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨minimum, funding, unslashed⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) future assigned
    obtain ⟨b, owned, funded⟩ := funding future
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    have capped : preset.MAX_EFFECTIVE_BALANCE ≤ cap := by
      rcases capOf with rfl | rfl
      · exact minimum
      · exact caps v (mem_of_getValidatorAt found)
    refine ⟨updatedEffectiveBalance_minimum aligned minimum (UInt64.le_trans minimum funded)
      capped scalar, fun _ => ⟨balance, owned, ?_⟩, unslashed⟩
    rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
    · exact funded
    · exact lower
  · exact held j w located future assigned

private theorem ScheduledFree.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validator `w` written.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {w : Validator}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- Assume `w` is scheduled after the current epoch.
    (kept : getCurrentEpoch s < w.activationEpoch →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      -- Its effective balance is at least `MAX_EFFECTIVE_BALANCE`.
      preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
        -- If it is scheduled after the next epoch, the balance at `i` in `s` covers it.
        ((getCurrentEpoch s).toNat + 1 < w.activationEpoch.toNat →
          ∃ b, s.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b) ∧
        -- And `w` is not slashed.
        w.slashed = false) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j old read future assigned
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at read
  split at read
  · rename_i equal
    subst j
    cases read
    exact kept (UInt64.lt_iff_toNat_lt.mpr future) assigned
  · exact held j old read future assigned

private theorem ScheduledFree.setValidatorAt_kept {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    (held : ScheduledFree s) (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i w = .ok t)
    (epoch : w.activationEpoch = v.activationEpoch)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (flag : w.slashed = v.slashed) : ScheduledFree t := by
  apply held.setValidatorAt set
  intro future assigned
  obtain ⟨minimum, funding, unslashed⟩ := held i v
    (getValidatorAt_eq_ok_iff.mp found)
    (by simpa only [epoch] using UInt64.lt_iff_toNat_lt.mp future) (epoch ▸ assigned)
  simpa only [epoch, effective, flag] using And.intro minimum (And.intro funding unslashed)

private theorem ScheduledFree.add {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (held : ScheduledFree s) (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    ScheduledFree t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have slot : t.slot = s.slot := addValidatorToRegistry_slot ok
  intro i v found future assigned
  rw [validators, Array.getElem?_push] at found
  split at found
  · cases found
    exact (assigned rfl).elim
  · rename_i different
    have input := held i v found (by simpa only [getCurrentEpoch, slot] using future) assigned
    refine ⟨input.1, ?_, input.2.2⟩
    intro distant
    obtain ⟨b, located, low⟩ := input.2.1 (by simpa only [getCurrentEpoch, slot] using distant)
    refine ⟨b, ?_, low⟩
    rw [balances, Array.getElem?_push]
    split
    · rename_i equal
      have sizes : s.balances.data.size = s.validators.data.size := matched
      exact (different (equal.trans sizes)).elim
    · exact located

private theorem UnassignedEligibleBalance.effective
    -- A state `s`, the state `t` after one update, the validator `v`, its balance and the result.
    {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The cap of each validator of `s` is at least `MAX_EFFECTIVE_BALANCE`.
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v)
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- The balance at the position `i` of `s` is `balance`.
    (read : getBalanceAt s i = .ok balance)
    -- The update reads a cap `cap`.
    {cap : Gwei}
    -- The cap of the update is the effective balance of `v` or the cap of `v`.
    (capOf : cap = v.effectiveBalance ∨ cap = maxEffectiveBalanceAtFork preset f v)
    -- The update of the effective balance of `v`, under that cap, gives `result`.
    (scalar : updatedEffectiveBalance preset cap balance v.effectiveBalance = .ok result)
    -- Writing `v` with the effective balance `result` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j w located pending
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at located
  split at located
  · rename_i equal
    subst j
    cases located
    obtain ⟨⟨b, owned, funded⟩, eligible, unslashed⟩ :=
      held i v (getValidatorAt_eq_ok_iff.mp found) pending
    have equal := Option.some.inj (owned.symm.trans (getBalanceAt_eq_ok_iff.mp read))
    subst b
    refine ⟨⟨balance, owned, ?_⟩, ?_, unslashed⟩
    · rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨lower, _⟩
      · exact funded
      · exact lower
    · intro queued
      have old := eligible queued
      have capped : preset.MAX_EFFECTIVE_BALANCE ≤ cap := by
        rcases capOf with rfl | rfl
        · exact old
        · exact caps v (mem_of_getValidatorAt found)
      exact updatedEffectiveBalance_minimum aligned old (UInt64.le_trans old funded) capped scalar
  · exact held j w located pending

private theorem UnassignedEligibleBalance.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- Each unassigned validator of `s` becomes withdrawable after the current epoch.
    (unwithdrawable : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → getCurrentEpoch s < v.withdrawableEpoch)
    -- From Electra, no pending partial withdrawal names an unassigned validator.
    (unqueued : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ electra : .pectra ≤ f,
        ∀ pending ∈ (s.pendingPartialWithdrawals electra).data,
          pending.validatorIndex.toNat ≠ i)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.transfer same
  intro i v b found pending read low
  obtain ⟨later, located, retained⟩ := processWithdrawals_capped ok found
    (unwithdrawable i v found pending) (unqueued i v found pending) (UInt64.le_refl _) b read
  refine ⟨later, located, ?_⟩
  have bound := capped v (Array.mem_of_getElem? found)
  exact UInt64.le_trans (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.le_min.mpr ⟨UInt64.le_iff_toNat_le.mp low, UInt64.le_iff_toNat_le.mp bound⟩)
    (UInt64.le_trans retained (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.min_le_left _ _))

private theorem UnassignedEligibleBalance.ineligible {f : Fork} {s : BeaconState preset f}
    {i : Nat} {v : Validator} (held : UnassignedEligibleBalance s)
    (found : s.validators.data[i]? = some v) (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isEligibleValidator f (getPreviousEpoch s) v = .ok false := by
  have unslashed := (held i v found pending).2.2
  have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
    simp only [isActiveValidator, pending, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases later : FAR_FUTURE_EPOCH ≤ getPreviousEpoch s
    · apply Or.inr
      have bound := v.exitEpoch.toNat_lt
      have high := UInt64.le_iff_toNat_le.mp later
      intro less
      have low := UInt64.lt_iff_toNat_lt.mp less
      change 18446744073709551615 ≤ (getPreviousEpoch s).toNat at high
      omega
    · exact Or.inl later
  simp [isEligibleValidator, isActiveValidatorAtFork, inactive, unslashed, pure, Except.pure]

/-- A validator that is not eligible for the rewards is not eligible at its position either. -/
private theorem eligibleAtPosition_false {f : Fork} {s : BeaconState preset f} {i : Nat}
    {v : Validator} (prePq : f < .pq) (found : s.validators.data[i]? = some v)
    (ineligible : isEligibleValidator f (getPreviousEpoch s) v = .ok false) :
    eligibleAtPosition s v i = false := by
  cases eligible : eligibleAtPosition s v i
  · rfl
  obtain ⟨-, decided⟩ := isEligibleValidator_eq_ok_iff.mp ineligible
  rcases eligibleAtPosition_active_or_slashed (AttestingSetsWellFormed.of_lt prePq s).active
      found eligible with active | ⟨slashed, later⟩
  · simp [isActiveValidatorAtFork, active] at decided
  · simp [slashed, later] at decided

private theorem rewardsAltair_ineligible_balance {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (ineligible : isEligibleValidator f (getPreviousEpoch s) v = .ok false)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact read
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have equal : s.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  -- Before PQ the flag deltas are not scaled.
  obtain ⟨flags, scaled, inactivity, flagged, -, raw, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis ok
  have same : scaled = flags := raw (Nat.not_le_of_lt prePq)
  subst scaled
  have zero (delta) (member : delta ∈ flags ++ [inactivity]) :
      delta.rewards.getD i 0 = 0 ∧ delta.penalties.getD i 0 = 0 := by
    rcases List.mem_append.mp member with flag | last
    · obtain ⟨j, _, computed⟩ := mapM_ok_mem flagged _ flag
      obtain ⟨_, _, _, _, _, _, _, _, entries⟩ :=
        getFlagIndexDeltas_getD indexable computed
      obtain ⟨eligible, tested, empty, _⟩ := entries i inside
      rw [equal, eligibleAtPosition_false prePq found ineligible] at tested
      exact empty tested.symm
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_, _, entries⟩ := getInactivityPenaltyDeltas_getD_of_altair altair indexable
        penalized
      obtain ⟨eligible, tested, reward, penalty, _⟩ := entries i inside
      rw [equal, eligibleAtPosition_false prePq found ineligible] at tested
      exact ⟨reward, penalty (.inl tested.symm)⟩
  have folded : (flags ++ [inactivity]).foldl (fun balance delta =>
      Uint64.saturatingSub (balance + delta.rewards.getD i 0)
        (delta.penalties.getD i 0)) b = b := by
    have unchanged : ∀ (ds : List RewardsAndPenalties),
        (∀ d ∈ ds, d.rewards.getD i 0 = 0 ∧ d.penalties.getD i 0 = 0) →
        ds.foldl (fun balance delta =>
          Uint64.saturatingSub (balance + delta.rewards.getD i 0)
            (delta.penalties.getD i 0)) b = b := by
      intro ds
      induction ds with
      | nil => exact fun _ => rfl
      | cons d ds ih =>
        intro empty
        obtain ⟨reward, penalty⟩ := empty d List.mem_cons_self
        simp only [List.foldl_cons, reward, penalty, UInt64.add_zero]
        have unchanged : Uint64.saturatingSub b 0 = b := by
          simp [Uint64.saturatingSub]
          exact fun zero => zero.symm
        rw [unchanged]
        exact ih (fun d member => empty d (List.mem_cons_of_mem _ member))
    exact unchanged _ zero
  have value := (balances i).1 inside
  rw [read] at value
  change t.balances.data[i]? = some _ at value
  dsimp only at value
  rw [folded] at value
  exact value

private theorem UnassignedEligibleBalance.rewardsAltair_balance {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v) (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b :=
  rewardsAltair_ineligible_balance prePq altair indexable ok found (held.ineligible found pending)
    read

private theorem ScheduledFree.ineligible {f : Fork} {s : BeaconState preset f}
    (held : ScheduledFree s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (future : getCurrentEpoch s < v.activationEpoch)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    isEligibleValidator f (getPreviousEpoch s) v = .ok false := by
  have unslashed := (held i v found (UInt64.lt_iff_toNat_lt.mp future) assigned).2.2
  have inactive : isActiveValidator v (getPreviousEpoch s) = false := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    exact UInt64.not_le.mpr
      (UInt64.lt_of_le_of_lt (getPreviousEpoch_le s) future)
  simp [isEligibleValidator, isActiveValidatorAtFork, inactive, unslashed, pure, Except.pure]

private theorem ScheduledFree.rewardsAltair {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable)
    (held : ScheduledFree s)
    (ok : processRewardsAndPenalties config s = .ok t) : ScheduledFree t := by
  have same : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  have slot : t.slot = s.slot := by rw [processRewardsAndPenalties_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    same _
  intro i v b found future assigned read low
  exact ⟨b, rewardsAltair_ineligible_balance prePq altair indexable ok found
    (held.ineligible found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read, low⟩

private theorem UnassignedEligibleBalance.rewardsAltair {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) : UnassignedEligibleBalance t := by
  apply held.transfer (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found pending read low
  exact ⟨b, held.rewardsAltair_balance prePq altair indexable ok found pending read, low⟩

private theorem preKeyCharge_rewardsAltair {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (prePq : f < .pq) (altair : .altair ≤ f)
    (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  have registry : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  intro i
  cases found : s.validators.data[i]? with
  | none => simp only [preKeyCharge, registry, found, Option.map_none, Option.getD_none]
  | some v =>
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨⟨b, read, _⟩, _⟩ := held i v found pending
      have same := held.rewardsAltair_balance prePq altair indexable ok found pending read
      simp only [preKeyCharge, registry, found, read, same]
    · simp only [preKeyCharge, registry, found, Option.map_some, pending, ↓reduceIte]

private theorem preKeyCharge_slashings {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) (ok : processSlashings s = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i :=
  preKeyCharge_notRaised candidate (by rw [processSlashings_frame ok])
    (balanceNotRaised_processSlashings ok)

private theorem rewardsPhase0_ineligible_balance {f : Fork}
    {s t : BeaconState preset f} (before : f < .altair)
    (ok : processRewardsAndPenalties config s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (ineligible : isEligibleValidator f (getPreviousEpoch s) v = .ok false)
    (read : s.balances.data[i]? = some b) :
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · obtain rfl := Except.ok.inj ((processRewardsAndPenalties_genesis config genesis).symm.trans ok)
    exact ⟨b, read, UInt64.le_refl _⟩
  have early : f < .glamsterdam := Nat.lt_trans before (by decide)
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have equal : s.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨rewards, penalties, deltas, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before genesis ok
  obtain ⟨source, target, head, inclusion, inactivity, sourced, targeted, headed,
    included, penalized, entries⟩ := getAttestationDeltas_getD before deltas
  have component {attestations : Array (PendingAttestation preset)}
      {deltas : RewardsAndPenalties}
      (computed : getAttestationComponentDeltas s attestations = .ok deltas) :
      deltas.penalties.getD i 0 = 0 := by
    obtain ⟨_, _, _, _, _, _, entries⟩ :=
      getAttestationComponentDeltas_getD
        (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [equal, eligibleAtPosition_false (Nat.lt_trans before (by decide)) found ineligible]
      at tested
    exact (empty tested.symm).2
  have sourceZero : source.penalties.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp sourced
    exact component computed
  have targetZero : target.penalties.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp targeted
    exact component computed
  have headZero : head.penalties.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp headed
    exact component computed
  have inactivityZero : inactivity.penalties.getD i 0 = 0 := by
    obtain ⟨_, leak, _, quiet, leaking⟩ := getInactivityPenaltyDeltas_getD_of_lt_altair
      before (BeaconState.RegistryWithinLimit.indexable (s.validators.size_le early)) penalized
    cases leak with
    | false => exact quiet rfl i
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, entries⟩ := leaking rfl
      obtain ⟨eligible, tested, empty, _⟩ := entries i inside
      rw [equal, ineligible, Except.ok.injEq] at tested
      exact empty tested.symm
  have penaltyZero : penalties.getD i 0 = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [sourceZero, targetZero, headZero, inactivityZero] using (entries i inside).2
  obtain ⟨old, located, fits, value⟩ := (balances i).1 inside
  obtain rfl := Option.some.inj (read.symm.trans located)
  refine ⟨b + rewards.getD i 0, ?_, ?_⟩
  · have zero (amount : Gwei) : Uint64.saturatingSub amount 0 = amount := by
      simp [Uint64.saturatingSub]
      exact fun equal => equal.symm
    simpa only [penaltyZero, zero] using value
  · apply UInt64.le_iff_toNat_le.mpr
    rw [Uint64.toNat_add_of_lt fits]
    omega

private theorem UnassignedEligibleBalance.rewards {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s)
    (ok : processRewardsAndPenalties config s = .ok t) : UnassignedEligibleBalance t := by
  by_cases altair : .altair ≤ f
  · exact held.rewardsAltair prePq altair indexable ok
  apply held.transfer (by rw [processRewardsAndPenalties_frame ok])
  intro i v b found pending read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem ScheduledFree.rewards {f : Fork}
    {s t : BeaconState preset f} (prePq : f < .pq) (indexable : s.RegistryIndexable)
    (held : ScheduledFree s)
    (ok : processRewardsAndPenalties config s = .ok t) : ScheduledFree t := by
  by_cases altair : .altair ≤ f
  · exact held.rewardsAltair prePq altair indexable ok
  have same : t.validators.data = s.validators.data := by
    rw [processRewardsAndPenalties_frame ok]
  have slot : t.slot = s.slot := by rw [processRewardsAndPenalties_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    same _
  intro i v b found future assigned read low
  obtain ⟨c, located, raised⟩ := rewardsPhase0_ineligible_balance (Nat.lt_of_not_le altair)
    ok found (held.ineligible found (UInt64.lt_iff_toNat_lt.mpr (by omega)) assigned) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem slashings_unslashed_balance {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v) (unslashed : v.slashed = false)
    (read : s.balances.data[i]? = some b) : t.balances.data[i]? = some b := by
  have notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) v := by
    intro due
    simp [SlashingPenaltyDue, unslashed] at due
  by_cases electra : .pectra ≤ f
  · obtain ⟨_, _, _, _, balances⟩ := processSlashings_balances_of_electra electra
      indexable ok
    obtain ⟨w, located, value⟩ := (balances i).1 (Array.getElem?_eq_some_iff.mp found).1
    obtain rfl := Option.some.inj (found.symm.trans located)
    simpa [read, notDue] using value
  · obtain ⟨_, _, _, _, balances⟩ := processSlashings_balances_of_lt_electra
      (Nat.lt_of_not_le electra) ok
    obtain ⟨w, located, value⟩ := (balances i).1 (Array.getElem?_eq_some_iff.mp found).1
    obtain rfl := Option.some.inj (found.symm.trans located)
    simpa [read, notDue] using value

private theorem UnassignedEligibleBalance.slashings {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : UnassignedEligibleBalance s) (ok : processSlashings s = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (by rw [processSlashings_frame ok])
  intro i v b found pending read low
  exact ⟨b, slashings_unslashed_balance indexable ok found (held i v found pending).2.2 read, low⟩

private theorem ScheduledFree.slashings {f : Fork}
    {s t : BeaconState preset f} (indexable : s.RegistryIndexable)
    (held : ScheduledFree s) (ok : processSlashings s = .ok t) :
    ScheduledFree t := by
  have same : t.validators.data = s.validators.data := by rw [processSlashings_frame ok]
  have slot : t.slot = s.slot := by rw [processSlashings_frame ok]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) same _
  intro i v b found future assigned read low
  exact ⟨b, slashings_unslashed_balance indexable ok found
    (held i v found (by omega) assigned).2.2 read, low⟩

private theorem attestation_balance_not_lowered {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (ok : processAttestation config checks s parentSlot attestation = .ok t)
    (i : Nat) (b : Gwei) (read : s.balances.data[i]? = some b) :
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, balances⟩ :=
      processAttestationAltair_balance ok
    obtain ⟨now, located, value⟩ := balances i b read
    refine ⟨now, located, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [value]
    exact Nat.le_add_right _ _
  · obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      exact ⟨b, by rw [show _ = s.balances from congrArg (·.balances) rest]; exact read,
        UInt64.le_refl _⟩

private theorem UnassignedEligibleBalance.attestation {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : UnassignedEligibleBalance s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (congrArg (·.data) (processAttestation_registry ok).1)
  intro i v b _ _ read low
  obtain ⟨c, located, raised⟩ := attestation_balance_not_lowered ok i b read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem ScheduledFree.attestation {f : Fork}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : ScheduledFree s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    ScheduledFree t := by
  have slot := (frame_processAttestation ok).slot
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl])
    (congrArg (·.data) (processAttestation_registry ok).1)
  intro i v b _ _ _ read low
  obtain ⟨c, located, raised⟩ := attestation_balance_not_lowered ok i b read
  exact ⟨c, located, UInt64.le_trans low raised⟩

private theorem sync_member_not_unassigned
    -- The state `s` is of the fork `f`.
    {f : Fork} {s : BeaconState preset f}
    -- The fork `f` is Altair or later, and `members` is an array of validator indices.
    {altair : .altair ≤ f ∧ f < .izar} {members : Array ValidatorIndex}
    -- The keys of the current sync committee map to the indices `members` in the registry.
    (mapped : (s.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey s) = .ok members)
    -- The position `i` of the registry holds `v`.
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    -- No key of the current sync committee is the key of `v`.
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey)
    -- The index `member` is among `members`.
    {member : ValidatorIndex} (named : member ∈ members.toList) :
    -- That index is not `i`.
    member.toNat ≠ i := by
  intro same
  have onList : (s.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
      (validatorIndexOfPubkey s) = .ok members.toList := by
    rw [← Array.toList_mapM, mapped]
    rfl
  obtain ⟨key, keyed, image⟩ := mapM_ok_mem onList member named
  unfold validatorIndexOfPubkey at image
  split at image
  · rename_i position located
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at image
    obtain ⟨there, equal⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    rw [(Uint64.ofNatChecked_ok_iff.mp image).2] at same
    subst i
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst v
    exact excluded key (by simpa using keyed) (beq_iff_eq.mp equal.1).symm
  · cases image

private theorem sync_excluded_balance_not_lowered
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .izar}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t)
    {i : Nat} {v : Validator} {b : Gwei}
    -- The position `i` of the registry holds `v`.
    (found : s.validators.data[i]? = some v)
    -- No key of the current sync committee is the key of `v`.
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    -- The balance of `i` in `s` is `b`.
    (read : s.balances.data[i]? = some b) :
    -- The balance of `i` in `t` is at least `b`.
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c := by
  obtain ⟨reward, proposerReward, members, chosen, _, _, mapped, _, balances⟩ :=
    processSyncAggregate_balance ok
  obtain ⟨final, located, value⟩ := balances i b read
  have apart : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := by
    intro member inside
    exact sync_member_not_unassigned mapped found excluded
      (List.of_mem_zip (by simpa only [Array.toList_zip] using inside)).1
  refine ⟨final, located, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [value]
  apply List.foldlRecOn (motive := fun n : Nat => b.toNat ≤ n)
    (members.zip aggregate.syncCommitteeBits.bits.toArray).toList _ (Nat.le_refl _)
  intro balance previous member inside
  by_cases signed : member.2 = true
  · simp only [signed, ↓reduceIte]
    omega
  · simpa [signed, apart member inside] using previous

private theorem UnassignedEligibleBalance.sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .izar}
    {aggregate : SyncAggregate preset}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- No key of the current sync committee is the key of an unassigned validator.
    (excluded : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply held.transfer (by rw [shape])
  intro i v b found pending read low
  obtain ⟨c, located, raised⟩ :=
    sync_excluded_balance_not_lowered ok found (excluded i v found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

/-- Before Izar, ordered preset caps and retained compounding credentials make a cap monotone. -/
private theorem maxEffectiveBalanceAtFork_mono {f h : Fork} {v w : Validator}
    (caps : CapOrder preset) (early : h < .izar)
    (forks : f ≤ h)
    (credentials : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true) :
    maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset h w := by
  have beforeH : ¬ Fork.izar ≤ h := Nat.not_le_of_lt early
  have beforeF : ¬ Fork.izar ≤ f := fun izar => beforeH (Nat.le_trans izar forks)
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  simp only [beforeF, beforeH, ↓reduceIte]
  split <;> rename_i before
  · have later : Fork.pectra ≤ h := Nat.le_trans before forks
    rw [ite_eq_left later]
    split <;> rename_i compound
    · rw [ite_eq_left (credentials compound)]
      exact UInt64.le_refl _
    · split
      · exact caps.compounding
      · exact UInt64.le_refl _
  · split
    · split
      · exact UInt64.le_trans caps.activation caps.compounding
      · exact caps.activation
    · exact UInt64.le_refl _

/-- Equal credentials give the same compounding test. -/
private theorem compounding_eq_of_credentials {v w : Validator}
    (same : w.withdrawalCredentials = v.withdrawalCredentials) :
    hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v := by
  simp only [hasCompoundingWithdrawalCredential, same]

/-- Before Izar the cap of a validator is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem maxEffectiveBalanceAtFork_le_electra {f : Fork} (caps : CapOrder preset)
    (early : f < .izar) (v : Validator) :
    maxEffectiveBalanceAtFork preset f v ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  have cap := UInt64.le_iff_toNat_le.mp (maxEffectiveBalanceAtFork_le_capMaxAt caps early v)
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  have top : (capMaxAt preset f).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
    have before : ¬ Fork.izar ≤ f := Nat.not_le_of_lt early
    simp only [capMaxAt, before, ↓reduceIte]
    split <;> omega
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans cap top)

/-- A bound does not fall at a later fork, across the Izar upgrade too, while credentials stay.

Before Izar the bound is the cap, which is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

From Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`, so the crossing needs the two in order. -/
private theorem capBoundAt_fork_mono {f h : Fork} {v w : Validator} (caps : CapOrder preset)
    (order : f < .izar → .izar ≤ h →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (forks : f ≤ h) (same : w.withdrawalCredentials = v.withdrawalCredentials) :
    capBoundAt preset f v ≤ capBoundAt preset h w := by
  by_cases late : Fork.izar ≤ h
  · rw [capBoundAt_of_izar late]
    by_cases izar : Fork.izar ≤ f
    · rw [capBoundAt_of_izar izar]
      exact UInt64.le_refl _
    · have early := Nat.lt_of_not_le izar
      rw [capBoundAt_of_lt_izar early]
      exact UInt64.le_trans (maxEffectiveBalanceAtFork_le_electra caps early v)
        (order early late)
  · have early := Nat.lt_of_not_le late
    rw [capBoundAt_of_lt_izar early, capBoundAt_of_lt_izar (Nat.lt_of_le_of_lt forks early)]
    exact maxEffectiveBalanceAtFork_mono caps early forks (by
      unfold hasCompoundingWithdrawalCredential
      rw [same]
      exact id)

/-- Before Izar the bound is the cap, so capped balances are within their caps. -/
private theorem capped_of_lt_izar {f : Fork} {s : BeaconState preset f} (early : f < .izar)
    (capped : EffectiveBalancesCapped s) :
    ∀ v ∈ s.validators.data, v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v :=
  fun v member => capBoundAt_of_lt_izar early v ▸ capped v member

/-- Balances within their caps are within their bounds, with every stored cap bounded from Izar. -/
private theorem capped_lift {f : Fork} {s : BeaconState preset f}
    (stored : .izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v) :
    EffectiveBalancesCapped s :=
  fun v member => UInt64.le_trans (capped v member)
    (maxEffectiveBalanceAtFork_le_capBoundAt fun izar => stored izar v member)

/-- Before Izar no stored cap is read. -/
private theorem stored_of_lt_izar {f : Fork} {s : BeaconState preset f} (early : f < .izar) :
    .izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  fun izar => absurd izar (Nat.not_le_of_lt early)

private theorem capped_setValidatorAt
    -- Two states, a position `i` and a validator `v`.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator}
    -- The effective balance of each validator of `s` is at most its bound.
    (capped : ∀ w ∈ s.validators.data,
      w.effectiveBalance ≤ capBoundAt preset f w)
    -- The effective balance of `v` is at most its bound.
    (bound : v.effectiveBalance ≤ capBoundAt preset f v)
    -- Writing `v` at the position `i` takes `s` to `t`.
    (ok : s.setValidatorAt i v = .ok t) :
    -- The effective balance of each validator of `t` is at most its bound.
    ∀ w ∈ t.validators.data,
      w.effectiveBalance ≤ capBoundAt preset f w := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
  intro w member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact capped w old
  · exact bound

/-- Each end of a queued consolidation has assigned activation at its stable index. -/
def AssignedTargets {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    ∀ index ∈ [entry.sourceIndex, entry.targetIndex],
      ∃ v, s.validators.data[index.toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- The ends of the queued consolidations are assigned, and reached when `reached` holds. -/
private def TargetsAt {f : Fork} (reached : Prop) (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    ∀ index ∈ [entry.sourceIndex, entry.targetIndex],
      ∃ v, s.validators.data[index.toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          (reached → v.activationEpoch ≤ getCurrentEpoch s)

private theorem TargetsAt.old {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : TargetsAt reached s) : AssignedTargets s := by
  intro electra entry member index named
  obtain ⟨v, found, assigned, _⟩ := held electra entry member index named
  exact ⟨v, found, assigned⟩

private theorem AssignedTargets.at {f : Fork} {s : BeaconState preset f}
    (held : AssignedTargets s) : TargetsAt False s := by
  intro electra entry member index named
  obtain ⟨v, found, assigned⟩ := held electra entry member index named
  exact ⟨v, found, assigned, fun impossible => impossible.elim⟩

private theorem TargetsAt.transfer {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    (held : TargetsAt reached s) (life : RegistryLifecycle s t)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (subset : ∀ electra : .pectra ≤ f,
      ∀ entry ∈ (t.pendingConsolidations electra).data.toList,
        entry ∈ (s.pendingConsolidations electra).data.toList) : TargetsAt reached t := by
  intro electra entry member index named
  obtain ⟨v, found, assigned, active⟩ := held electra entry (subset electra entry member) index
    named
  obtain ⟨w, read, kept⟩ := life.validators index.toNat v found
  refine ⟨w, read, (kept.activationEpoch assigned) ▸ assigned, fun reach => ?_⟩
  have reached := active reach
  rw [← kept.activationEpoch assigned] at reached
  exact UInt64.le_trans reached forward

private theorem UnassignedEligibleBalance.consolidations {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} (early : f < .pq)
    (held : UnassignedEligibleBalance s) (sources : AssignedTargets s)
    (ok : processPendingConsolidations s electra = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.transfer (congrArg (·.data) ((processPendingConsolidations_kept ok).1.1 early))
  intro i v b found pending read low
  have excluded (entry : PendingConsolidation)
      (member : entry ∈ (s.pendingConsolidations electra).data) :
      entry.sourceIndex.toNat ≠ i := by
    intro same
    obtain ⟨w, located, assigned⟩ := sources electra entry (by simpa using member)
      entry.sourceIndex (by simp)
    rw [same, found, Option.some.injEq] at located
    subst w
    exact assigned pending
  obtain ⟨now, located, rose⟩ := processPendingConsolidations_balanceNotLowered ok excluded b read
  exact ⟨now, located, UInt64.le_trans low rose⟩

private theorem ScheduledFree.consolidations {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} (early : f < .pq)
    (held : ScheduledFree s) (sources : TargetsAt True s)
    (ok : processPendingConsolidations s electra = .ok t) :
    ScheduledFree t := by
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, (frame_processPendingConsolidations ok).slot, UInt64.le_refl])
    (congrArg (·.data) ((processPendingConsolidations_kept ok).1.1 early))
  intro i v b found distant _ read low
  have excluded (entry : PendingConsolidation)
      (member : entry ∈ (s.pendingConsolidations electra).data) :
      entry.sourceIndex.toNat ≠ i := by
    intro same
    obtain ⟨w, located, _, active⟩ := sources electra entry (by simpa using member)
      entry.sourceIndex (by simp)
    rw [same, found, Option.some.injEq] at located
    subst w
    exact UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr (by omega)) (active trivial)
  obtain ⟨now, located, rose⟩ := processPendingConsolidations_balanceNotLowered ok excluded b read
  exact ⟨now, located, UInt64.le_trans low rose⟩

private theorem property_of_key_provenance
    -- A state, a property of validators and a list of keys.
    {f : Fork} {s : BeaconState preset f}
    (P : Validator → Prop)
    -- No two validators of `s` share a key.
    {keys : List Cryptography.Bls.BLSPubkey} (unique : PubkeysDistinct s)
    -- Each key of the list is the key of some validator of `s` with the property.
    (assigned : ∀ key ∈ keys,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        P v) :
    -- Each validator of `s` whose key is in the list has the property.
    ∀ key ∈ keys, ∀ (i : Nat) (v : Validator),
      s.validators.data[i]? = some v → v.pubkey = key →
      P v := by
  intro key member i v found equal
  obtain ⟨j, w, read, keyed, active⟩ := assigned key member
  obtain rfl := unique.index_eq found read (equal.trans keyed.symm)
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact active

private theorem UnassignedEligibleBalance.sync_of_provenance
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .izar}
    {aggregate : SyncAggregate preset}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- No two validators of `s` share a key.
    (unique : PubkeysDistinct s)
    -- Each key of the current sync committee is the key of a validator with an activation epoch.
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.sync (ok := ok)
  intro i v found pending key member equal
  exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    unique assigned key member i v found equal.symm pending

private theorem ScheduledFree.sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .izar}
    {aggregate : SyncAggregate preset}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- No two validators of `s` share a key.
    (unique : PubkeysDistinct s)
    -- Each key of the current sync committee is the key of a validator with an activation epoch.
    (bounded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- That activation epoch is at most the next epoch.
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  have slot : t.slot = s.slot := by rw [shape]
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, slot, UInt64.le_refl]) (by rw [shape])
  intro i v b found distant _ read low
  have excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey := by
    intro key member equal
    have bound := property_of_key_provenance
      (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
      unique bounded key member i v found equal.symm
    omega
  obtain ⟨c, located, raised⟩ := sync_excluded_balance_not_lowered ok found excluded read
  exact ⟨c, located, UInt64.le_trans low raised⟩

def AssignedPartials {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- The queued partial withdrawals are assigned, and reached when `reached` holds. -/
private def PartialsAt {f : Fork} (reached : Prop) (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ getCurrentEpoch s)

private theorem PartialsAt.old {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) : AssignedPartials s := by
  intro electra entry member
  obtain ⟨v, found, assigned, _⟩ := held electra entry member
  exact ⟨v, found, assigned⟩

private theorem AssignedPartials.at {f : Fork} {s : BeaconState preset f}
    (held : AssignedPartials s) : PartialsAt False s := by
  intro electra entry member
  obtain ⟨v, found, assigned⟩ := held electra entry member
  exact ⟨v, found, assigned, fun impossible => impossible.elim⟩

private theorem PartialsAt.transfer {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) (life : RegistryLifecycle s t)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (subset : ∀ electra : .pectra ≤ f,
      ∀ entry ∈ (t.pendingPartialWithdrawals electra).data.toList,
        entry ∈ (s.pendingPartialWithdrawals electra).data.toList) : PartialsAt reached t := by
  intro electra entry member
  obtain ⟨v, found, assigned, active⟩ := held electra entry (subset electra entry member)
  obtain ⟨w, read, kept⟩ := life.validators entry.validatorIndex.toNat v found
  refine ⟨w, read, (kept.activationEpoch assigned) ▸ assigned, fun reach => ?_⟩
  have reached := active reach
  rw [← kept.activationEpoch assigned] at reached
  exact UInt64.le_trans reached forward

private theorem PartialsAt.drop {f : Fork} {s : BeaconState preset f} {reached : Prop}
    (held : PartialsAt reached s) (electra : .pectra ≤ f) (count : UInt64) :
    PartialsAt reached (updatePendingPartialWithdrawals s electra count) := by
  intro witness entry member
  apply held witness entry
  simp only [updatePendingPartialWithdrawals, Array.toList_extract,
    List.extract_eq_take_drop] at member
  exact List.mem_of_mem_drop (List.mem_of_mem_take member)

private theorem PartialsAt.increase {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    {index amount : UInt64} (held : PartialsAt reached s)
    (ok : increaseBalance s index amount = .ok t) : PartialsAt reached t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact held

private theorem PartialsAt.decrease {f : Fork} {s t : BeaconState preset f} {reached : Prop}
    {index amount : UInt64} (held : PartialsAt reached s)
    (ok : decreaseBalance s index amount = .ok t) : PartialsAt reached t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact held

private theorem PartialsAt.attestation {f : Fork} {reached : Prop}
    {s t : BeaconState preset f} {parentSlot : Slot} {attestation : Attestation preset f}
    (held : PartialsAt reached s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    PartialsAt reached t := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have flags (participation : EpochParticipation preset f) :
        PartialsAt reached (setEpochParticipation s
          (attestation.data.target.epoch == getCurrentEpoch s) participation) := by
      rw [setEpochParticipation_eq]
      exact held
    have paid := (flags _).increase run.raisedOk
    rw [run.result_writes]
    exact paid
  · intro electra
    exact (altair (Nat.le_trans (by decide : Fork.altair ≤ .pectra) electra)).elim

private theorem AssignedPartials.excludes {f : Fork} {s : BeaconState preset f}
    (held : AssignedPartials s) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) (electra : .pectra ≤ f)
    (entry : PendingPartialWithdrawal)
    (member : entry ∈ (s.pendingPartialWithdrawals electra).data) :
    entry.validatorIndex.toNat ≠ i := by
  intro same
  obtain ⟨w, read, assigned⟩ := held electra entry
    (List.mem_toArray.mp (by simpa using member))
  rw [same, found, Option.some.injEq] at read
  subst w
  exact assigned pending

private theorem PartialsAt.excludes_scheduled {f : Fork} {s : BeaconState preset f}
    (held : PartialsAt True s) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (future : getCurrentEpoch s < v.activationEpoch) (electra : .pectra ≤ f)
    (entry : PendingPartialWithdrawal)
    (member : entry ∈ (s.pendingPartialWithdrawals electra).data) :
    entry.validatorIndex.toNat ≠ i := by
  intro same
  obtain ⟨w, read, _, active⟩ := held electra entry
    (List.mem_toArray.mp (by simpa using member))
  rw [same, found, Option.some.injEq] at read
  subst w
  exact UInt64.not_le.mpr future (active trivial)

private theorem PartialsAt.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {reached : Prop} {i : Nat} {v w : Validator} (held : PartialsAt reached s)
    (found : getValidatorAt s i = .ok v) (set : s.setValidatorAt i w = .ok t)
    (kept : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) :
    PartialsAt reached t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro electra entry member
  obtain ⟨old, read, assigned, active⟩ := held electra entry member
  by_cases equal : entry.validatorIndex.toNat = i
  · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans (equal ▸ read))
    subst old
    refine ⟨w, by simp [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, equal], ?_, ?_⟩
    · rw [kept assigned]; exact assigned
    · intro reach; rw [kept assigned]; exact active reach
  · exact ⟨old, by simpa [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, Ne.symm equal] using read,
      assigned, active⟩

private theorem PartialsAt.setValidator {f : Fork} {s t : BeaconState preset f}
    {reached : Prop} {i : ValidatorIndex} {v w : Validator} (held : PartialsAt reached s)
    (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (kept : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) :
    PartialsAt reached t :=
  held.setValidatorAt (by simpa only [getValidator_eq_getValidatorAt] using found)
    (by simpa only [setValidator_eq_setValidatorAt] using set) kept

private theorem unassigned_withdrawable_far {f : Fork} {s : BeaconState preset f}
    (activation : ActivationExitOrder s) (exits : ExitsOrdered s)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  have member := Array.mem_of_getElem? found
  have low := UInt64.le_iff_toNat_le.mp
    (UInt64.le_trans (activation v member) (exits v member))
  rw [pending] at low
  apply UInt64.toNat_inj.mp
  have bound := v.withdrawableEpoch.toNat_lt
  change 18446744073709551615 ≤ v.withdrawableEpoch.toNat at low
  change v.withdrawableEpoch.toNat = 18446744073709551615
  omega

private theorem UnassignedEligibleBalance.withdrawals_of_provenance
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The unassigned validators of `s` keep their funding and eligibility threshold.
    (held : UnassignedEligibleBalance s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- From Electra, each pending partial withdrawal names a validator with an activation epoch.
    (partials : AssignedPartials s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (before : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The unassigned validators of `t` keep their funding and eligibility threshold.
    UnassignedEligibleBalance t := by
  apply held.withdrawals same capped
    (fun i v found pending => by
      rw [unassigned_withdrawable_far activation exits found pending]
      exact before)
    (fun _ _ found pending electra entry member =>
      partials.excludes found pending electra entry member) ok

private theorem ScheduledFree.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork}
    {s t : BeaconState preset f}
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- In `s`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- From Electra, each pending partial withdrawal names a validator activated by now.
    (partials : PartialsAt True s)
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The effective balance of each validator of `s` is at most its cap.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f v)
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- In `t`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree t := by
  apply held.transfer (t := t)
    (by simp only [getCurrentEpoch, (frame_processWithdrawals ok).slot, UInt64.le_refl])
    same
  intro i v b found distant _ read low
  have member := Array.mem_of_getElem? found
  have unwithdrawable : getCurrentEpoch s < v.withdrawableEpoch := by
    exact UInt64.lt_of_lt_of_le
      (show getCurrentEpoch s < v.activationEpoch from UInt64.lt_iff_toNat_lt.mpr (by omega))
      (UInt64.le_trans (activation v member) (exits v member))
  obtain ⟨later, located, retained⟩ := processWithdrawals_capped ok found unwithdrawable
    (fun electra entry member => partials.excludes_scheduled found
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) electra entry member) (UInt64.le_refl _) b read
  refine ⟨later, located, ?_⟩
  exact UInt64.le_trans (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.le_min.mpr ⟨UInt64.le_iff_toNat_le.mp low,
        UInt64.le_iff_toNat_le.mp
          (capped v member)⟩)
    (UInt64.le_trans retained (by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_min]
      exact Nat.min_le_left _ _))

private theorem assigned_and_reached_of_active {v : Validator} {epoch : Epoch} {reached : Prop}
    (active : isActiveValidator v epoch = true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ epoch) :=
  ⟨assigned_of_active active, fun _ => activationLe_of_active active⟩

/-- A validator that may make a request has an activation epoch, and it is reached. -/
private theorem assigned_and_reached_of_canRequest {f : Fork} {s : BeaconState preset f}
    {v : Validator} {reached : Prop} (allowed : canRequestWithdrawal config s v = .ok true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ getCurrentEpoch s) := by
  unfold canRequestWithdrawal at allowed
  simp only [bind, Except.bind, pure, Except.pure] at allowed
  split at allowed
  · cases allowed
  rename_i open'
  have active : isActiveValidator v (getCurrentEpoch s) = true := by
    cases h : isActiveValidatorAtFork f v (getCurrentEpoch s) <;> simp_all [isActiveValidatorAtFork]
  exact assigned_and_reached_of_active active

private theorem assigned_and_le_of_active {v : Validator} {epoch : Epoch}
    (active : isActiveValidator v epoch = true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ epoch :=
  ⟨assigned_of_active active, activationLe_of_active active⟩

structure CapStep (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  -- From Izar an effective balance update reads the stored cap, so the bound needs it bounded.
  capped : (.izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
    (∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset f v) →
    ∀ v ∈ t.validators.data, v.effectiveBalance ≤ capBoundAt preset h v
  -- From Izar every stored cap stays at most `MAX_EFFECTIVE_BALANCE_IZAR`.
  stored : (f < .izar → ∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset f v) →
    (.izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
    .izar ≤ h → ∀ v ∈ t.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  monotone : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ capBoundAt preset f v ≤ capBoundAt preset h w
  forward : getCurrentEpoch s ≤ getCurrentEpoch t
  forks : f ≤ h
  proposers : h < .izar → AssignedProposers s → AssignedProposers t
  targets : h < .izar → AssignedTargets s → AssignedTargets t
  -- The direct upgrade to Izar can delay a withdrawal that falls at the upgrade epoch.
  retired : (.izar ≤ h → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
      IzarUncrossed f h →
    ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s →
    v.slashed = false → v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch
  -- A slashed validator with an assigned exit keeps its withdrawable epoch, at every fork.
  withdrawal : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w →
    (v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch) ∧
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat))
  appended : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    ∀ j w, s.validators.data.size ≤ j → t.validators.data[j]? = some w →
      w.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH
  -- An assigned exit stays, unless the upgrade to Izar lowers it to the Izar fork epoch.
  frozen : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (w.exitEpoch = v.exitEpoch ∨ (.izar ≤ h ∧ w.exitEpoch = config.IZAR_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true)
  -- An assigned exit stays assigned.
  unqueued : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    w.exitEpoch ≠ FAR_FUTURE_EPOCH

theorem CapStep.refl {f : Fork} (s : BeaconState preset f) : CapStep config s s := by
  refine ⟨fun _ => id, fun _ stored => stored, fun _ v found => ⟨v, found, UInt64.le_refl _⟩,
    UInt64.le_refl _,
    Nat.le_refl _, fun _ => id, fun _ => id, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i v w before after _ flag _
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    have eq := Option.some.inj (before.symm.trans after)
    subst w
    exact ⟨fun slashed assigned => ⟨slashed, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  · intro _ j w outside found _
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before after _
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨.inl rfl, id⟩
  · intro i v w before after assigned
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact assigned

theorem CapStep.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapStep config s t) (two : CapStep config t u) : CapStep config s u where
  capped stored capped :=
    two.capped (one.stored (fun _ => capped) stored) (one.capped stored capped)
  stored capped stored := two.stored
    (fun early => one.capped stored (capped (Nat.lt_of_le_of_lt one.forks early)))
    (one.stored capped stored)
  monotone i v found := by
    obtain ⟨w, read, first⟩ := one.monotone i v found
    obtain ⟨z, read', second⟩ := two.monotone i w read
    exact ⟨z, read', UInt64.le_trans first second⟩
  forward := UInt64.le_trans one.forward two.forward
  forks := Nat.le_trans one.forks two.forks
  proposers early := two.proposers early ∘ one.proposers (Nat.lt_of_le_of_lt two.forks early)
  targets early := two.targets early ∘ one.targets (Nat.lt_of_le_of_lt two.forks early)
  retired delay i v z before after assigned flag withdrawn := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨flag', exit, withdrawal⟩ :=
      one.retired ⟨fun pq => delay.1 (Nat.le_trans pq two.forks), delay.2.prefix two.forks⟩
        i v w before middle assigned flag withdrawn
    obtain ⟨flag'', exit', withdrawal'⟩ :=
      two.retired ⟨delay.1, delay.2.suffix one.forks⟩ i w z middle after
      (exit ▸ UInt64.le_trans assigned one.forward) flag'
      (withdrawal ▸ UInt64.le_trans withdrawn one.forward)
    exact ⟨flag'', exit'.trans exit, withdrawal'.trans withdrawal⟩
  withdrawal i v z before after := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨kept, newly⟩ := one.withdrawal i v w before middle
    obtain ⟨kept', newly'⟩ := two.withdrawal i w z middle after
    constructor
    · intro slashed assigned
      obtain ⟨flag, assigned', bound⟩ := kept slashed assigned
      obtain ⟨flag', assigned'', bound'⟩ := kept' flag assigned'
      exact ⟨flag', assigned'', bound'.trans bound⟩
    · intro delay unslashed slashed
      cases flag : w.slashed with
      | false =>
        obtain ⟨assigned, bound⟩ := newly' delay flag slashed
        have forward := UInt64.le_iff_toNat_le.mp one.forward
        exact ⟨assigned, by omega⟩
      | true =>
        obtain ⟨assigned, bound⟩ := newly delay unslashed flag
        obtain ⟨_, assigned', bound'⟩ := kept' flag assigned
        exact ⟨assigned', by rw [bound']; exact bound⟩
  appended delay j z outside after slashed := by
    by_cases inside : j < t.validators.data.size
    · have middle : t.validators.data[j]? = some t.validators.data[j] :=
        Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      generalize t.validators.data[j] = w at middle
      cases flag : w.slashed with
      | false => exact ((two.withdrawal j w z middle after).2 delay flag slashed).1
      | true =>
        exact ((two.withdrawal j w z middle after).1 flag
          (one.appended delay j w outside middle flag)).2.1
    · exact two.appended delay j z (by omega) after slashed
  frozen i v z before after assigned := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    obtain ⟨exit, credentials⟩ := one.frozen i v w before middle assigned
    have assigned' := one.unqueued i v w before middle assigned
    obtain ⟨exit', credentials'⟩ := two.frozen i w z middle after assigned'
    refine ⟨?_, credentials ∘ credentials'⟩
    rcases exit with same | ⟨pq, escaped⟩
    · rcases exit' with same' | escaped'
      · exact .inl (same'.trans same)
      · exact .inr escaped'
    · -- An exit that the upgrade lowered stays at the PQ fork epoch.
      rcases exit' with same' | ⟨_, escaped'⟩
      · exact .inr ⟨Nat.le_trans pq two.forks, same'.trans escaped⟩
      · exact .inr ⟨Nat.le_trans pq two.forks, escaped'⟩
  unqueued i v z before after assigned := by
    obtain ⟨w, middle, _⟩ := one.monotone i v before
    exact two.unqueued i w z middle after (one.unqueued i v w before middle assigned)

/-- The part of a `CapStep` that reads no cap.

The registry only grows, the epoch only rises, and the slashing and exit dates follow.

The crossing into Izar needs the order of the Electra and Izar caps only for the cap fields.

So this part holds across the crossing without that order. -/
structure DateStep (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  persists : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w
  forward : getCurrentEpoch s ≤ getCurrentEpoch t
  forks : f ≤ h
  retired : (.izar ≤ h → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
      IzarUncrossed f h →
    ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s →
    v.slashed = false → v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch
  withdrawal : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w →
    (v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch) ∧
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat))
  appended : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    ∀ j w, s.validators.data.size ≤ j → t.validators.data[j]? = some w →
      w.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH
  frozen : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (w.exitEpoch = v.exitEpoch ∨ (.izar ≤ h ∧ w.exitEpoch = config.IZAR_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true)
  unqueued : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- A cap step is a date step. -/
theorem CapStep.toDate {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    (step : CapStep config s t) : DateStep config s t where
  persists i v found := by
    obtain ⟨w, read, -⟩ := step.monotone i v found
    exact ⟨w, read⟩
  forward := step.forward
  forks := step.forks
  retired := step.retired
  withdrawal := step.withdrawal
  appended := step.appended
  frozen := step.frozen
  unqueued := step.unqueued

theorem DateStep.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : DateStep config s t) (two : DateStep config t u) : DateStep config s u where
  persists i v found := by
    obtain ⟨w, read⟩ := one.persists i v found
    exact two.persists i w read
  forward := UInt64.le_trans one.forward two.forward
  forks := Nat.le_trans one.forks two.forks
  retired delay i v z before after assigned flag withdrawn := by
    obtain ⟨w, middle⟩ := one.persists i v before
    obtain ⟨flag', exit, withdrawal⟩ :=
      one.retired ⟨fun pq => delay.1 (Nat.le_trans pq two.forks), delay.2.prefix two.forks⟩
        i v w before middle assigned flag withdrawn
    obtain ⟨flag'', exit', withdrawal'⟩ :=
      two.retired ⟨delay.1, delay.2.suffix one.forks⟩ i w z middle after
      (exit ▸ UInt64.le_trans assigned one.forward) flag'
      (withdrawal ▸ UInt64.le_trans withdrawn one.forward)
    exact ⟨flag'', exit'.trans exit, withdrawal'.trans withdrawal⟩
  withdrawal i v z before after := by
    obtain ⟨w, middle⟩ := one.persists i v before
    obtain ⟨kept, newly⟩ := one.withdrawal i v w before middle
    obtain ⟨kept', newly'⟩ := two.withdrawal i w z middle after
    constructor
    · intro slashed assigned
      obtain ⟨flag, assigned', bound⟩ := kept slashed assigned
      obtain ⟨flag', assigned'', bound'⟩ := kept' flag assigned'
      exact ⟨flag', assigned'', bound'.trans bound⟩
    · intro delay unslashed slashed
      cases flag : w.slashed with
      | false =>
        obtain ⟨assigned, bound⟩ := newly' delay flag slashed
        have forward := UInt64.le_iff_toNat_le.mp one.forward
        exact ⟨assigned, by omega⟩
      | true =>
        obtain ⟨assigned, bound⟩ := newly delay unslashed flag
        obtain ⟨_, assigned', bound'⟩ := kept' flag assigned
        exact ⟨assigned', by rw [bound']; exact bound⟩
  appended delay j z outside after slashed := by
    by_cases inside : j < t.validators.data.size
    · have middle : t.validators.data[j]? = some t.validators.data[j] :=
        Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      generalize t.validators.data[j] = w at middle
      cases flag : w.slashed with
      | false => exact ((two.withdrawal j w z middle after).2 delay flag slashed).1
      | true =>
        exact ((two.withdrawal j w z middle after).1 flag
          (one.appended delay j w outside middle flag)).2.1
    · exact two.appended delay j z (by omega) after slashed
  frozen i v z before after assigned := by
    obtain ⟨w, middle⟩ := one.persists i v before
    obtain ⟨exit, credentials⟩ := one.frozen i v w before middle assigned
    have assigned' := one.unqueued i v w before middle assigned
    obtain ⟨exit', credentials'⟩ := two.frozen i w z middle after assigned'
    refine ⟨?_, credentials ∘ credentials'⟩
    rcases exit with same | ⟨pq, escaped⟩
    · rcases exit' with same' | escaped'
      · exact .inl (same'.trans same)
      · exact .inr escaped'
    · rcases exit' with same' | ⟨_, escaped'⟩
      · exact .inr ⟨Nat.le_trans pq two.forks, same'.trans escaped⟩
      · exact .inr ⟨Nat.le_trans pq two.forks, escaped'⟩
  unqueued i v z before after assigned := by
    obtain ⟨w, middle⟩ := one.persists i v before
    exact two.unqueued i w z middle after (one.unqueued i v w before middle assigned)

theorem CapStep.data
    -- Two states of one fork.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry stays, by default by definition.
    (same : t.validators.data = s.validators.data := by rfl)
    -- The slot stays.
    (slot : t.slot = s.slot := by rfl)
    -- The proposer lookahead stays.
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    -- The queued consolidations keep ends with an assigned activation epoch.
    (targets : AssignedTargets s → AssignedTargets t := by
      intro held electra entry member index named
      exact ⟨_, (held electra entry member index named).choose_spec.1,
        (held electra entry member index named).choose_spec.2⟩) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t := by
  constructor
  · intro _
    simpa only [same] using (id : (∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ capBoundAt preset f v) → _)
  · intro _ stored
    simpa only [same] using stored
  · intro i v found
    exact ⟨v, same ▸ found, UInt64.le_refl _⟩
  · rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · exact fun _ held => held.transfer (.of_data same) fun late => ⟨late, congrFun cache late⟩
  · exact fun _ => targets
  · intro _ i v w before after _ flag _
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨fun slashed assigned => ⟨slashed, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  · intro _ j w outside found _
    rw [same] at found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before after _
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨.inl rfl, id⟩
  · intro i v w before after assigned
    rw [same, before, Option.some.injEq] at after
    subst w
    exact assigned

private structure CapStepR (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop extends CapStep config s t where
  targetsAt : h < .izar → ∀ c, TargetsAt c s → TargetsAt c t
  targets := fun early held => (targetsAt early False held.at).old
  -- Without an upgrade, before Izar, no validator's own cap falls.
  capRises : h ≤ f → h < .izar → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset h w

/-- A step that keeps every validator record keeps every cap. -/
private theorem capRises_of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data) :
    f ≤ f → f < .izar → ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧
        maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  fun _ _ _ v found => ⟨v, same ▸ found, UInt64.le_refl _⟩

private theorem CapStepR.refl {f : Fork} (s : BeaconState preset f) : CapStepR config s s :=
  { CapStep.refl s with targetsAt := fun _ _ => id, capRises := capRises_of_data rfl }

private theorem CapStepR.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapStepR config s t) (two : CapStepR config t u) : CapStepR config s u :=
  { one.toCapStep.trans two.toCapStep with
    targetsAt := fun early c =>
      two.targetsAt early c ∘ one.targetsAt (Nat.lt_of_le_of_lt two.forks early) c
    capRises := fun back early i v found => by
      have first : h ≤ f := Nat.le_trans two.forks back
      have second : k ≤ h := Nat.le_trans back one.forks
      have middle : h < .izar := Nat.lt_of_le_of_lt two.forks early
      obtain ⟨w, atW, le⟩ := one.capRises first middle i v found
      obtain ⟨x, atX, le'⟩ := two.capRises second early i w atW
      exact ⟨x, atX, UInt64.le_trans le le'⟩ }

private theorem CapStepR.data
    -- Two states of one fork.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry stays, by default by definition.
    (same : t.validators.data = s.validators.data := by rfl)
    -- The slot stays.
    (slot : t.slot = s.slot := by rfl)
    -- The proposer lookahead stays.
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    -- If the epoch does not go back, the queued consolidations keep assigned and reached ends.
    (targets : getCurrentEpoch s ≤ getCurrentEpoch t →
      ∀ c, TargetsAt c s → TargetsAt c t := by
      intro forward c held electra entry member index named
      obtain ⟨v, found, assigned, active⟩ := held electra entry member index named
      exact ⟨v, found, assigned, fun reach => UInt64.le_trans (active reach) forward⟩) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t :=
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  { CapStep.data same slot cache (fun held => (targets forward False held.at).old) with
    targetsAt := fun _ => targets forward
    capRises := capRises_of_data same }

private theorem CapStep.setValidatorAt
    -- A state `s`, the state `t` after one write, and the validators `v` before and `w` after it.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Before Izar, the cap of `w` is at least the cap of `v`.
    --
    -- From Izar a stored cap can fall; the bound is the constant Izar cap.
    (monotone : f < .izar → maxEffectiveBalanceAtFork preset f v ≤
      maxEffectiveBalanceAtFork preset f w)
    -- If the effective balance of `v` is at most its bound, so is that of `w`.
    --
    -- From Izar this may use that the stored cap of `v` is within Izar's.
    (bound : (.izar ≤ f → v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
      v.effectiveBalance ≤ capBoundAt preset f v → w.effectiveBalance ≤ capBoundAt preset f w)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (ok : s.setValidatorAt i w = .ok t)
    -- If `v` is slashed with an assigned exit epoch, so is `w`, with the same withdrawable epoch.
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    -- With a positive withdrawal delay, a newly slashed `w` has an assigned exit epoch.
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- Its withdrawable epoch is at least `EPOCHS_PER_SLASHINGS_VECTOR` after the current one.
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat) := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    -- Before Izar, an assigned activation epoch of `v` stays.
    (assigned : f < .izar → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _ _; rfl)
    -- An unslashed `v` that has exited and is withdrawable keeps its flag and both epochs.
    (retired : (.izar ≤ f → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    -- An assigned exit stays, and `w` has compounding credentials only if `v` had them.
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (w.exitEpoch = v.exitEpoch ∨ (.izar ≤ f ∧ w.exitEpoch = config.IZAR_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨.inl rfl, id⟩)
    (unqueued : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro assigned; simpa using assigned)
    -- Compounding credentials stay compounding, so the bound keeps its `max` from PQ.
    (keeps : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true := by
      intro compounding; first | exact compounding | simpa using compounding)
    -- The write keeps the stored cap within `MAX_EFFECTIVE_BALANCE_IZAR`.
    (storedKept : v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
      w.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
      intro held; first | exact held | simpa using held) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t := by
  refine {
    capped := ?_
    stored := ?_
    monotone := ?_
    forward := ?_
    forks := ?_
    proposers := ?_
    targetsAt := ?targetsAt
    capRises := ?capRises
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_
    unqueued := ?_ }
  · intro stored capped
    have member := mem_of_getValidatorAt found
    exact capped_setValidatorAt capped
      (bound (fun izar => stored izar v member) (capped v member)) ok
  · intro _ stored izar
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro u member
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
    · exact stored izar u old
    · exact storedKept (stored izar v (mem_of_getValidatorAt found))
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    have read := getValidatorAt_eq_ok_iff.mp found
    intro j old located
    by_cases eq : j = i
    · subst j
      rw [read, Option.some.injEq] at located
      subst old
      refine ⟨w, by simp [BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set], ?_⟩
      by_cases izar : Fork.izar ≤ f
      · rw [capBoundAt_of_izar izar, capBoundAt_of_izar izar]
        exact UInt64.le_refl _
      · exact capBoundAt_mono (monotone (Nat.lt_of_not_le izar)) keeps
    · refine ⟨old, ?_, UInt64.le_refl _⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using located
  · obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · intro early held fulu j member
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    obtain ⟨old, read, active⟩ := held fulu j member
    by_cases eq : j.toNat = i
    · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans
        (eq ▸ read))
      subst old
      refine ⟨w, ?_, (assigned early active) ▸ active⟩
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
    · refine ⟨old, ?_, active⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm eq] using read
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro delay j old final before after assigned flag withdrawn
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      cases after
      exact retired delay.1 assigned flag withdrawn
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact ⟨flag, rfl, rfl⟩
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      have eq := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      subst old
      cases after
      exact ⟨kept, newly⟩
    · have eq := Option.some.inj (before.symm.trans after)
      subst final
      exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
        fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  · intro _ j final outside after _
    obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
    have inside := (Array.getElem?_eq_some_iff.mp after).1
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.size_set] at inside
    omega
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after assigned
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      cases after
      exact frozen assigned
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact ⟨.inl rfl, id⟩
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    intro j old final before after assigned
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i eq
      subst j
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans before)
      cases after
      exact unqueued assigned
    · obtain rfl := Option.some.inj (before.symm.trans after)
      exact assigned
  case targetsAt =>
    intro early c held electra entry member index named
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    obtain ⟨old, read, active, reached⟩ := held electra entry member index named
    by_cases eq : index.toNat = i
    · have same := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans
        (eq ▸ read))
      subst old
      refine ⟨w, ?_, (assigned early active) ▸ active,
        fun reach => (assigned early active) ▸ reached reach⟩
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
    · refine ⟨old, ?_, active, reached⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm eq] using read
  case capRises =>
    intro _ early j old located
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    have read := getValidatorAt_eq_ok_iff.mp found
    by_cases eq : j = i
    · subst j
      rw [read, Option.some.injEq] at located
      subst old
      exact ⟨w, by simp [BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set], monotone early⟩
    · refine ⟨old, ?_, UInt64.le_refl _⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using located

private theorem CapStep.setValidator
    -- A state `s`, the state `t` after one write, and the validators `v` before and `w` after it.
    {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator}
    -- The index `i` of `s` holds `v`.
    (found : getValidator s i = .ok v)
    -- Before Izar, the cap of `w` is at least the cap of `v`.
    --
    -- From Izar a stored cap can fall; the bound is the constant Izar cap.
    (monotone : f < .izar → maxEffectiveBalanceAtFork preset f v ≤
      maxEffectiveBalanceAtFork preset f w)
    -- If the effective balance of `v` is at most its bound, so is that of `w`.
    --
    -- From Izar this may use that the stored cap of `v` is within Izar's.
    (bound : (.izar ≤ f → v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
      v.effectiveBalance ≤ capBoundAt preset f v → w.effectiveBalance ≤ capBoundAt preset f w)
    -- Writing `w` at the index `i` takes `s` to `t`.
    (ok : s.setValidator i w = .ok t)
    -- If `v` is slashed with an assigned exit epoch, so is `w`, with the same withdrawable epoch.
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    -- With a positive withdrawal delay, a newly slashed `w` has an assigned exit epoch.
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- Its withdrawable epoch is at least `EPOCHS_PER_SLASHINGS_VECTOR` after the current one.
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat) := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    -- Before Izar, an assigned activation epoch of `v` stays.
    (assigned : f < .izar → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _ _; rfl)
    -- An unslashed `v` that has exited and is withdrawable keeps its flag and both epochs.
    (retired : (.izar ≤ f → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    -- An assigned exit stays, and `w` has compounding credentials only if `v` had them.
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (w.exitEpoch = v.exitEpoch ∨ (.izar ≤ f ∧ w.exitEpoch = config.IZAR_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨.inl rfl, id⟩)
    (unqueued : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro assigned; simpa using assigned)
    -- Compounding credentials stay compounding, so the bound keeps its `max` from PQ.
    (keeps : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true := by
      intro compounding; first | exact compounding | simpa using compounding)
    -- The write keeps the stored cap within `MAX_EFFECTIVE_BALANCE_IZAR`.
    (storedKept : v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
      w.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
      intro held; first | exact held | simpa using held) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t :=
  CapStep.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) monotone bound
    (by rwa [← setValidator_eq_setValidatorAt]) kept newly assigned retired frozen unqueued keeps
    storedKept

private theorem CapStep.increase {f : Fork} {s t : BeaconState preset f}
    {i amount : UInt64} (ok : increaseBalance s i amount = .ok t) : CapStepR config s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact CapStepR.data rfl

private theorem CapStep.decrease {f : Fork} {s t : BeaconState preset f}
    {i amount : UInt64} (ok : decreaseBalance s i amount = .ok t) : CapStepR config s t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact CapStepR.data rfl

private theorem preKeyCharge_decrease {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (ok : decreaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have growth := preKeyCharge_balance candidate (s := s)
    (t := s.putBalance index.toNat inside
      (Uint64.saturatingSub s.balances.data[index.toNat] amount)) rfl (fun _ => 0) ?_
  · simpa only [Nat.add_zero] using growth
  · intro j
    by_cases equal : index.toNat = j
    · subst j
      simp only [BeaconState.putBalance,
        Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some,
        Array.getElem?_eq_getElem inside, Uint64.toNat_saturatingSub, Nat.add_zero]
      omega
    · simp only [BeaconState.putBalance,
        Array.getElem?_set, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem preKeyCharge_increase {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
      if j = index.toNat then amount.toNat else 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  apply preKeyCharge_balance candidate (s := s)
    (t := s.putBalance index.toNat inside (s.balances.data[index.toNat] + amount)) rfl
    (fun j => if j = index.toNat then amount.toNat else 0)
  intro j
  by_cases equal : j = index.toNat
  · subst j
    simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
      Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
      UInt64.toNat_add, Nat.mod_eq_of_lt fits, Nat.le_refl]
  · simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm equal, equal,
      ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem preKeyCharge_increase_assigned {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {index amount : UInt64}
    (assigned : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : increaseBalance s index amount = .ok t) :
    ∀ j, preKeyCharge candidate t j = preKeyCharge candidate s j := by
  obtain ⟨inside, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  intro j
  by_cases equal : index.toNat = j
  · subst j
    unfold preKeyCharge
    simp only [BeaconState.putBalance]
    split
    · cases found : s.validators.data[index.toNat]? with
      | none => rfl
      | some v => simp only [Option.map_some, assigned v found, ↓reduceIte, Option.getD_some]
    · rfl
  · simp only [preKeyCharge, BeaconState.putBalance, Array.getElem?_set, equal, ↓reduceIte]

private theorem preKeyCharge_consolidations {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (candidate : Nat → Bool)
    (sources : AssignedTargets s) (ok : processPendingConsolidations s electra = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq ok
  let R := fun (a b : BeaconState preset f) =>
    a.validators.data = s.validators.data →
      b.validators.data = s.validators.data ∧
        ∀ j, preKeyCharge candidate b j ≤ preKeyCharge candidate a j
  have composed := passPendingConsolidations_of R
    (fun _ same => ⟨same, fun _ => Nat.le_refl _⟩)
    (fun one two same => by
      obtain ⟨middle, first⟩ := one same
      obtain ⟨last, second⟩ := two middle
      exact ⟨last, fun j => (second j).trans (first j)⟩)
    (fun entry => entry ∈ (s.pendingConsolidations electra).data.toList)
    (fun {a lowered raised entry source balance} member _ _ debit credit same => by
      have downRegistry := decreaseBalance_validators debit
      have upRegistry := increaseBalance_validators credit
      refine ⟨(congrArg (·.data) (upRegistry.trans downRegistry)).trans same, ?_⟩
      have assigned : ∀ v, lowered.validators.data[entry.targetIndex.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        intro v read
        obtain ⟨w, located, active⟩ := sources electra entry member entry.targetIndex
          (by simp)
        rw [downRegistry, same, located, Option.some.injEq] at read
        subst v
        exact active
      intro j
      rw [preKeyCharge_increase_assigned candidate assigned credit j]
      exact preKeyCharge_decrease candidate debit j)
    (fun _ member => member) passed
  exact (composed.2 rfl).2

/-- Record writes compare only the live reserve or its permanent assignment charge. -/
private theorem preKeyCharge_setValidatorAt
    -- Two states, the candidates, and the validators `v` before and `w` after one write.
    {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : Nat} {v w : Validator}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `w` at the position `i` takes `s` to `t`.
    (set : s.setValidatorAt i w = .ok t)
    -- The effective balance of `w` is that of `v`.
    (effective : w.effectiveBalance = v.effectiveBalance)
    -- The cap of `w` is the cap of `v`.
    (cap : maxEffectiveBalanceAtFork preset f w = maxEffectiveBalanceAtFork preset f v)
    -- If `v` has an assigned activation epoch, so does `w`.
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- If only `w` is assigned, the effective balance of `v` is at least `MAX_EFFECTIVE_BALANCE`.
    (reserve : v.activationEpoch = FAR_FUTURE_EPOCH →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) :
    -- The charge of each position does not grow.
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  by_cases equal : j = i
  · subst j
    have read := getValidatorAt_eq_ok_iff.mp found
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, read]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      by_cases before : v.activationEpoch = FAR_FUTURE_EPOCH
      · by_cases after : w.activationEpoch = FAR_FUTURE_EPOCH
        · simp only [before, after, ↓reduceIte, effective, cap, Nat.le_refl]
        · simp only [before, after, ↓reduceIte]
          exact (UInt64.le_iff_toNat_le.mp (reserve before after)).trans (Nat.le_max_left _ _)
      · simp only [before, assigned before, ↓reduceIte, Nat.le_refl]
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem preKeyCharge_setAssigned {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : ValidatorIndex} {v w : Validator}
    (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (before : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (after : w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ j, preKeyCharge candidate t j = preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  intro j
  by_cases equal : i.toNat = j
  · subst j
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, read, Option.map_some, before, after, ↓reduceIte,
      Option.getD_some]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, equal, ↓reduceIte]

private theorem CapStepR.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨v, found, unchanged | ⟨unassigned, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact ⟨CapStepR.refl _, id, fun _ => id, (fun _ _ => Nat.le_refl _), id⟩
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    have cache : queued.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (CapStepR.data (congrArg (·.data) same)
        (frame_exitEpochAndUpdateChurnAtFork queue).slot cache
        (by
          obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
          exact fun _ _ => id)).trans
        (CapStep.setValidator (v := v)
          (by rw [getValidator_of_validators_eq same]; exact found)
          (by intro _; exact UInt64.le_refl _) (by intro _; exact id) set
          (fun _ assigned => False.elim (assigned unassigned))
          (retired := by
            intro _ assigned _ _
            have later := exitEpochAndUpdateChurnAtFork_lt queue
            have epochSame := (frame_exitEpochAndUpdateChurnAtFork queue).slot
            have bound := UInt64.le_iff_toNat_le.mp assigned
            rw [getCurrentEpoch, epochSame, ← getCurrentEpoch, unassigned] at bound
            have limit := epoch.toNat_lt
            change 18446744073709551615 ≤ _ at bound
            omega)
          (frozen := fun assigned => False.elim (assigned unassigned))
          (unqueued := fun assigned => False.elim (assigned unassigned)))
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have middle := held.transfer (congrArg (·.data) same)
        (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      have foundAt : getValidatorAt queued i.toNat = .ok v := by
        rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]
        exact found
      rw [setValidator_eq_setValidatorAt] at set
      apply middle.setValidatorAt foundAt set
      intro pending
      obtain ⟨_, eligible, unslashed⟩ := held i.toNat v (getValidator_eq_ok_iff.mp found) pending
      exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
    · intro c held witness entry member
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have queueSame : queued.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      obtain ⟨old, read, assigned, active⟩ := held witness entry
        (by simpa [BeaconState.putValidator, queueSame] using member)
      have epochSame := (frame_exitEpochAndUpdateChurnAtFork queue).epochs.1
      have later := fun reach => UInt64.le_trans (active reach) (UInt64.le_of_eq epochSame.symm)
      by_cases equal : entry.validatorIndex.toNat = i.toNat
      · have eq := Option.some.inj ((getValidator_eq_ok_iff.mp found).symm.trans (equal ▸ read))
        subst old
        exact ⟨{ v with exitEpoch := epoch, withdrawableEpoch := withdrawal },
          by simp [BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, equal], assigned, later⟩
      · exact ⟨old, by simpa [BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set,
          (Ne.symm equal), same] using read, assigned, later⟩
    · intro candidate j
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have step := preKeyCharge_setValidatorAt candidate
        (s := queued) (t := t) (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl id
        (fun pending assigned => (assigned pending).elim) j
      simpa only [preKeyCharge, same, balances] using step
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
        rfl
      have middle := held.transfer (t := queued)
        (by simp only
          [getCurrentEpoch, (frame_exitEpochAndUpdateChurnAtFork queue).slot, UInt64.le_refl])
        (congrArg (·.data) same)
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      exact middle.setValidatorAt_kept
        (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl rfl

private theorem CapStep.slash
    -- Two states, the index `i` of the slashed validator and an optional whistleblower.
    {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    -- The validator at `i` is slashable at the current epoch.
    (slashable : ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true)
    -- Slashing `i` takes `s` to `t`.
    (ok : slashValidator config s i whistleblower = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned validators.
      (UnassignedEligibleBalance s →
        -- This needs the validator at `i` to have an assigned activation epoch.
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  -- The writes after the whistleblower is paid keep every field that these facts read.
  rw [run.result_writes]
  obtain ⟨exitedState, v, withdrawal, marked, _, _, slashings, _, _, _, _, last,
    exited, found, summed, set,
    _, _, _, lowered, _, _, raised, paid⟩ := run
  have assigned (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
      v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨old, read, unchanged | ⟨_, queued, epoch, withdrawable, _, add, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2] at found
      have eq := Except.ok.inj (read.symm.trans found)
      exact eq ▸ unchanged.1
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      subst v
      intro far
      have sum := Base.Uint64.addChecked_ok_iff.mp add
      change epoch = FAR_FUTURE_EPOCH at far
      rw [far] at sum
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [farNat] at sum
      omega
  -- The slashed key is unslashed before the slashing, so only an unslashed key reaches the write.
  have unslashed : v.slashed = false := by
    obtain ⟨old, read, unchanged | ⟨_, queued, epoch, withdrawable, _, add, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2] at found
      obtain rfl := Except.ok.inj (read.symm.trans found)
      have live := slashable old read
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      simpa using live.1.1
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      subst v
      have live := slashable old read
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      simpa using live.1.1
  -- A slashable key is active, so it has an activation epoch.
  have activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨old, read, unchanged | ⟨_, queued, epoch, withdrawable, _, add, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2] at found
      obtain rfl := Except.ok.inj (read.symm.trans found)
      exact assigned_of_slashable (slashable old read)
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      simp only [getValidator, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
        Except.ok.injEq] at found
      subst v
      exact assigned_of_slashable (v := old) (slashable old read)
  have first := (CapStepR.exit exited).1.trans
    (CapStep.setValidator found (by intro _; exact UInt64.le_refl _) (by intro _; exact id) set
      (unqueued := fun assigned => assigned)
      (fun slashed _ => Bool.noConfusion (slashed.symm.trans unslashed))
      (fun delay _ _ => ⟨assigned delay, by
        have sum := Base.Uint64.addChecked_ok_iff.mp summed
        have epoch := (frame_initiateValidatorExit exited).epochs.1
        change (getCurrentEpoch exitedState).toNat + _ ≤
          (max v.withdrawableEpoch withdrawal).toNat
        rw [epoch, UInt64.toNat_max]
        omega⟩)
      (retired := by
        intro _ assigned flag withdrawn
        have epochSame := (frame_initiateValidatorExit exited).epochs.1
        rw [epochSame] at withdrawn
        obtain ⟨old, read, unchanged | ⟨far, queued, epoch, withdrawal', queue, add, written⟩⟩ :=
          initiateValidatorExit_ok exited
        · rw [unchanged.2] at found
          obtain rfl := Except.ok.inj (read.symm.trans found)
          have live := slashable old read
          simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
          exact (UInt64.not_le.mpr live.2 withdrawn).elim
        · obtain ⟨inside, rfl⟩ := setValidator_ok written
          simp only [getValidator, BeaconState.putValidator,
            Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set_self,
            Except.ok.injEq] at found
          subst v
          exact False.elim (by
            have later := exitEpochAndUpdateChurnAtFork_lt queue
            have sum := Base.Uint64.addChecked_ok_iff.mp add
            have withdrawn := UInt64.le_iff_toNat_le.mp withdrawn
            change withdrawal'.toNat ≤ _ at withdrawn
            omega)))
  have second := (CapStep.decrease (config := config) lowered).trans
    ((CapStep.increase raised).trans (CapStep.increase paid))
  have total := first.trans ((CapStepR.data (s := marked)
    (t := { marked with slashings })).trans second)
  have funding (held : UnassignedEligibleBalance s)
      (active : ∃ w, s.validators.data[i.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH) : UnassignedEligibleBalance last := by
    obtain ⟨old, located, assigned⟩ := active
    obtain ⟨afterExit, read, life⟩ :=
      (registryLifecycle_initiateValidatorExit exited).validators i.toNat old located
    have equal := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
    subst afterExit
    have notFar : v.activationEpoch ≠ FAR_FUTURE_EPOCH :=
      (life.activationEpoch assigned) ▸ assigned
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have funded := ((CapStepR.exit exited).2.1 held).setValidatorAt foundAt setAt
      (fun far => (notFar far).elim)
    have markedAssigned : ∀ w, marked.validators.data[i.toNat]? = some w →
        w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      intro w located
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.some.injEq] at located
      subst w
      exact notFar
    have slashingFunded := funded.transfer (t := { marked with slashings }) rfl
      (fun _ _ b _ _ read low => ⟨b, read, low⟩)
    exact ((slashingFunded.decrease markedAssigned lowered).increase raised).increase paid
  have partials (c : Prop) (held : PartialsAt c s) : PartialsAt c last := by
    have exitedHeld := (CapStepR.exit exited).2.2.1 c held
    have markedHeld := exitedHeld.setValidator found set (fun _ => rfl)
    have slashingHeld : PartialsAt c { marked with slashings } := markedHeld
    exact ((slashingHeld.decrease lowered).increase raised).increase paid
  have scheduled (held : ScheduledFree s) : ScheduledFree last := by
    have active : v.activationEpoch ≤ getCurrentEpoch exitedState := by
      obtain ⟨old, read, life⟩ :=
        (registryLifecycle_initiateValidatorExit exited).validators i.toNat
          _ (getValidator_eq_ok_iff.mp ((initiateValidatorExit_ok exited).choose_spec.1))
      have live := slashable _ ((initiateValidatorExit_ok exited).choose_spec.1)
      have assigned := assigned_of_slashable live
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at live
      have eq := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
      subst old
      rw [life.activationEpoch assigned, getCurrentEpoch,
        (frame_initiateValidatorExit exited).slot]
      exact live.1.2
    have markedHeld := ((CapStepR.exit exited).2.2.2.2 held).setValidatorAt
      (w := { v with slashed := true, withdrawableEpoch := max v.withdrawableEpoch withdrawal })
      (by simpa only [setValidator_eq_setValidatorAt] using set)
      (fun future _ => (UInt64.not_le.mpr future active).elim)
    have slashingHeld : ScheduledFree { marked with slashings } := markedHeld
    have markedActive : ∀ w,
        ({ marked with slashings } : BeaconState preset f).validators.data[i.toNat]? = some w →
        w.activationEpoch ≤ getCurrentEpoch { marked with slashings } := by
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      intro w located
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.some.injEq] at located
      subst w
      exact active
    exact ((slashingHeld.decrease markedActive lowered).increase raised).increase paid
  exact ⟨total.trans (CapStepR.data rfl), (fun held active =>
    (funding held active).transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)), partials,
    fun held => (scheduled held).transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem preKeyCharge_add {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (candidate : Nat → Bool) {key : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
      if j = s.validators.data.size then amount.toNat else 0 := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  have sizes : s.balances.data.size = s.validators.data.size := matched
  intro j
  by_cases equal : j = s.validators.data.size
  · subst j
    have funded : (validatorOfDeposit preset f key credentials amount).effectiveBalance.toNat ≤
        amount.toNat :=
      UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le key credentials amount)
    simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, ↓reduceIte, Option.map_some, Option.getD_some]
    split
    · change max (validatorOfDeposit preset f key credentials amount).effectiveBalance.toNat
        (min amount.toNat _) ≤ _
      omega
    · omega
  · simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem CapStep.add {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) := by
  have data := addValidatorToRegistry_validators_eq_push ok
  have partials : t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
    rfl
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  refine ⟨?_, (fun matched held => held.add matched ok), fun _ held =>
    held.transfer (.append data) forward (fun _ _ member => partials ▸ member)⟩
  refine {
    capped := ?_
    stored := ?_
    monotone := ?_
    forward := ?_
    forks := ?_
    proposers := ?_
    targetsAt := ?targetsAt
    capRises := ?capRises
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_
    unqueued := ?_ }
  · intro _ capped v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact capped v old
    · refine UInt64.le_trans ?_ (maxEffectiveBalanceAtFork_le_capBoundAt
        getValidatorFromDeposit_maxEffectiveBalance_le_izar)
      exact validatorOfDeposit_effectiveBalance_le_maxEffectiveBalanceAtFork _ _ _
  · intro _ stored izar v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact stored izar v old
    · exact getValidatorFromDeposit_maxEffectiveBalance_le_izar izar
  · intro i v found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨v, ?_, UInt64.le_refl _⟩
    simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using found
  · rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · have cache : t.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
      rfl
    intro _ held fulu i member
    rw [cache] at member
    obtain ⟨v, found, assigned⟩ := held fulu i member
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨v, by simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using found,
      assigned⟩
  · intro _ i v w before after _ flag _
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact ⟨flag, rfl, rfl⟩
  · intro i v w before after
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    have eq := Option.some.inj (read.symm.trans after)
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  · intro _ j w outside after slashed
    rw [data] at after
    simp only [Array.getElem?_push] at after
    split at after
    · cases after
      simp [validatorOfDeposit, validatorOfRounded] at slashed
    · have inside := (Array.getElem?_eq_some_iff.mp after).1
      omega
  · intro i v w before after _
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact ⟨.inl rfl, id⟩
  · intro i v w before after assigned
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have read : t.validators.data[i]? = some v := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact assigned
  case targetsAt =>
    have queue : t.pendingConsolidations = s.pendingConsolidations := by
      obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
      rfl
    intro _ _ held
    exact held.transfer (.append data) forward (fun _ _ member => queue ▸ member)
  case capRises =>
    intro _ _ i v before
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    exact ⟨v, by simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before,
      UInt64.le_refl _⟩

/-- A validator added at the end of the registry raises no balance but its own, from zero. -/
private theorem preKeyCharge_add_growth {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (candidate : Nat → Bool) {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32}
    {amount : Gwei} (matched : BalancesMatch s)
    (added : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    ∀ j, ((s.balances.data[j]?.map UInt64.toNat).getD 0) ≤
        ((t.balances.data[j]?.map UInt64.toNat).getD 0) ∧
      preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
        (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
          ((s.balances.data[j]?.map UInt64.toNat).getD 0)) := by
  have growth := preKeyCharge_add candidate matched added
  obtain ⟨_, balances⟩ := addValidatorToRegistry_push added matched
  have sizes : s.balances.data.size = s.validators.data.size := matched
  intro j
  have bound := growth j
  by_cases equal : j = s.validators.data.size
  · subst j
    simp only [balances, Array.getElem?_push, sizes, ↓reduceIte,
      Array.getElem?_eq_none (by omega : s.balances.data.size ≤ s.validators.data.size),
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] at bound ⊢
    exact ⟨Nat.zero_le _, by simpa using bound⟩
  · simp only [balances, Array.getElem?_push, sizes, equal, ↓reduceIte,
      Nat.add_zero] at bound ⊢
    exact ⟨Nat.le_refl _, by simpa using bound⟩

/-- From PQ, the new validator of a legacy deposit exits at once (spec e181c0d1e).

It was just added with no activation, no exit and no slashing.

So only its exit and withdrawable epochs change. -/
private theorem CapStep.exitAtOnce {f : Fork} {s added t : BeaconState preset f}
    -- The deposit has a key, credentials, an amount, an XMSS key and a VRF root.
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    -- The fork is Izar or later.
    {index : ValidatorIndex} {validator : Validator} {withdrawable : Epoch} (pq : .izar ≤ f)
    -- The registry of `added` is that of `s` with the validator of the deposit at the end.
    (pushed : added.validators.data = s.validators.data.push
      (validatorOfDeposit preset f key credentials amount xmssPubkey vrfRoot))
    -- The index is the position of that validator.
    (atEnd : index.toNat = s.validators.data.size)
    -- The registry of `added` holds `validator` at the index.
    (read : getValidator added index = .ok validator)
    -- The current epoch plus the withdrawability delay is `withdrawable`.
    (sum : Base.Uint64.addChecked (getCurrentEpoch added)
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawable)
    -- Setting the exit to the current epoch, and that withdrawable epoch, takes `added` to `t`.
    (set : added.setValidator index { validator with
      exitEpoch := getCurrentEpoch added, withdrawableEpoch := withdrawable } = .ok t) :
    -- The change from `added` to `t` keeps what `CapStepR` states.
    CapStepR config added t ∧
      -- Unassigned validators keep their funding and eligibility threshold.
      (UnassignedEligibleBalance added → UnassignedEligibleBalance t) ∧
      -- The validators of queued partial withdrawals keep their assigned activation.
      (∀ c, PartialsAt c added → PartialsAt c t) ∧
      -- Scheduled keys keep their activation reserve.
      (ScheduledFree added → ScheduledFree t) ∧
      -- The charge of each candidate does not rise.
      (∀ candidate j, preKeyCharge candidate t j ≤ preKeyCharge candidate added j) ∧
      -- The balances do not change.
      t.balances = added.balances := by
  have found := getValidator_eq_ok_iff.mp read
  rw [pushed, atEnd, Array.getElem?_push_size, Option.some.injEq] at found
  have slashed : validator.slashed = false := by rw [← found]; rfl
  have activation : validator.activationEpoch = FAR_FUTURE_EPOCH := by rw [← found]; rfl
  have exit : validator.exitEpoch = FAR_FUTURE_EPOCH := by rw [← found]; rfl
  have readAt : getValidatorAt added index.toNat = .ok validator := by
    rwa [← getValidator_eq_getValidatorAt]
  have setAt := (setValidator_eq_setValidatorAt added index _).symm.trans set
  refine ⟨CapStep.setValidator (w := { validator with
      exitEpoch := getCurrentEpoch added, withdrawableEpoch := withdrawable }) read
      (by intro _; exact UInt64.le_refl _) (by intro _; exact id) set
    (fun flag => absurd (slashed.symm.trans flag) (by decide))
    (retired := fun delay late _ _ => ?_)
    (frozen := fun far => absurd exit far) (unqueued := fun far => absurd exit far),
    fun held => held.setValidatorAt readAt setAt fun _ => ?_,
    fun _ held => held.setValidator read set fun _ => rfl,
    fun held => held.setValidatorAt setAt fun _ assigned => absurd activation assigned,
    fun candidate => preKeyCharge_setValidatorAt candidate readAt setAt rfl rfl id
      (fun _ assigned => absurd activation assigned), ?_⟩
  · -- A far exit leaves the current epoch far, where no positive delay fits.
    rw [exit] at late
    have total := Base.Uint64.addChecked_ok_iff.mp sum
    have farNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl
    have high := UInt64.le_iff_toNat_le.mp late
    have positive := delay pq
    omega
  · obtain ⟨-, eligible, unslashed⟩ := held index.toNat validator
      (getValidatorAt_eq_ok_iff.mp readAt) activation
    exact ⟨activation, UInt64.le_refl _, eligible, unslashed⟩
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

private theorem preKeyCharge_deposit_growth
    -- Two states, the candidates and a pending deposit.
    {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {deposit : PendingDeposit}
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Applying the pending deposit takes `s` to `t`.
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    -- The balance of each position does not shrink.
    ∀ j, ((s.balances.data[j]?.map UInt64.toNat).getD 0) ≤
        ((t.balances.data[j]?.map UInt64.toNat).getD 0) ∧
      -- Its charge grows by at most the growth of its balance.
      preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
        (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
          ((s.balances.data[j]?.map UInt64.toNat).getD 0)) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨index, raised⟩ | ⟨_, added', added, rest⟩
  · exact fun _ => ⟨Nat.le_refl _, by simp⟩
  · have growth := preKeyCharge_increase candidate raised
    obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    intro j
    have bound := growth j
    by_cases equal : j = index.toNat
    · subst j
      simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
        Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
        UInt64.toNat_add, Nat.mod_eq_of_lt fits] at bound ⊢
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · simp only [BeaconState.putBalance, Array.getElem?_set, Ne.symm equal,
        equal, ↓reduceIte, Nat.add_zero] at bound ⊢
      exact ⟨Nat.le_refl _, by simpa using bound⟩
  · rcases rest with same |
      ⟨index, validator, withdrawable, pq, atEnd, read, sum, set⟩
    · subst same
      exact preKeyCharge_add_growth candidate matched added
    · -- Or the new validator exits at once, which keeps every balance and no charge rises.
      obtain ⟨-, -, -, -, charge, balances⟩ := CapStep.exitAtOnce (config := config) pq
        (addValidatorToRegistry_validators_eq_push added) atEnd read sum set
      intro j
      obtain ⟨low, high⟩ := preKeyCharge_add_growth candidate matched added j
      rw [balances]
      exact ⟨low, Nat.le_trans (charge candidate j) high⟩
private theorem CapStep.deposit {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added', added, rest⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, fun _ => id⟩
  · exact ⟨CapStep.increase raised, (fun _ held => held.increase raised),
      (fun _ held => held.increase raised), fun _ held => held.increase raised⟩
  · rcases rest with same |
      ⟨index, validator, withdrawable, pq, atEnd, read, sum, set⟩
    · subst same
      exact ⟨(CapStep.add added).1, (CapStep.add (config := config) added).2.1,
        (CapStep.add (config := config) added).2.2,
        fun matched held => held.add matched added⟩
    · -- Or the new validator exits at once.
      obtain ⟨step, funded, partials, scheduled, -, -⟩ := CapStep.exitAtOnce (config := config) pq
        (addValidatorToRegistry_validators_eq_push added) atEnd read sum set
      exact ⟨(CapStep.add added).1.trans step,
        fun matched held => funded ((CapStep.add (config := config) added).2.1 matched held),
        fun c held => partials c ((CapStep.add (config := config) added).2.2 c held),
        fun matched held => scheduled (held.add matched added)⟩

private theorem CapStep.applyDeposit
    -- Two states, and the key, credentials, amount and signature of a deposit.
    {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    -- The deposit takes `s` to `t`.
    (ok : Consensus.applyDeposit config checks s key credentials amount signature = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, ok⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, (fun _ _ _ _ => Nat.le_refl _),
      fun _ => id⟩
  · exact ⟨CapStepR.data rfl, (fun _ held => held.transfer rfl
      (fun _ _ b _ _ read low => ⟨b, read, low⟩)), fun _ => id, (fun _ _ _ _ => Nat.le_refl _),
      fun _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · exact ⟨(CapStep.add added).1.trans (CapStepR.data rfl), (fun matched held =>
      ((CapStep.add (config := config) added).2.1 matched held).transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      (CapStep.add (config := config) added).2.2, (fun _ matched candidate i => by
        have growth := preKeyCharge_add candidate matched added i
        simpa only [preKeyCharge, UInt64.toNat_zero, ite_self, Nat.add_zero] using growth),
      fun matched held => (held.add matched added).reframe (Nat.le_refl _)
        (Nat.le_refl _) rfl rfl⟩
  · obtain ⟨step, funded, partials, scheduled⟩ := CapStep.deposit ok
    exact ⟨step, funded, partials, (fun electra => absurd electra (Nat.not_le_of_lt early)),
      scheduled⟩

private theorem CapStepR.processDeposit
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is before Heze.
    {before : f < .hegota}
    -- The deposit `deposit` comes from a block.
    {deposit : Deposit}
    -- The deposit takes `s` to `t`.
    (ok : processDeposit config checks before s deposit = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact ⟨(CapStepR.data (s := s)
    (t := { s with eth1DepositIndex := fun _ => next })).trans
      (CapStep.applyDeposit credited).1, (fun matched held =>
        (CapStep.applyDeposit (config := config) credited).2.1 matched
          (held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩))),
      (CapStep.applyDeposit (config := config) credited).2.2.1,
      (fun electra matched candidate i =>
        (CapStep.applyDeposit (config := config) credited).2.2.2.1 electra matched candidate i),
      fun matched held => (CapStep.applyDeposit (config := config) credited).2.2.2.2 matched
        (held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl)⟩

private theorem CapStep.registryEntry {f : Fork} {s t : BeaconState preset f}
    {i : Nat} (ok : updateRegistryEntry config s i = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (ScheduledFree s → ScheduledFree t) := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queue, marked, set, ok⟩ := ok
  have preserved : queued.activationEpoch = v.activationEpoch ∧
      (queued.effectiveBalance = v.effectiveBalance ∧
      queued.withdrawalCredentials = v.withdrawalCredentials) ∧
      (queued.slashed = v.slashed ∧ queued.exitEpoch = v.exitEpoch ∧
        queued.withdrawableEpoch = v.withdrawableEpoch) ∧
      queued.maxEffectiveBalance = v.maxEffectiveBalance := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queue
    exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨epoch, same, records, maxSame⟩ := preserved
  have cap : maxEffectiveBalanceAtFork preset f queued =
      maxEffectiveBalanceAtFork preset f v := by
    simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential, same.2, maxSame]
    rfl
  have first := CapStep.setValidatorAt (config := config) found
    (by intro _; rw [cap]; exact UInt64.le_refl _)
    (by intro _; rw [same.1, capBoundAt_congr cap (compounding_eq_of_credentials same.2)]; exact id)
    set (storedKept := fun held => maxSame ▸ held)
    (by simp only [records.1, records.2.1, records.2.2];
        exact fun flag assigned => ⟨flag, assigned, trivial⟩)
    (by intro _ unslashed slashed
        exact Bool.noConfusion (unslashed.symm.trans (records.1.symm.trans slashed)))
    (by intro _ _; exact epoch)
    (by simp only [records.1, records.2.1, records.2.2];
        exact fun _ _ flag _ => ⟨flag, trivial, trivial⟩)
    (frozen := fun _ => ⟨.inl records.2.1, fun compound => by
      unfold hasCompoundingWithdrawalCredential at compound ⊢
      rwa [same.2] at compound⟩)
    (unqueued := fun assigned => records.2.1 ▸ assigned)
    (keeps := fun compound => (compounding_eq_of_credentials same.2).trans compound)
  have funded (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
      (held : UnassignedEligibleBalance s) : UnassignedEligibleBalance marked := by
    apply held.setValidatorAt found set
    intro pending
    have before : v.activationEpoch = FAR_FUTURE_EPOCH := epoch ▸ pending
    obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) before
    obtain ⟨effective, _, flags, floor⟩ := queueForActivation_eligibility activation eligible queue
    exact ⟨before, UInt64.le_of_eq effective, floor, flags.trans unslashed⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    obtain ⟨last, retained, _, _, scheduled⟩ := CapStepR.exit exited
    exact ⟨first.trans last, (fun activation held => retained (funded activation held)),
      fun held => scheduled (held.setValidatorAt_kept found set epoch same.1 records.1)⟩
  · cases ok
    exact ⟨first, funded, fun held => held.setValidatorAt_kept found set epoch same.1 records.1⟩

private theorem CapStep.activate {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v : Validator} (found : getValidator s i = .ok v)
    (far : v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : activateValidator s i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH → UnassignedEligibleBalance s →
        ScheduledFree s → ScheduledFree t) := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨old, read, _, _, set⟩ := ok
  obtain rfl : old = v := Except.ok.inj (read.symm.trans found)
  refine ⟨CapStep.setValidator found (by intro _; exact UInt64.le_refl _) (by intro _; exact id) set
    (assigned := fun _ assigned => (assigned far).elim)
    (unqueued := fun assigned => assigned),
    ?_, ?_⟩
  · intro held
    rw [setValidator_eq_setValidatorAt] at set
    apply held.setValidatorAt (by simpa only [getValidator_eq_getValidatorAt] using found) set
    intro _
    obtain ⟨_, eligible, unslashed⟩ := held i.toNat old
      (by simpa only [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] using found) far
    exact ⟨far, UInt64.le_refl _, eligible, unslashed⟩
  · intro eligible funded held
    rw [setValidator_eq_setValidatorAt] at set
    apply held.setValidatorAt set
    intro _ _
    obtain ⟨balance, minimum, unslashed⟩ := funded i.toNat old
      (getValidator_eq_ok_iff.mp found) far
    exact ⟨minimum eligible, fun _ => balance, unslashed⟩

private theorem CapStep.registryElectra
    -- Two states, an activation epoch and a position `i`.
    {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat}
    -- From Electra, the registry update of the position `i`, with that activation epoch, gives `t`.
    (ok : updateRegistryEntryElectra config epoch s i = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume unassigned keys keep funding and threshold, and a finalized epoch not far future.
      (UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        -- Then no charge grows.
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Under those two conditions, the scheduled keys keep their activation reserve.
      (s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s →
        ScheduledFree s → ScheduledFree t) := by
  obtain ⟨v, found, ⟨queued, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, eligible, set⟩ |
      ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps ok
  · refine ⟨CapStep.setValidatorAt found (by intro _; exact UInt64.le_refl _)
      (by intro _; exact id) set, ?_, (fun _ held =>
        held.transfer (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)), ?_,
      fun _ _ held => held.setValidatorAt_kept found set rfl rfl rfl⟩
    · intro activation held
      apply held.setValidatorAt found set
      intro pending
      obtain ⟨_, _, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
      refine ⟨pending, UInt64.le_refl _, fun _ => ?_, unslashed⟩
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queued
      split at queued
      · exact UInt64.le_trans activation (of_decide_eq_true queued.2)
      · exact UInt64.le_of_eq (beq_iff_eq.mp queued.2).symm
    · intro _ _ candidate
      exact preKeyCharge_setValidatorAt candidate found set rfl rfl id
        (fun pending assigned => (assigned pending).elim)
  · exact ⟨(CapStepR.exit exited).1, (fun _ => (CapStepR.exit exited).2.1),
      (CapStepR.exit (config := config) exited).2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.2⟩
  · refine ⟨CapStep.setValidatorAt found (by intro _; exact UInt64.le_refl _)
      (by intro _; exact id) set
      (assigned := fun _ assigned => (assigned (activationEpoch_of_isEligibleForActivation
        eligible)).elim)
      (unqueued := fun assigned => assigned),
      ?_, (fun _ held =>
          held.transfer (.setValidatorAt found set
            ⟨fun assigned => (assigned (activationEpoch_of_isEligibleForActivation
              eligible)).elim, fun _ => rfl⟩)
            (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
            (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)), ?_, ?_⟩
    · intro _ held
      apply held.setValidatorAt found set
      intro _
      have pending := activationEpoch_of_isEligibleForActivation eligible
      obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
      exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
    · intro held finite candidate
      have pending := activationEpoch_of_isEligibleForActivation eligible
      apply preKeyCharge_setValidatorAt candidate found set rfl rfl
        (fun assigned => (assigned pending).elim)
      intro _ _
      apply (held i v (getValidatorAt_eq_ok_iff.mp found) pending).2.1
      have low : v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch := by
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      intro equal
      have strict := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt low finite)
      rw [equal] at strict
      omega
    · intro finite funded held
      have pending := activationEpoch_of_isEligibleForActivation eligible
      apply held.setValidatorAt set
      intro _ _
      obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ :=
        funded i v (getValidatorAt_eq_ok_iff.mp found) pending
      have low' : v.activationEligibilityEpoch ≤ s.finalizedCheckpoint.epoch := by
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      have notFar : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
        intro equal
        have strict := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt low' finite)
        rw [equal] at strict
        omega
      exact ⟨minimum notFar, fun _ => ⟨b, read, low⟩, unslashed⟩
  · exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, fun _ _ _ _ => Nat.le_refl _,
      fun _ _ => id⟩

private theorem CapStepR.registry
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry updates take `s` to `t`.
    (ok : processRegistryUpdates config s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- From Electra, under that bound, no charge grows.
      (.pectra ≤ f → f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- It needs unassigned keys with funding and threshold and a finalized epoch not far future.
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Under that bound and those two conditions, scheduled keys keep their activation reserve.
      (f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledFree s → ScheduledFree t) := by
  -- From PQ the pass sets eligibility, ejects and activates, once over the registry.
  --
  -- The other facts are stated only before PQ.
  by_cases pq : .pq ≤ f
  · obtain ⟨_, -, pass⟩ := processRegistryUpdates_ok_of_pq pq ok
    exact ⟨foldlM_ok_invariant (CapStepR config s)
        (fun _ _ _ previous edge => previous.trans (CapStep.registryElectra edge).1)
        (CapStepR.refl s) pass,
      fun early => absurd pq (Nat.not_le_of_lt early),
      fun early => absurd pq (Nat.not_le_of_lt early),
      fun _ early => absurd pq (Nat.not_le_of_lt early),
      fun early => absurd pq (Nat.not_le_of_lt early)⟩
  have early : f < .pq := Nat.lt_of_not_le pq
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (.pectra ≤ f → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      UnassignedEligibleBalance a → a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      ∀ (candidate : Nat → Bool) j, preKeyCharge candidate b j ≤ preKeyCharge candidate a j) ∧
    b.finalizedCheckpoint = a.finalizedCheckpoint ∧
    (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
      UnassignedEligibleBalance a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, fun _ => id, (fun _ _ _ _ _ _ => Nat.le_refl _), rfl,
      fun _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, (fun activation => two.2.1 activation ∘ one.2.1 activation),
      fun c => two.2.2.1 c ∘ one.2.2.1 c,
      (fun electra activation held finite candidate j =>
        (two.2.2.2.1 electra activation (one.2.1 activation held)
          (by rw [one.2.2.2.2.1]; exact finite) candidate j).trans
          (one.2.2.2.1 electra activation held finite candidate j)),
      two.2.2.2.2.1.trans one.2.2.2.2.1,
      fun activation finite funded held => two.2.2.2.2.2 activation
        finite (one.2.1 activation funded)
        (one.2.2.2.2.2 activation finite funded held)⟩
  suffices held : R s t from
    ⟨held.1, fun _ => held.2.1, fun _ => held.2.2.1, fun electra _ => held.2.2.2.1 electra,
      fun _ => held.2.2.2.2.2⟩
  -- One step of the Electra pass, at any activation epoch.
  have entry {a b : BeaconState preset f} {epoch : Epoch} {i : Nat} (previous : R s a)
      (edge : updateRegistryEntryElectra config epoch a i = .ok b) : R s b :=
    trans previous
      ⟨(CapStep.registryElectra edge).1, (CapStep.registryElectra edge).2.1,
        (CapStep.registryElectra edge).2.2.1,
        (fun _ _ => (CapStep.registryElectra edge).2.2.2.1),
        (frame_updateRegistryEntryElectra edge).finalized,
        fun _ finite funded held => (CapStep.registryElectra edge).2.2.2.2
          (by rw [previous.2.2.2.2.1]; exact finite) funded held⟩
  by_cases electra : .pectra ≤ f
  · exact processRegistryUpdates_invariant_of_electra electra (R s)
      (fun _ _ _ _ _ previous edge => entry previous edge) (refl s) ok
  · obtain ⟨middle, _, updated, _, activated⟩ :=
      processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
    have before : f < .glamsterdam :=
      Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
    have small : middle.validators.data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (middle.validators.size_le before) (UInt64.toNat_lt _)
    have first : R s middle := foldlM_ok_invariant (R s)
      (fun _ _ _ previous edge => trans previous
        ⟨(CapStep.registryEntry edge).1, (CapStep.registryEntry edge).2.1,
          (fun _ _ later => (electra later).elim),
          (fun later => (electra later).elim),
          (frame_updateRegistryEntry edge).finalized,
          fun _ _ _ => (CapStep.registryEntry edge).2.2⟩) (refl s) updated
    refine trans first
      (foldActivateValidator_of_queue R refl
        (fun one two => trans one two) ?_
        (List.Nodup.sublist (List.take_sublist _ _) (activationQueue_nodup small))
        (fun i member => ?_) activated)
    · intro a b i v original member located epoch found far ok
      refine ⟨(CapStep.activate found far ok).1,
        (fun _ => (CapStep.activate (config := config) found far ok).2.1),
        (fun _ _ later => (electra later).elim),
        (fun later => (electra later).elim),
        (frame_activateValidator ok).finalized, ?_⟩
      intro _ finite funded held
      apply (CapStep.activate (config := config) found far ok).2.2 ?_
        funded held
      obtain ⟨position, queued, equal, read, eligible⟩ :=
        mem_activationQueue (List.mem_of_mem_take member)
      have inside := (Array.getElem?_eq_some_iff.mp read).1
      have exactIndex : i.toNat = position := by
        have fits : position < UInt64.size := by change position < 2 ^ 64; omega
        rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      have same : original = queued := Except.ok.inj
        (located.symm.trans (by simp [getValidator, exactIndex, read]))
      have low : original.activationEligibilityEpoch ≤ middle.finalizedCheckpoint.epoch := by
        subst queued
        simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
        exact eligible.1
      have finiteMiddle : middle.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH := by
        rw [first.2.2.2.2.1]
        exact finite
      intro farEpoch
      rw [epoch] at farEpoch
      have lt := UInt64.lt_of_le_of_lt low finiteMiddle
      rw [farEpoch] at lt
      exact UInt64.lt_irrefl _ lt
    · obtain ⟨position, v, equal, found, eligible⟩ :=
        mem_activationQueue (List.mem_of_mem_take member)
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      have exactIndex : i.toNat = position := by
        have fits : position < UInt64.size := by
          change position < 2 ^ 64
          omega
        rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      exact ⟨v, by simp [getValidator, exactIndex, found],
        activationEpoch_of_isEligibleForActivation eligible⟩

private theorem CapStep.excess
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `i` is a validator index.
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    -- Queueing the excess active balance of `i` takes `s` to `t`.
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s →
        -- This needs an unassigned `i` to have at most `MIN_ACTIVATION_BALANCE` effective balance.
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch = FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance t) ∧
      -- The pending partial withdrawals stay.
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s →
        -- This needs a scheduled `i` to have at most `MIN_ACTIVATION_BALANCE` effective balance.
        (∀ v, s.validators.data[i.toNat]? = some v →
          getCurrentEpoch s < v.activationEpoch → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  have frame := run.result_writes
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · have set := run.loweredOk above
    obtain ⟨_, lowered⟩ := setBalance_ok set
    -- The result keeps the registry of the lowered state and takes its balances.
    have validators : run.result.validators = run.lowered.validators := by
      rw [frame, lowered]
      rfl
    have balances : run.result.balances = run.lowered.balances := by
      rw [run.balances_result, ite_eq_left above]
    refine ⟨by rw [frame]; exact CapStepR.data rfl, ?_, by rw [frame], ?_⟩
    · intro held retained
      exact (held.setBalance retained set).transfer (by rw [validators])
        (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
    · intro held retained
      exact (held.setBalance (fun v found future assigned => retained v found future assigned)
        set).transfer (by rw [frame, lowered]; exact UInt64.le_refl _) (by rw [validators])
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  -- Without an excess the state stays.
  · rw [run.result_of_not_lt above]
    exact ⟨CapStepR.refl _, fun held _ => held, rfl, fun held _ => held⟩

private theorem preKeyCharge_excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} (candidate : Nat → Bool)
    (ok : queueExcessActiveBalance s electra index = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  apply preKeyCharge_notRaised candidate
    (congrArg (·.data) (queueExcessActiveBalance_validators ok))
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  -- The balance at the index becomes `min b MIN_ACTIVATION_BALANCE`, and every other stays.
  intro i amount located
  rw [run.getElem?_balances_result] at located
  split at located
  · rename_i equal
    subst equal
    rw [Option.some.injEq] at located
    subst amount
    rw [UInt64.min_def]
    split
    · exact ⟨run.balance, getBalance_eq_ok_iff.mp run.balanceOk, UInt64.le_refl _⟩
    · rename_i above
      exact ⟨run.balance, getBalance_eq_ok_iff.mp run.balanceOk,
        UInt64.le_of_lt (UInt64.not_le.mp above)⟩
  · exact ⟨amount, located, UInt64.le_refl _⟩

/-- From Electra, switching a validator's credential prefix to compounding never lowers its cap. -/
private theorem cap_le_switched {f : Fork} (caps : CapOrder preset) (electra : .pectra ≤ f)
    {v : Validator} :
    maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } := by
  have order := UInt64.le_iff_toNat_le.mp caps.compounding
  have switched : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = true := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  by_cases izar : Fork.izar ≤ f
  · -- From Izar the cap is the stored one, which the credentials do not change.
    simp only [maxEffectiveBalanceAtFork, izar, ↓reduceIte]
    exact UInt64.le_refl _
  rw [UInt64.le_iff_toNat_le]
  unfold maxEffectiveBalanceAtFork
  simp only [izar, electra, ↓reduceIte, getMaxEffectiveBalance, switched]
  split
  · exact Nat.le_refl _
  · exact order

private theorem CapStep.compounding
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `i` is a validator index.
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Switching `i` to compounding credentials takes `s` to `t`.
    (ok : switchToCompoundingValidator s electra i = .ok t)
    -- The validator at `i` has no assigned exit epoch.
    (unassigned : ∀ v, s.validators.data[i.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If `i` has an assigned activation epoch, unassigned keys keep funding and threshold.
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If `i` has an assigned activation epoch, no charge grows.
      ((∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) → ∀ candidate j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- If `i` activated at or before the current epoch, scheduled keys keep their reserve.
      (ScheduledFree s → (∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≤ getCurrentEpoch s) → ScheduledFree t) := by
  obtain ⟨run, after⟩ := switchToCompoundingValidator_steps ok
  have found := run.validatorOk
  have set := run.switchedOk
  have queued : queueExcessActiveBalance run.switched electra i = .ok t := by
    rw [after]
    exact run.queuedOk
  -- Name the record that the switch reads and the state with the new credentials.
  generalize run.validator = v at found set
  generalize run.switched = middle at set queued
  -- The switch writes the compounding prefix into byte 0.
  have switched : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = true := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  obtain ⟨cap, funding, partials, scheduled⟩ := CapStep.excess (config := config) queued
  have step : CapStepR config s t := by
    apply CapStepR.trans (CapStep.setValidator found ?_ ?_ set
      (frozen := fun assigned => False.elim (assigned (unassigned v
        (getValidator_eq_ok_iff.mp found))))
      (unqueued := fun assigned => False.elim (assigned (unassigned v
        (getValidator_eq_ok_iff.mp found))))
      (keeps := fun _ => switched)) cap
    · intro _; exact cap_le_switched caps electra
    · intro _ bound
      exact UInt64.le_trans bound
        (capBoundAt_mono (cap_le_switched caps electra) fun _ => switched)
  refine ⟨step, ?_, ?_, ?_, ?_⟩
  · intro held assigned
    have notFar := assigned v (getValidator_eq_ok_iff.mp found)
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    apply funding (held.setValidatorAt foundAt setAt (fun far => (notFar far).elim))
    intro w located pending
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at located
    subst w
    exact (notFar pending).elim
  · intro _ held
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact (held.setValidator found set (fun _ => rfl)).transfer
      (.of_data (congrArg (·.data) (queueExcessActiveBalance_validators queued)))
      step.forward (fun _ _ member => by simpa [partials] using member)
  · intro assigned candidate j
    have active := assigned v (getValidator_eq_ok_iff.mp found)
    have charge := preKeyCharge_setAssigned candidate found set active active j
    exact (preKeyCharge_excess candidate queued j).trans (Nat.le_of_eq charge)
  · intro held active
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    refine scheduled (held.setValidatorAt_kept foundAt setAt rfl rfl rfl) ?_
    intro w located future _
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at located
    subst w
    exact (UInt64.not_le.mpr future (active v (getValidator_eq_ok_iff.mp found))).elim

private theorem CapStepR.setEth1WithdrawalCredentials
    -- Two states, a position `i`, its validator `v` and an execution address.
    {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} {address : ExecutionAddress}
    -- The position `i` of `s` holds `v`.
    (found : getValidatorAt s i = .ok v)
    -- Writing `v` with execution credentials for the address at `i` takes `s` to `t`.
    (set : s.setValidatorAt i
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } = .ok t)
    -- The credentials of `v` start with the BLS prefix.
    (bls : v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  have before : hasCompoundingWithdrawalCredential v = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls,
      BLS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have after : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      eth1WithdrawalCredentials_prefix, ETH1_ADDRESS_WITHDRAWAL_PREFIX,
        COMPOUNDING_WITHDRAWAL_PREFIX]
  have cap : maxEffectiveBalanceAtFork preset f
      { v with withdrawalCredentials := eth1WithdrawalCredentials address } =
      maxEffectiveBalanceAtFork preset f v := by
    simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance, before, after,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, (fun _ held => held.setValidatorAt found set (fun _ => rfl)), ?_,
    fun held => held.setValidatorAt_kept found set rfl rfl rfl⟩
  rotate_left
  · intro held
    apply held.setValidatorAt found set
    intro pending
    obtain ⟨_, eligible, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
    exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩
  · intro candidate j
    exact preKeyCharge_setValidatorAt candidate found set rfl cap id
      (fun far assigned => (assigned far).elim) j
  · apply CapStep.setValidatorAt found (fun _ => UInt64.le_of_eq cap.symm) ?_ set
      (frozen := fun _ => ⟨.inl rfl, fun compound => Bool.noConfusion (after.symm.trans compound)⟩)
      (keeps := fun compound => Bool.noConfusion (before.symm.trans compound))
    intro _
    simpa only [capBoundAt_congr cap (after.trans before.symm)] using (id : v.effectiveBalance ≤
      capBoundAt preset f v → _)

private theorem CapStepR.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact CapStepR.setEth1WithdrawalCredentials
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.nextOk) run.blsPrefix

private theorem CapStep.consolidate
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, with source and target indices and a source validator.
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    -- The source index holds `source`.
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no assigned exit epoch.
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- The source has an assigned activation epoch.
    (sourceAssigned : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- That activation epoch is at or before the current epoch.
    (sourceActive : source.activationEpoch ≤ getCurrentEpoch s)
    -- The target has an assigned activation epoch at or before the current epoch.
    (target : ∃ v, s.validators.data[targetIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s)
    -- Queueing the consolidation takes `s` to `t`.
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  simp only [queueConsolidation, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, Base.Uint64.addChecked_ok_iff, pure, Except.pure] at ok
  obtain ⟨⟨churned, epoch⟩, churn, withdrawal, _, marked, set, pending, appended, ok⟩ := ok
  simp only [Except.ok.injEq] at ok
  subst ok
  have validators := (computeConsolidationEpochAndUpdateChurn_earliest churn).2.1
  have read : getValidator churned sourceIndex = .ok source := by
    rw [getValidator, validators, found]
  have partials : churned.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
    rfl
  have charge : ∀ candidate i, preKeyCharge candidate
      { marked with pendingConsolidations := fun _ => pending } i ≤ preKeyCharge candidate s i := by
    intro candidate i
    have step := preKeyCharge_setAssigned candidate read set sourceAssigned sourceAssigned i
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    simpa only [preKeyCharge, validators, balances] using Nat.le_of_eq step
  have forward : getCurrentEpoch s ≤ getCurrentEpoch churned := by
    rw [getCurrentEpoch, getCurrentEpoch,
      (frame_computeConsolidationEpochAndUpdateChurn churn).slot]
    exact UInt64.le_refl _
  refine ⟨?cap, ?funded, ?partials, charge, ?scheduled⟩
  case partials =>
    intro _ held
    have middle := held.transfer (.of_data (congrArg (·.data) validators)) forward
      (fun _ _ member => by simpa [partials] using member)
    exact (middle.setValidator read set (fun _ => rfl)).transfer (.of_data rfl)
      (UInt64.le_refl _) (fun _ _ member => member)
  case scheduled =>
    intro held
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have middle := held.transfer forward (congrArg (·.data) validators)
      (fun _ _ b _ _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    exact (middle.setValidatorAt_kept (v := source)
      (w := { source with exitEpoch := epoch, withdrawableEpoch := withdrawal })
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt rfl rfl rfl).transfer
      (UInt64.le_refl _) rfl (fun _ _ b _ _ _ located low => ⟨b, located, low⟩)
  case funded =>
    intro held
    have balances : churned.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have middle := held.transfer (congrArg (·.data) validators)
      (fun _ _ b _ _ located low => ⟨b, by rw [balances]; exact located, low⟩)
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    have retained := middle.setValidatorAt
      (by simpa only [getValidator_eq_getValidatorAt] using read) setAt (fun pending => by
        obtain ⟨_, eligible, unslashed⟩ := held sourceIndex.toNat source found pending
        exact ⟨pending, UInt64.le_refl _, eligible, unslashed⟩)
    exact retained.transfer rfl (fun _ _ b _ _ located low => ⟨b, located, low⟩)
  case cap =>
    have cache : churned.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have queue : churned.pendingConsolidations = s.pendingConsolidations := by
      obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
      rfl
    have first := (CapStepR.data (config := config) (by rw [validators])
      (frame_computeConsolidationEpochAndUpdateChurn churn).slot cache
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
        (fun _ _ member => queue ▸ member))).trans
      (CapStep.setValidator read (by intro _; exact UInt64.le_refl _) (by intro _; exact id) set
        (fun _ assigned => False.elim (assigned far))
        (unqueued := fun assigned => False.elim (assigned far))
        (retired := by
          intro _ assigned _ _
          have sourceEpoch := (frame_computeConsolidationEpochAndUpdateChurn churn).epochs.1
          have bound := UInt64.le_iff_toNat_le.mp assigned
          rw [sourceEpoch, far] at bound
          obtain ⟨run, -⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
          have checked := computeActivationExitEpoch_ok_iff.mp run.firstEpochOk
          change 18446744073709551615 ≤ _ at bound
          omega)
        (frozen := fun assigned => False.elim (assigned far)))
    refine first.trans (CapStepR.data rfl rfl rfl ?_)
    intro _ c held witness entry member
    have data := appendWithinLimit_data appended
    change entry ∈ pending.data.toList at member
    rw [data, Array.toList_push, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact held witness entry old
    · intro index named
      have located : ∃ v, s.validators.data[index.toNat]? = some v ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl
        · exact ⟨source, found, sourceAssigned, sourceActive⟩
        · exact target
      obtain ⟨v, foundTarget, assigned, reached⟩ := located
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      by_cases eq : index.toNat = sourceIndex.toNat
      · have same := Option.some.inj (found.symm.trans (eq ▸ foundTarget))
        subst v
        refine ⟨{ source with exitEpoch := epoch, withdrawableEpoch := withdrawal }, ?_, assigned,
          fun _ => UInt64.le_trans reached forward⟩
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, eq]
      · refine ⟨v, ?_, assigned, fun _ => UInt64.le_trans reached forward⟩
        simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set, Ne.symm eq, validators] using foundTarget

private theorem CapStepR.consolidationRequest
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `request` is a consolidation request.
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, target, accepted, queued⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  · have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
    have read {v} (found : s.validators.data[index.toNat]? = some v) : v = validator :=
      Option.some.inj (found.symm.trans switch.found)
    obtain ⟨step, retained, partials, charge, scheduled⟩ := CapStep.compounding caps switched
      (fun _ found => read found ▸ valid.2)
    have assigned : ∀ v, s.validators.data[index.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun v found =>
      assigned_of_active (epoch := getCurrentEpoch s)
        (read found ▸ valid.1.2)
    have active : ∀ v, s.validators.data[index.toNat]? = some v →
        v.activationEpoch ≤ getCurrentEpoch s := fun v found =>
      activationLe_of_active (e := getCurrentEpoch s)
        (read found ▸ valid.1.2)
    exact ⟨step, (fun held => retained held assigned), partials, charge assigned,
      fun held => scheduled held active⟩
  · exact CapStep.consolidate accepted.sourceAt accepted.sourceStays
      (assigned_of_active (epoch := getCurrentEpoch s) accepted.sourceActive)
      (activationLe_of_active (e := getCurrentEpoch s) accepted.sourceActive)
      ⟨target, accepted.targetAt,
        assigned_and_le_of_active (epoch := getCurrentEpoch s) accepted.targetActive⟩ queued

private theorem CapStep.partialWithdrawal
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, with a validator index `i` and a validator `v`.
    {electra : .pectra ≤ f} {i : ValidatorIndex} {v : Validator}
    -- The request asks for `amount`, and `owed` is the amount already pending for `i`.
    {amount owed : Gwei}
    -- The partial withdrawal request of `i` takes `s` to `t`.
    (ok : requestPartialWithdrawal config s electra i v amount owed = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s →
        -- This needs `i` to be assigned, and reached when `c` holds.
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (c → w.activationEpoch ≤ getCurrentEpoch s)) →
        PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  rcases requestPartialWithdrawal_steps ok with
      rfl | ⟨_, middle, _, _, pending, churned, -, appended, rfl⟩
  · exact ⟨CapStepR.refl _, id, fun _ held _ => held, fun _ _ => Nat.le_refl _, id⟩
  · have validators := (computeExitEpochAndUpdateChurn_earliest churned).2.1
    have queue : middle.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    have balances : middle.balances = s.balances := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    have forward : getCurrentEpoch s ≤ getCurrentEpoch middle := by
      rw [getCurrentEpoch, getCurrentEpoch, (frame_computeExitEpochAndUpdateChurn churned).slot]
      exact UInt64.le_refl _
    refine ⟨?_, ?_, ?_, fun candidate i => Nat.le_of_eq
      (preKeyCharge_same candidate (congrArg (·.data) validators) balances i), ?_⟩
    · exact CapStepR.data (by rw [validators])
        (frame_computeExitEpochAndUpdateChurn churned).slot
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          rfl)
        (by
          obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
          exact fun _ _ => id)
    · intro held
      apply held.transfer (congrArg (·.data) validators)
      intro j w b found far read low
      have balances : middle.balances = s.balances := by
        obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
        rfl
      exact ⟨b, by simpa [balances] using read, low⟩
    · intro c held assigned witness entry member
      change entry ∈ pending.data.toList at member
      rw [appendWithinLimit_data appended, Array.toList_push,
        List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · obtain ⟨w, read, far, active⟩ := held witness entry (by simpa [queue] using old)
        exact ⟨w, by simpa [validators] using read, far,
          fun reach => UInt64.le_trans (active reach) forward⟩
      · obtain ⟨w, read, far, active⟩ := assigned
        exact ⟨w, by simpa [validators] using read, far,
          fun reach => UInt64.le_trans (active reach) forward⟩
    · intro held
      apply held.transfer forward (congrArg (·.data) validators)
      intro j w b found far assigned read low
      exact ⟨b, by simpa [balances] using read, low⟩

private theorem CapStepR.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, v, _, accepted, withdrawn⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  · exact CapStepR.exit exited
  · -- The requesting validator may make a request, so it is active.
    obtain ⟨step, funded, retained, charge, scheduled⟩ := CapStep.partialWithdrawal withdrawn
    exact ⟨step, funded, fun c held => retained c held ⟨v, accepted.found,
      assigned_and_reached_of_canRequest accepted.allowed⟩,
      charge, scheduled⟩

private theorem CapStep.depositRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  exact ⟨CapStepR.data rfl, fun held => held.transfer rfl
    (fun _ _ b _ _ read low => ⟨b, read, low⟩), fun _ => id, fun _ _ => Nat.le_refl _,
    fun held => held.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.requests
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The block body is `body`, and the fork `f` is Electra or later and before Gloas.
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The execution requests of the body take `s` to `t`.
    (ok : processExecutionRequests config s body electra = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun candidate i => (two.2.2.2.1 candidate i).trans (one.2.2.2.1 candidate i),
      two.2.2.2.2 ∘ one.2.2.2.2⟩
  exact processExecutionRequests_step_of R refl trans
    (fun ok => CapStep.depositRequest ok)
    (fun ok => CapStepR.withdrawalRequest ok)
    (fun ok => CapStepR.consolidationRequest caps ok) ok

private theorem preKeyCharge_slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (candidate : Nat → Bool) (proposers : AssignedProposers s)
    (early : f < .izar)
    (ok : slashValidator config s index none = .ok t) :
    ∀ i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i := by
  obtain ⟨run, result⟩ := slashValidator_ok ok
  have markCharge := preKeyCharge_setValidatorAt candidate
    (v := run.validator) (w := { run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable })
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.markedOk) rfl rfl id
    (fun far assigned => (assigned far).elim)
  have exitedProposers := (CapStepR.exit run.exitedOk).1.proposers early proposers
  have markedProposers : AssignedProposers run.marked := exitedProposers.transfer
    (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩) (fun late => ⟨late, by
      obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
      rw [marked]
      rfl⟩)
  have loweredProposers : AssignedProposers run.lowered :=
    (CapStep.decrease (config := config) run.loweredOk).proposers early markedProposers
  have assigned : ∀ v, run.lowered.validators.data[run.proposer.toNat]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro v read
    obtain ⟨w, named, active⟩ := loweredProposers.selected run.proposerOk
    obtain rfl := Option.some.inj (named.symm.trans read)
    exact active
  have first := preKeyCharge_increase_assigned candidate assigned run.raisedOk
  have second := preKeyCharge_increase_assigned candidate (by
    intro v read
    apply assigned v
    simpa only [increaseBalance_validators run.raisedOk, Option.getD_none] using read)
    run.whistleblowerPaidOk
  -- From Gloas the result also cancels payments of builders, which no charge reads.
  rw [result, run.result_writes]
  intro i
  change preKeyCharge candidate run.whistleblowerPaid i ≤ _
  have down := preKeyCharge_decrease candidate run.loweredOk i
  have markedCharge := markCharge i
  have exitedCharge := (CapStepR.exit run.exitedOk).2.2.2.1 candidate i
  rw [second i, first i]
  exact down.trans (markedCharge.trans exitedCharge)

private theorem CapStepR.proposerSlashing
    -- Two states and a proposer slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    -- The proposer slashing takes `s` to `t`.
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, if the proposers of the lookahead have assigned activations, no charge grows.
      (f < .izar → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  have slashed := slashValidator_of_processProposerSlashing ok
  obtain ⟨step, retained, partials, scheduled⟩ := CapStep.slash (fun w read => by
    obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
    exact run.slashable) slashed
  exact ⟨step, (fun held => retained held
    ⟨_, getValidator_eq_ok_iff.mp run.proposerOk, assigned_of_slashable run.slashable⟩), partials,
    (fun early proposers candidate => preKeyCharge_slash candidate proposers early slashed),
    scheduled⟩

private theorem CapStep.attesterSlashing_of
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- A relation between two states of the fork.
    (R : BeaconState preset f → BeaconState preset f → Prop)
    -- The relation is reflexive.
    (refl : ∀ a, R a a)
    -- The relation is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- It holds across the slashing of a slashable validator, with no whistleblower.
    (each : ∀ {a b : BeaconState preset f} {index : ValidatorIndex},
      (∀ v, getValidator a index = .ok v →
        isSlashableValidator v (getCurrentEpoch a) = true) →
      slashValidator config a index none = .ok b → R a b)
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- The relation holds from `s` to `t`.
      R s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  refine foldlM_slashIfSlashable_rel (fun a b => CapStepR config a b ∧
    (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ R a b)
    (fun a => ⟨CapStepR.refl a, id, fun _ => id, refl a⟩)
    (fun one two => ⟨one.1.trans two.1, two.2.1 ∘ one.2.1, fun c => two.2.2.1 c ∘ one.2.2.1 c,
      trans one.2.2.2 two.2.2.2⟩) (fun {middle _ i _} found slashable slashed => ?_) folded
  have readSlashable : ∀ w, getValidator middle i = .ok w →
      isSlashableValidator w (getCurrentEpoch middle) = true := by
    intro w read
    obtain rfl := Except.ok.inj (found.symm.trans read)
    exact slashable
  obtain ⟨step, retained, partials, _⟩ := CapStep.slash readSlashable slashed
  exact ⟨step, (fun held => retained held
    ⟨_, getValidator_eq_ok_iff.mp found, assigned_of_slashable slashable⟩),
    partials, each readSlashable slashed⟩

private theorem CapStepR.attesterSlashing
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, if the proposers of the lookahead have assigned activations, no charge grows.
      (f < .izar → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- It keeps the activation reserve of each key scheduled after the current epoch.
      (ScheduledFree s → ScheduledFree t) := by
  have whole := CapStep.attesterSlashing_of
    (fun a b => CapStepR config a b ∧
      (f < .izar → AssignedProposers a → ∀ candidate i,
        preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
      (ScheduledFree a → ScheduledFree b))
    (fun a => ⟨CapStepR.refl a, (fun _ _ _ _ => Nat.le_refl _), id⟩)
    (fun one two => ⟨one.1.trans two.1,
      fun early proposers candidate i =>
        (two.2.1 early (one.1.proposers early proposers) candidate i).trans
          (one.2.1 early proposers candidate i), two.2.2 ∘ one.2.2⟩)
    (fun slashable slashed => ⟨(CapStep.slash slashable slashed).1,
      (fun early proposers candidate => preKeyCharge_slash candidate proposers early slashed),
      (CapStep.slash (config := config) slashable slashed).2.2.2⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.1, whole.2.2.2.2⟩

private theorem preKeyCharge_attestation {f : Fork} {s t : BeaconState preset f}
    {parentSlot : Slot} {attestation : Attestation preset f}
    (altair : .altair ≤ f) (candidate : Nat → Bool) (matched : BalancesMatch s)
    (proposers : AssignedProposers s)
    (ok : processAttestation config checks s parentSlot attestation = .ok t) :
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  have registry := congrArg (·.data) (processAttestation_registry ok).1
  rw [processAttestation_of_altair altair] at ok
  obtain ⟨_, _, _, proposer, _, _, _, chosen, _, _, _, balances⟩ :=
    processAttestationAltair_balance ok
  apply preKeyCharge_of_live_balances candidate registry matched
  intro i v found pending balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  have different : proposer.toNat ≠ i := by
    intro equal
    obtain ⟨w, named, assigned⟩ := proposers.selected chosen
    rw [equal, found, Option.some.injEq] at named
    subst w
    exact assigned pending
  have same : final = balance := by
    apply UInt64.toNat_inj.mp
    simpa only [different, ↓reduceIte, Nat.add_zero] using value
  exact same ▸ located

private theorem preKeyCharge_sync
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .izar} {aggregate : SyncAggregate preset}
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Each validator with a key of the current sync committee has an assigned activation epoch.
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.pubkey = key →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- From Fulu, each proposer of the lookahead has an assigned activation epoch.
    (proposers : AssignedProposers s)
    -- The sync aggregate takes `s` to `t`.
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- The charge of each position stays.
    ∀ i, preKeyCharge candidate t i = preKeyCharge candidate s i := by
  obtain ⟨_, _, members, proposer, _, _, mapped, chosen, balances⟩ :=
    processSyncAggregate_balance ok
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply preKeyCharge_of_live_balances candidate (by rw [shape]) matched
  intro i v found pending balance read
  obtain ⟨final, located, value⟩ := balances i balance read
  have apart : ∀ member ∈ (members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      member.1.toNat ≠ i := by
    intro member inside
    apply sync_member_not_unassigned mapped found
      (fun key keyed equal => assigned key keyed i v found equal.symm pending)
    exact (List.of_mem_zip (by simpa only [Array.toList_zip] using inside)).1
  have same : final = balance := by
    apply UInt64.toNat_inj.mp
    rw [value]
    apply List.foldlRecOn (motive := fun n : Nat => n = balance.toNat)
      (members.zip aggregate.syncCommitteeBits.bits.toArray).toList _ rfl
    intro amount previous member inside
    by_cases signed : member.2 = true
    · have different : proposer.toNat ≠ i := by
        intro equal
        obtain ⟨w, named, active⟩ := proposers.selected (chosen ⟨member, inside, signed⟩)
        rw [equal, found, Option.some.injEq] at named
        subst w
        exact active pending
      simpa only [signed, ↓reduceIte, apart member inside, different, Nat.add_zero] using previous
    · simpa only [signed, Bool.false_eq_true, ↓reduceIte, apart member inside] using previous
  exact same ▸ located

private theorem CapStep.withdrawals
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is before Izar.
    (early : f < .izar)
    -- The fork `f` is Capella or later.
    {capella : .shapella ≤ f}
    -- The execution payload `payload` exists only when the fork is before Gloas.
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The withdrawal step takes `s` to `t`.
    (ok : processWithdrawals s capella payload = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The registry stays.
      t.validators.data = s.validators.data ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered epochs, queued partials of keys activated by now, and capped balances.
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s → EffectiveBalancesCapped s →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i)
  have applies {expected : ExpectedWithdrawals}
      (applied : applyExpectedWithdrawals s capella expected = .ok t) : R s t := by
    apply applyExpectedWithdrawals_of_updates R
      (fun a => ⟨CapStepR.refl a, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
        two.2.2.1.trans one.2.2.1,
        fun candidate i => (two.2.2.2 candidate i).trans (one.2.2.2 candidate i)⟩)
      (fun withdrawn => by
        obtain ⟨-, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases withdrawn
        -- A withdrawal of a builder lowers only the balance of that builder.
        · exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
        · rw [applyWithdrawal_eq withdrawn]
          exact ⟨CapStepR.data rfl, fun _ => id, rfl, fun candidate i => by
            simpa only [preKeyCharge, decreaseBalance_validators lowered] using
              preKeyCharge_decrease candidate lowered i⟩) _
      (fun _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩)
      (fun _ _ _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩) _ _
      (fun _ electra count => ⟨CapStepR.data rfl, fun _ held => held.drop electra count, rfl,
        fun _ _ => Nat.le_refl _⟩)
      applied
    all_goals exact fun _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
  -- From Gloas a parent without a payload leaves the state; otherwise the expected ones apply.
  have kept : R s t := by
    unfold processWithdrawals at ok
    split at ok
    · split at ok
      · obtain ⟨expected, _, applied⟩ := bind_ok_iff.mp ok
        exact applies (liftAccessor_ok.mp applied)
      · cases ok
        exact ⟨CapStepR.refl s, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩
    · simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at ok
      obtain ⟨expected, _, _, _, applied⟩ := ok
      exact applies applied
  exact ⟨kept.1, kept.2.1, fun activation exits partials before capped held =>
    held.withdrawals_of_provenance activation exits partials kept.2.2.1 before
      (capped_of_lt_izar early capped) ok,
    kept.2.2.1, kept.2.2.2, fun activation exits partials capped held =>
      held.withdrawals activation exits partials kept.2.2.1
        (capped_of_lt_izar early capped) ok⟩

private theorem CapStep.execution
    -- The states `s` and `t`, the engine and the block body are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    -- The fork `f` is before Izar.
    (early : f < .izar)
    -- The fork `f` is Bellatrix or later.
    {bellatrix : .bellatrix ≤ f}
    -- The execution part of the block takes `s` to `t`.
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Assume ordered activation, exit and withdrawable epochs, and assigned queued partials.
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The registry stays.
      t.validators.data = s.validators.data ∧
      -- The slot stays.
      t.slot = s.slot ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered epochs, queued partials of keys activated by now, and capped balances.
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s → EffectiveBalancesCapped s →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    b.slot = a.slot ∧
    (ActivationExitOrder a → ExitsOrdered a → AssignedPartials a →
      getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (ActivationExitOrder a → ExitsOrdered a → PartialsAt True a →
      EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, rfl, rfl, (fun _ _ _ _ _ => id),
      (fun _ _ => Nat.le_refl _), fun _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, ?_,
      (fun candidate i => (two.2.2.2.2.2.1 candidate i).trans
        (one.2.2.2.2.2.1 candidate i)), ?_⟩
    · intro activation exits partials before capped held
      apply two.2.2.2.2.1
      · simpa only [ActivationExitOrder, one.2.2.1] using activation
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact (one.2.1 False partials.at).old
      · simpa only [getCurrentEpoch, one.2.2.2.1] using before
      · exact one.1.capped (stored_of_lt_izar early) capped
      · exact one.2.2.2.2.1 activation exits partials before capped held
    · intro activation exits partials capped held
      apply two.2.2.2.2.2.2
      · simpa only [ActivationExitOrder, one.2.2.1] using activation
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact one.2.1 True partials
      · exact one.1.capped (stored_of_lt_izar early) capped
      · exact one.2.2.2.2.2.2 activation exits partials capped held
  have whole : R s t := by
    apply processBlockExecution_of_writes R (refl _) (fun one two => trans one two)
      (fun withdrawn => by
        obtain ⟨step, partials, funded, same, charge, scheduled⟩ :=
          CapStep.withdrawals early withdrawn
        exact ⟨step, partials, same, (frame_processWithdrawals withdrawn).slot, funded,
          charge, scheduled⟩)
      (fun _ _ => ⟨CapStepR.data rfl, fun _ => id, rfl, rfl, (fun _ _ _ _ _ held =>
        held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
        (fun _ _ => Nat.le_refl _),
        fun _ _ _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.2.2.1, whole.2.2.1, whole.2.2.2.1,
    whole.2.2.2.2.2⟩

/-- From Gloas, the payload of the parent keeps the caps, the queues and the reserves.

At Izar a late registration sets the balance of a validator to 0.

So there the payload keeps no reserve of an unassigned or scheduled key by itself. -/
private theorem CapStepR.parentPayload
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Gloas or later, and `body` is a block body.
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The payload of the parent takes `s` to `t`.
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Before Izar, it keeps the funding and threshold of unassigned keys.
      (f < .pq → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Izar, it keeps the activation reserve of each key scheduled after this epoch.
      (f < .pq → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (f < .pq → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (f < .pq → ScheduledFree a → ScheduledFree b)
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => id, fun _ => id, fun _ _ => Nat.le_refl _, fun _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, fun early => two.2.1 early ∘ one.2.1 early,
      fun c => two.2.2.1 c ∘ one.2.2.1 c,
      fun candidate i => (two.2.2.2.1 candidate i).trans (one.2.2.2.1 candidate i),
      fun early => two.2.2.2.2 early ∘ one.2.2.2.2 early⟩
  -- A request of the operations before Gloas keeps the reserves at every fork.
  have always {a b : BeaconState preset f} (kept : CapStepR config a b ∧
      (UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
      (∀ c, PartialsAt c a → PartialsAt c b) ∧
      (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
      (ScheduledFree a → ScheduledFree b)) : R a b :=
    ⟨kept.1, fun _ => kept.2.1, kept.2.2.1, kept.2.2.2.1, fun _ => kept.2.2.2.2⟩
  -- A step that writes no validator, balance or queue of the validators keeps everything.
  have plain {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (balances : b.balances = a.balances) (slot : b.slot = a.slot)
      (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals) : R a b :=
    have data := congrArg (·.data) validators
    have forward : getCurrentEpoch a ≤ getCurrentEpoch b := by
      rw [getCurrentEpoch, getCurrentEpoch, slot]
      exact UInt64.le_refl _
    ⟨CapStepR.data data slot cache
      (fun fwd _ held => held.transfer (.of_data data) fwd (fun _ _ member => queue ▸ member)),
      fun _ held => held.transfer data
        (fun _ _ amount _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      fun _ held => held.transfer (.of_data data) forward (fun _ _ member => partials ▸ member),
      fun candidate i => Nat.le_of_eq (by simp only [preKeyCharge, validators, balances]),
      fun _ held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data (congrArg (·.data) balances)⟩
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact refl _
  · have settled := settleParentPayment_eq settledOk
    -- A late registration keeps the registry and lowers one balance, so no charge grows.
    have registrations := processParentPqRegistrations_of R refl trans
      (fun _ _ _ => plain rfl rfl rfl rfl rfl rfl)
      (fun {pq a b _} run => by
        have data := congrArg (·.data) run.validators_eq
        obtain ⟨index, inside, _, after, -⟩ := run.after_eq
        have low (i : Nat) : ((b.balances.data[i]?.map UInt64.toNat).getD 0) ≤
            ((a.balances.data[i]?.map UInt64.toNat).getD 0) + 0 := by
          by_cases same : index = i
          · subst same
            simp [after, BeaconState.putBalance, inside]
          · simp [after, BeaconState.putBalance, same]
        exact ⟨by rw [after]; exact CapStepR.data rfl,
          fun early => absurd pq (Nat.not_le_of_lt early),
          by rw [after]; exact fun _ => id,
          fun candidate => preKeyCharge_balance candidate data (fun _ => 0) low,
          fun early => absurd pq (Nat.not_le_of_lt early)⟩) registeredOk
    exact trans (plain (by rw [settled]) (by rw [settled]) (by rw [settled]) (by rw [settled])
        (by rw [settled]) (by rw [settled])) <|
      -- The requests run through the steps that the operations ran before Gloas.
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => always (CapStep.depositRequest ok))
        depositsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => always (CapStepR.withdrawalRequest ok))
        withdrawalsOk) <|
      trans (foldlM_ok_rel R refl trans
        (fun _ _ _ ok => always (CapStepR.consolidationRequest caps ok)) consolidationsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) buildersOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
        exact plain rfl rfl rfl rfl rfl rfl) exitsOk) <|
      trans registrations (plain rfl rfl rfl rfl rfl rfl)

private theorem CapStepR.block
    -- Two states, an execution engine and a block.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Before Izar, it keeps the queued partials assigned, and reached when `c` holds.
      (f < .izar → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, assume ordered epochs of each validator, and assigned queued partials.
      (f < .izar → ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- From Electra until Izar, assume lookahead proposers with assigned activation epochs.
      (.pectra ≤ f → f < .izar → AssignedProposers s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then no charge grows.
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Izar, assume ordered epochs, and queued partials of keys activated by now.
      (f < .izar → ActivationExitOrder s → ExitsOrdered s → PartialsAt True s →
        -- Assume capped effective balances, balances that match the registry, and distinct keys.
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              -- That activation epoch is at most the next epoch.
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s → ScheduledFree t) := by
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (slot : b.slot = a.slot) (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := CapStepR.data (congrArg (·.data) validators) slot cache
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
          (fun _ _ member => queue ▸ member))
  have framed {a b : BeaconState preset f} (frame : BlockFrame a b)
      (validators : b.validators = a.validators)
      (cache : f < .izar → b.proposerLookahead = a.proposerLookahead)
      (queue : f < .izar → b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := by
    have data := congrArg (·.data) validators
    refine {
      capped := fun _ held v member => held v (data ▸ member)
      stored := fun _ stored izar v member => stored izar v (data ▸ member)
      monotone := fun _ v found => ⟨v, data ▸ found, UInt64.le_refl _⟩
      forward := by rw [getCurrentEpoch, getCurrentEpoch, frame.slot]; exact UInt64.le_refl _
      forks := Nat.le_refl _
      proposers := fun early held =>
        held.transfer (.of_data (congrArg (·.data) validators))
          fun late => ⟨late, congrFun (cache early) late⟩
      targetsAt := fun early _ held => held.transfer (.of_data (congrArg (·.data) validators))
        (by rw [getCurrentEpoch, getCurrentEpoch, frame.slot]; exact UInt64.le_refl _)
        (fun _ _ member => queue early ▸ member)
      capRises := fun _ _ _ v found => ⟨v, data ▸ found, UInt64.le_refl _⟩
      retired := by
        intro _ i v w before after _ flag _
        rw [data, before, Option.some.injEq] at after
        subst w
        exact ⟨flag, rfl, rfl⟩
      withdrawal := ?_
      appended := by
        intro _ j w outside found _
        rw [data] at found
        have inside := (Array.getElem?_eq_some_iff.mp found).1
        omega
      frozen := by
        intro i v w before after _
        rw [data, before, Option.some.injEq] at after
        subst w
        exact ⟨.inl rfl, id⟩
      unqueued := by
        intro i v w before after assigned
        rw [data, before, Option.some.injEq] at after
        subst w
        exact assigned }
    intro i v w before after
    rw [data, before, Option.some.injEq] at after
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  -- From Gloas the payload of the parent may change the registry before the header.
  --
  -- So the relation keeps the order of activations and exits and the lifecycle of each validator.
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (f < .izar → b.slot = a.slot ∧
      (∀ c, PartialsAt c a → PartialsAt c b) ∧
      b.currentSyncCommittee = a.currentSyncCommittee ∧ BlockFrame a b ∧ RegistryLifecycle a b ∧
      (ActivationExitOrder a → ActivationExitOrder b) ∧
      (ActivationExitOrder a → ExitsOrdered a → AssignedPartials a →
        getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
        UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
      (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
      (ActivationExitOrder a → ExitsOrdered a → PartialsAt True a →
        EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b))
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => ⟨rfl, fun _ => id, rfl, BlockFrame.refl a, .refl a, id,
      (fun _ _ _ _ _ => id), (fun _ _ => Nat.le_refl _), fun _ _ _ _ => id⟩⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, fun early => ?_⟩
    obtain ⟨slot, partials, committee, frame, life, order, funded, charge, scheduled⟩ :=
      one.2 early
    obtain ⟨slot', partials', committee', frame', life', order', funded', charge', scheduled'⟩ :=
      two.2 early
    refine ⟨slot'.trans slot, fun c => partials' c ∘ partials c,
      committee'.trans committee, frame.trans frame', life.trans life', order' ∘ order, ?_,
      fun candidate i => (charge' candidate i).trans (charge candidate i), ?_⟩
    · intro activation exits queue before capped held
      exact funded' (order activation) (frame.exitsOrdered exits) (partials False queue.at).old
        (by simpa only [getCurrentEpoch, slot] using before)
        (one.1.capped (stored_of_lt_izar early) capped)
        (funded activation exits queue before capped held)
    · intro activation exits queue capped held
      exact scheduled' (order activation) (frame.exitsOrdered exits) (partials True queue)
        (one.1.capped (stored_of_lt_izar early) capped)
        (scheduled activation exits queue capped held)
  have plain {a b : BeaconState preset f} (step : CapStepR config a b) (frame : BlockFrame a b)
      (registry : b.validators = a.validators) (slot : b.slot = a.slot)
      (balances : b.balances = a.balances)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals)
      (committee : b.currentSyncCommittee = a.currentSyncCommittee := by rfl) : R a b :=
    have data := congrArg (·.data) registry
    ⟨step, fun _ => ⟨slot,
      fun _ held => held.transfer (.of_data data) step.forward
        (fun _ _ member => partials ▸ member),
      committee, frame, .of_data data, fun held v member => held v (data ▸ member),
      fun _ _ _ _ _ held => held.transfer data
        (fun _ _ amount _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      (fun candidate i => Nat.le_of_eq (by simp only [preKeyCharge, registry, balances])),
      fun _ _ _ _ held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) data
        (congrArg (·.data) balances)⟩⟩
  have inputLaws : BlockInputLaws config checks R := {
    refl := refl
    trans := fun one two => trans one two
    parentPayload := fun paid => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.parentPayload caps paid
      exact ⟨step, fun early => ⟨(frame_processParentExecutionPayload paid).slot, partials,
        funext fun altair => processParentExecutionPayload_currentSyncCommittee altair paid,
        frame_processParentExecutionPayload paid,
        registryLifecycle_processParentExecutionPayload_atFork paid,
        fun held => ActivationExitOrder.processParentExecutionPayload
          early held paid,
        fun _ _ _ _ _ => funded (Nat.lt_trans early (by decide)), charge,
        fun _ _ _ _ => scheduled (Nat.lt_trans early (by decide))⟩⟩
    header := fun headed => by
      have frame := frame_processBlockHeader headed
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl
    execution := fun executed => by
      by_cases early : f < .izar
      · obtain ⟨step, partials, funded, registry, slot, charge, scheduled⟩ :=
          CapStep.execution early executed
        exact ⟨step, fun _ => ⟨slot, partials,
          funext fun altair => processBlockExecution_currentSyncCommittee altair executed,
          frame_processBlockExecution executed, .of_data registry,
          fun held v member => held v (registry ▸ member), funded, charge, scheduled⟩⟩
      · exact ⟨framed (frame_processBlockExecution executed)
          (processBlockExecution_validators executed)
          (fun before => (early before).elim) (fun before => (early before).elim),
          fun before => (early before).elim⟩
    randao := fun revealed => by
      have frame := frame_processRandao revealed
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl
    eth1 := fun voted => by
      have frame := frame_processEth1Data voted
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest] at frame ⊢
      exact plain (same rfl rfl rfl rfl) frame rfl rfl rfl rfl }
  let P := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (.pectra ≤ f → f < .izar → AssignedProposers a → BalancesMatch a →
      ∀ candidate i,
        preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b) ∧
    RegistryLifecycle a b
  have reflP (a) : P a a :=
    ⟨CapStepR.refl a, fun _ => id, id, fun _ => id,
      (fun _ _ _ _ _ _ => Nat.le_refl _), (by intro _; exact id), .refl _⟩
  have transP {a b c} (one : P a b) (two : P b c) : P a c :=
    ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
      two.2.2.1 ∘ one.2.2.1,
      (fun matched => two.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.1 matched),
      (fun electra early proposers matched candidate i =>
        (two.2.2.2.2.1 electra early (one.1.proposers early proposers)
          (one.2.2.1 matched) candidate i).trans
          (one.2.2.2.2.1 electra early proposers matched candidate i)),
      (fun matched => two.2.2.2.2.2.1 (one.2.2.1 matched) ∘ one.2.2.2.2.2.1 matched),
      one.2.2.2.2.2.2.trans two.2.2.2.2.2.2⟩
  have operationLaws : BlockOperationLaws config checks P := {
    refl := reflP
    trans := fun one two => transP one two
    proposerSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
      exact ⟨step, partials, (frame_processProposerSlashing ok).balancesMatch,
        fun _ => funded, fun _ early proposers _ => charge early proposers,
        fun _ => scheduled, registryLifecycle_processProposerSlashing ok⟩
    attesterSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
      exact ⟨step, partials, (frame_processAttesterSlashing ok).balancesMatch,
        fun _ => funded, fun _ early proposers _ => charge early proposers,
        fun _ => scheduled, registryLifecycle_processAttesterSlashing ok⟩
    attestation := fun attested => ⟨same (processAttestation_registry attested).1
      (frame_processAttestation attested).slot (processAttestation_proposerLookahead attested)
      (by
        by_cases electra : .pectra ≤ f
        · exact SamePendingQueue.attestation electra attested
        · funext witness; exact (electra witness).elim),
      fun _ held => held.attestation attested,
      (frame_processAttestation attested).balancesMatch,
      (fun _ held => held.attestation attested),
      (fun electra _ proposers matched candidate i => Nat.le_of_eq
        (preKeyCharge_attestation (Nat.le_trans (by decide) electra)
          candidate matched proposers attested i)),
      (fun _ held => held.attestation attested),
      registryLifecycle_processAttestation attested⟩
    deposit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
      exact ⟨step, partials, (frame_processDeposit ok).balancesMatch, funded,
        fun electra _ _ matched => charge electra matched, scheduled,
        registryLifecycle_processDeposit ok⟩
    initiateValidatorExit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
      exact ⟨step, partials, (frame_initiateValidatorExit ok).balancesMatch,
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_initiateValidatorExit ok⟩
    setValidatorAt := by
      intro _ _ _ _ _ _ found set bls written
      subst written
      obtain ⟨step, funded, partials, charge, scheduled⟩ :=
        CapStepR.setEth1WithdrawalCredentials found set bls
      exact ⟨step, partials, balancesMatch_of_sameSizes (sameSizes_setValidatorAt set),
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩⟩
    executionRequests := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStep.requests caps ok
      exact ⟨step, partials, (frame_processExecutionRequests ok).balancesMatch,
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_processExecutionRequests ok⟩ }
  let S := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b)
  obtain ⟨input, last, started, operated, synced, head, operations, tail⟩ :=
    processBlock_parts_of R P S (fun step => inputLaws.walk step)
      (fun ok => operationLaws.processOperations ok) (fun a => ⟨CapStepR.refl a, fun _ => id⟩)
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact ⟨same rfl rfl rfl rfl, fun _ => id⟩) ok
  obtain ⟨headStep, head⟩ := head
  -- Each validator before the block keeps its key and any assigned activation at the input.
  have carried (early : f < .izar) : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, input.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) := by
    intro i v found
    obtain ⟨-, -, -, headFrame, headLife, -⟩ := head early
    obtain ⟨w, read, life⟩ := headLife.validators i v found
    obtain ⟨suffix, eq⟩ := headFrame.pubkeysPrefix
    have entry : (validatorKeys input)[i]? = (validatorKeys s)[i]? := by
      rw [← eq, List.getElem?_append_left]
      simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨w, read, ?_, life.activationEpoch⟩
    simpa [validatorKeys, List.getElem?_map, found, read] using entry
  have toInput (assigned : ∀ altair : .altair ≤ f ∧ f < .izar,
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) (altair : .altair ≤ f ∧ f < .izar) :
      ∀ key ∈ (input.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), input.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro key member
    obtain ⟨-, -, committee, -⟩ := head altair.2
    rw [committee] at member
    obtain ⟨i, v, found, keyed, active⟩ := assigned altair key member
    obtain ⟨w, read, pubkey, kept⟩ := carried altair.2 i v found
    exact ⟨i, w, read, pubkey.trans keyed, by rw [kept active]; exact active⟩
  refine ⟨headStep.trans (operations.1.trans tail.1), fun early c =>
    tail.2 c ∘ operations.2.1 c ∘ (head early).2.1 c, ?_, ?_, ?_⟩
  rotate_left
  · intro electra early proposers matched unique assigned
    have beforePq : f < .pq := Nat.lt_trans early (by decide)
    obtain ⟨-, -, -, -, -, -, -, charge, -⟩ := head early
    have inputMatched := (frame_operationsInput started).balancesMatch matched
    have operatedCharge := operations.2.2.2.2.1 electra early
      (headStep.proposers early proposers) inputMatched
    intro candidate i
    apply Nat.le_trans ?_ ((operatedCharge candidate i).trans (charge candidate i))
    split at synced
    · apply Nat.le_of_eq (preKeyCharge_sync candidate
        (operations.2.2.1 inputMatched) ?_
        (operations.1.proposers early (headStep.proposers early proposers)) synced i)
      exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
        ((frame_processOperations operated).pubkeysDistinct beforePq
          ((frame_operationsInput started).pubkeysDistinct beforePq unique))
        (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
    · cases synced; exact Nat.le_refl _
  · intro early activation exits partials capped matched unique bounded held
    have beforePq : f < .pq := Nat.lt_trans early (by decide)
    obtain ⟨slot, -, committee, -, -, -, -, -, scheduled⟩ := head early
    have inputHeld := scheduled activation exits partials capped held
    have lastHeld := operations.2.2.2.2.2.1
      ((frame_operationsInput started).balancesMatch matched) inputHeld
    have lastSlot : last.slot = s.slot := (frame_processOperations operated).slot.trans slot
    have lastBounded (altair : .altair ≤ f ∧ f < .izar) :
        ∀ key ∈ (last.currentSyncCommittee altair).value.pubkeys.toList,
          ∃ (i : Nat) (v : Validator), last.validators.data[i]? = some v ∧ v.pubkey = key ∧
            v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
            v.activationEpoch.toNat ≤ (getCurrentEpoch last).toNat + 1 := by
      intro key member
      rw [processOperations_currentSyncCommittee altair operated, committee] at member
      obtain ⟨i, v, found, keyed, assigned, bound⟩ := bounded altair key member
      obtain ⟨u, inputFound, inputKey, inputKept⟩ := carried early i v found
      obtain ⟨w, read, life⟩ := operations.2.2.2.2.2.2.validators i u inputFound
      have keys := (frame_processOperations operated).pubkeysPrefix
      have pubkey : w.pubkey = u.pubkey := by
        obtain ⟨suffix, eq⟩ := keys
        have entry : (validatorKeys last)[i]? = (validatorKeys input)[i]? := by
          rw [← eq, List.getElem?_append_left]
          simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp inputFound).1
        simpa [validatorKeys, List.getElem?_map, inputFound, read] using entry
      have activation : u.activationEpoch = v.activationEpoch := inputKept assigned
      have inputAssigned : u.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        rw [activation]; exact assigned
      refine ⟨i, w, read, pubkey.trans (inputKey.trans keyed),
        by rw [life.activationEpoch inputAssigned, activation]; exact assigned, ?_⟩
      simpa only [life.activationEpoch inputAssigned, activation, getCurrentEpoch, lastSlot]
        using bound
    split at synced
    · exact lastHeld.sync
        ((frame_processOperations operated).pubkeysDistinct beforePq
          ((frame_operationsInput started).pubkeysDistinct beforePq unique)) (lastBounded _) synced
    · cases synced; exact lastHeld
  intro early activation exits partials finite capped matched unique assigned held
  have beforePq : f < .pq := Nat.lt_trans early (by decide)
  obtain ⟨-, -, -, -, -, -, funded, -, -⟩ := head early
  have inputFunded := funded activation exits partials finite capped held
  have lastFunded := operations.2.2.2.1 (frame_operationsInput started |>.balancesMatch matched)
    inputFunded
  split at synced
  · exact lastFunded.sync_of_provenance
      ((frame_processOperations operated).pubkeysDistinct beforePq
        ((frame_operationsInput started).pubkeysDistinct beforePq unique))
      (processOperations_syncCommittee_activation_assigned _ (toInput assigned _) operated)
      synced
  · cases synced
    exact lastFunded

/-- What a step of the pending deposits stage keeps, in a form that composes.

No balance falls, so the growth of the balances adds up along the stage. -/
private def PendingKept (config : Config) {f : Fork} (a b : BeaconState preset f) : Prop :=
  CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → ∀ (candidate : Nat → Bool) j,
      ((a.balances.data[j]?.map UInt64.toNat).getD 0) ≤
          ((b.balances.data[j]?.map UInt64.toNat).getD 0) ∧
        preKeyCharge candidate b j ≤ preKeyCharge candidate a j +
          (((b.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((a.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b)

private theorem PendingKept.refl {f : Fork} (a : BeaconState preset f) : PendingKept config a a :=
  ⟨CapStepR.refl a, id, fun _ => id, fun _ => id, fun _ _ _ => ⟨Nat.le_refl _, by simp⟩,
    fun _ => id⟩

private theorem PendingKept.trans {f : Fork} {a b c : BeaconState preset f}
    (one : PendingKept config a b) (two : PendingKept config b c) : PendingKept config a c := by
  refine ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
    (fun matched held => two.2.2.1 (one.2.1 matched) (one.2.2.1 matched held)),
    fun c => two.2.2.2.1 c ∘ one.2.2.2.1 c, ?_,
    fun matched held => two.2.2.2.2.2 (one.2.1 matched) (one.2.2.2.2.2 matched held)⟩
  intro matched candidate j
  obtain ⟨first, paid⟩ := one.2.2.2.2.1 matched candidate j
  obtain ⟨second, paid'⟩ := two.2.2.2.2.1 (one.2.1 matched) candidate j
  exact ⟨first.trans second, by omega⟩

/-- The write of the queue and of the churn left keeps every fact. -/
private theorem PendingKept.queues {f : Fork} (a : BeaconState preset f) (pending carried) :
    PendingKept config a
      { a with pendingDeposits := pending, depositBalanceToConsume := carried } := by
  refine ⟨CapStepR.data rfl, id, ?_, fun _ => id,
    fun _ _ _ => ⟨Nat.le_refl _, by simp [preKeyCharge]⟩, ?_⟩
  · exact fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)
  · exact fun _ held => held.transfer (UInt64.le_refl _) rfl
      (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)

private theorem PendingKept.facts {f : Fork} {s t : BeaconState preset f}
    -- The step from `s` to `t` keeps the facts of the pending-deposits stage.
    (kept : PendingKept config s t) :
    -- It is a cap step.
    CapStepR config s t ∧
      -- With one balance per validator, unassigned validators keep their funding and eligibility.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The queued partial withdrawals stay assigned, and reached when they were.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- With one balance per validator, a charge rises by at most the rise of its balance.
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      -- With one balance per validator, a scheduled key keeps its activation reserve.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) :=
  ⟨kept.1, kept.2.2.1, kept.2.2.2.1,
    fun matched candidate j => (kept.2.2.2.2.1 matched candidate j).2, kept.2.2.2.2.2⟩

private theorem CapStep.pending
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later.
    {electra : .pectra ≤ f}
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- If the balances match the registry, each charge grows by at most the growth of its balance.
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      -- If the balances match the registry, it keeps the reserve of each scheduled key.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) :=
  (processPendingDeposits_of (PendingKept config) PendingKept.refl (fun one two => one.trans two)
    (fun credited => ⟨(CapStep.deposit credited).1,
      (applyPendingDeposit_kept credited).1, (CapStep.deposit credited).2.1,
      (CapStep.deposit (config := config) credited).2.2.1,
      fun matched candidate => preKeyCharge_deposit_growth candidate matched credited,
      (CapStep.deposit (config := config) credited).2.2.2⟩)
    PendingKept.queues ok).facts

/-- Rounding an effective balance cannot raise the capped Pre potential. -/
private theorem pre_effective_le {largest balance effective result : Gwei}
    (ok : updatedEffectiveBalance preset largest balance effective = .ok result) :
    max result.toNat (min balance.toNat largest.toNat) ≤
      max effective.toNat (min balance.toNat largest.toNat) := by
  rcases updatedEffectiveBalance_cases ok with rfl | rfl
  · exact Nat.le_refl _
  · have remainder : balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ balance :=
      Base.Uint64.mod_le _ _
    have rounded := UInt64.le_iff_toNat_le.mp (UInt64.sub_le remainder)
    simp only [UInt64.toNat_min]
    omega

private theorem preKeyCharge_effective {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : Nat} {v : Validator} {balance result : Gwei}
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance) {cap : Gwei}
    (capOf : cap = v.effectiveBalance ∨ cap = maxEffectiveBalanceAtFork preset f v)
    (updated : updatedEffectiveBalance preset cap balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j
  by_cases equal : j = i
  · subst j
    have atIndex := getValidatorAt_eq_ok_iff.mp found
    have atBalance := getBalanceAt_eq_ok_iff.mp read
    simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, ↓reduceIte, Option.map_some, Option.getD_some, atIndex, atBalance]
    by_cases chosen : candidate i = true
    · simp only [chosen, ↓reduceIte]
      split
      · have bound := pre_effective_le updated
        rcases capOf with rfl | rfl
        · have low : min balance.toNat v.effectiveBalance.toNat ≤ v.effectiveBalance.toNat :=
            Nat.min_le_right _ _
          -- The cap of the credentials does not read the effective balance.
          have same : maxEffectiveBalanceAtFork preset f { v with effectiveBalance := result } =
              maxEffectiveBalanceAtFork preset f v := rfl
          rw [same]
          omega
        · exact bound
      · exact Nat.le_refl _
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem CapStep.effective
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The effective balance updates take `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is a multiple of `EFFECTIVE_BALANCE_INCREMENT`.
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- No charge grows.
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Assume again an aligned `MAX_EFFECTIVE_BALANCE` that is at most every cap.
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v) →
        -- The keys scheduled after the next epoch of `s` keep their activation reserve.
        ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  have result := processEffectiveBalanceUpdates_induction (fun t => CapStepR config s t ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v) →
      UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
    (∀ c, PartialsAt c s → PartialsAt c t) ∧
    (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
    t.slot = s.slot ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset f v) →
      ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
        ScheduledFree t ((getCurrentEpoch s).toNat + 1))) ?_
    ⟨CapStepR.refl s, fun _ _ => id, fun _ => id, fun _ _ => Nat.le_refl _, rfl, fun _ _ => id⟩ ok
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.2⟩
  next =>
  intro middle i final previous ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, balance, read, next, changed, set⟩ := ok
  -- The cap is that of the credentials, at every fork.
  have capOf : maxEffectiveBalanceAtFork preset f v = v.effectiveBalance ∨
      maxEffectiveBalanceAtFork preset f v = maxEffectiveBalanceAtFork preset f v :=
    .inr rfl
  refine ⟨?_, ?_, (fun c held => (previous.2.2.1 c held).transfer
    (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)),
    fun candidate j => (preKeyCharge_effective candidate found read capOf changed set j).trans
      (previous.2.2.2.1 candidate j), ?_, ?_⟩
  · refine previous.1.trans (CapStep.setValidatorAt found ?_ ?_ set)
    · intro _; exact UInt64.le_refl _
    · intro storedV bound
      have potential := pre_effective_le changed
      have capped := UInt64.le_iff_toNat_le.mp bound
      -- The update keeps the credentials, so the bound is that of `v`.
      rw [capBoundAt_congr (w := { v with effectiveBalance := next }) (v := v) rfl rfl]
      apply UInt64.le_iff_toNat_le.mpr
      change next.toNat ≤ _
      rcases capOf with same | same <;> rw [same] at potential
      · have low : min balance.toNat v.effectiveBalance.toNat ≤ v.effectiveBalance.toNat :=
          Nat.min_le_right _ _
        omega
      · have low : min balance.toNat (maxEffectiveBalanceAtFork preset f v).toNat ≤
            (maxEffectiveBalanceAtFork preset f v).toNat := Nat.min_le_right _ _
        have within := UInt64.le_iff_toNat_le.mp
          (maxEffectiveBalanceAtFork_le_capBoundAt (preset := preset) (fork := f) storedV)
        omega
  · intro aligned caps held
    exact (previous.2.1 aligned caps held).effective aligned (fun v _ => caps v)
      found read capOf changed set
  · obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact previous.2.2.2.2.1
  · intro aligned caps held
    have input : ScheduledFree middle ((getCurrentEpoch middle).toNat + 1) := by
      simpa only [getCurrentEpoch, previous.2.2.2.2.1] using
        previous.2.2.2.2.2 aligned caps held
    have output := input.effective aligned (fun v _ => caps v) found read capOf changed set
    simpa only [getCurrentEpoch, previous.2.2.2.2.1] using output

private theorem epoch_stageSchedule_step
    -- The state `s` at the start of the epoch processing, and a stage `k` from `a` to `b`.
    {f : Fork} {s a b : BeaconState preset f}
    {k : EpochStage} {rest : List EpochStage}
    -- The stage `k` takes `a` to `b`.
    (edge : EpochStage.Edge config checks k a b)
    -- If the justification stage is still ahead, all stages are ahead and `a` is `s`.
    (first : EpochStage.justification ∈ k :: rest →
      k :: rest = EpochStage.epochStages ∧ a = s) :
    -- If the justification stage is still ahead after `k`, all stages are ahead and `b` is `s`.
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ b = s) ∧
      -- Assume the invariant of `s`, and a finalized epoch of `a` at most the current epoch of `s`.
      (Invariant s → a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s →
        -- Then the finalized epoch of `b` is at most that epoch too.
        b.finalizedCheckpoint.epoch ≤ getCurrentEpoch s) := by
  constructor
  · intro remains
    have stageSchedule := (first (List.mem_cons_of_mem k remains)).1
    simp only [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, List.cons_append, List.nil_append, List.cons.injEq] at stageSchedule
    obtain ⟨rfl, rfl⟩ := stageSchedule
    simp at remains
  · intro valid checkpoint
    by_cases justification : k = .justification
    · subst k
      have same := (first List.mem_cons_self).2
      subst a
      have result :=
        processJustificationAndFinalization_invariant valid.ordered valid.settled edge
      exact UInt64.le_trans result.1.1 (UInt64.le_trans result.1.2 result.2.2.1)
    · simpa only [(EpochStage.Edge.frame edge justification).finalized] using checkpoint

private theorem preKeyCharge_epochEdge
    -- The states `a` and `b` are of the fork `f`, and `k` is a stage of the epoch processing.
    {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    -- The stage `k` takes `a` to `b`.
    (edge : EpochStage.Edge config checks k a b)
    -- The stage `k` is not the stage of the pending deposits.
    (other : k ≠ .pendingDeposits)
    -- The fork `f` is Electra or later.
    (early : f < .pq) (electra : .pectra ≤ f)
    -- The registry of `a` holds at most `2^64` validators.
    (indexable : a.RegistryIndexable)
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The unassigned validators of `a` keep their funding and threshold, and none is slashed.
    (held : UnassignedEligibleBalance a)
    -- From Electra, both ends of each queued consolidation of `a` have assigned activation epochs.
    (targets : AssignedTargets a)
    -- The finalized epoch of `a` is below `FAR_FUTURE_EPOCH`.
    (finite : a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool) :
    -- No charge grows.
    ∀ i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i := by
  cases k
  case registry =>
    exact (CapStepR.registry edge).2.2.2.1 electra early activation held finite candidate
  case effectiveBalances => exact (CapStep.effective (config := config) edge).2.2.2.1 candidate
  case rewards =>
    exact fun i => Nat.le_of_eq (preKeyCharge_rewardsAltair candidate early
      (Nat.le_trans (by decide) electra) indexable held edge i)
  case slashings => exact preKeyCharge_slashings candidate edge
  case pendingDeposits => exact (other rfl).elim
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact preKeyCharge_consolidations candidate targets edge
  all_goals
    obtain ⟨validators, balances, _⟩ :=
      edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact fun i => Nat.le_of_eq
      (preKeyCharge_same candidate (congrArg (·.data) validators) balances i)


/-- The pending deposit stage, from Electra.

At Izar each deposit adds a validator, which has no activation epoch. -/
private theorem CapStep.pendingAtFork {f : Fork} {s t : BeaconState preset f}
    -- The pending-deposits stage of the fork takes `s` to `t`.
    {electra : .pectra ≤ f} (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    -- It is a cap step.
    CapStepR config s t ∧
      -- With one balance per validator, unassigned validators keep their funding and eligibility.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The queued partial withdrawals stay assigned, and reached when they were.
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- With one balance per validator, a charge rises by at most the rise of its balance.
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      -- With one balance per validator, a scheduled key keeps its activation reserve.
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  unfold processPendingDepositsAtFork at ok
  split at ok
  · exact (processPendingDepositsIzar_of (PendingKept config) PendingKept.refl
      (fun one two => one.trans two)
      (fun added => ⟨(CapStep.add added).1, balancesMatch_addValidatorToRegistry added,
        (CapStep.add (config := config) added).2.1, (CapStep.add (config := config) added).2.2,
        fun matched candidate => preKeyCharge_add_growth candidate matched added,
        fun matched held => held.add matched added⟩)
      PendingKept.queues ok).facts
  · exact CapStep.pending ok

/-- From PQ, the pending consolidations keep each validator within its largest effective balance.

The pass moves only balances.

The queue keeps a part of its consolidations. -/
private theorem CapStepR.pendingConsolidationsPq {f : Fork} {a b : BeaconState preset f}
    (pq : .pq ≤ f) (edge : EpochStage.Edge config checks .pendingConsolidations a b)
    (targets : getCurrentEpoch a ≤ getCurrentEpoch b → ∀ c, TargetsAt c a → TargetsAt c b) :
    CapStepR config a b := by
  have electra : .pectra ≤ f := Nat.le_trans (by decide) pq
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
  split at edge
  · cases edge
  split at edge
  · cases edge
  rename_i result passed
  cases edge
  -- Each step of the pass keeps the bound and the queue.
  obtain ⟨-, pass, queue⟩ := passPendingConsolidations_of
    (fun s t => CapStepR config s t ∧ t.pendingConsolidations = s.pendingConsolidations)
    (fun s => ⟨CapStepR.refl s, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
    (fun _ => True)
    (fun _ _ _ lowered raised => ⟨(CapStep.decrease lowered).trans (CapStep.increase raised), by
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      rfl⟩) (fun _ _ => trivial) passed
  -- The queue keeps a part of the consolidations that the pass read from.
  have last : CapStep config result.1 { result.1 with pendingConsolidations := fun _ =>
      ⟨(a.pendingConsolidations electra).data.extract result.2,
        Serialization.Ssz.withinBound_of_le (by simp only [Array.size_extract]; omega)
          (a.pendingConsolidations electra).bound⟩ } := by
    refine CapStep.data rfl rfl rfl fun held electra' entry member index named => ?_
    have inside : entry ∈ (result.1.pendingConsolidations electra').data.toList := by
      rw [queue]
      simp only [Array.toList_extract, List.extract_eq_take_drop] at member
      exact List.mem_of_mem_drop (List.mem_of_mem_take member)
    exact held electra' entry inside index named
  exact { pass.toCapStep.trans last with
    targetsAt := fun _ => targets (pass.toCapStep.trans last).forward
    capRises := pass.capRises }

/-- Each epoch stage keeps caps and the indexed assignment provenance. -/
private theorem CapStep.epochEdge {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) :
    CapStepR config a b ∧ (f < .pq → ∀ c, PartialsAt c a → PartialsAt c b) := by
  cases k
  case registry => exact ⟨(CapStepR.registry edge).1, (CapStepR.registry edge).2.2.1⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact ⟨(CapStep.pendingAtFork edge).1, fun _ => (CapStep.pendingAtFork edge).2.2.1⟩
    · exact edge ▸ ⟨CapStepR.refl _, fun _ _ => id⟩
  case effectiveBalances =>
    exact ⟨(CapStep.effective edge).1, fun _ => (CapStep.effective (config := config) edge).2.2.1⟩
  case rewards =>
    have step : CapStepR config a b :=
      CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))
      (by simp only [EpochStage.Edge] at edge; rw [processRewardsAndPenalties_frame edge])
      (by rw [processRewardsAndPenalties_frame edge])
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
        (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) fwd
        (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
    refine ⟨step, ?_⟩
    intro _ _ held
    apply held.transfer (.of_data (congrArg (·.data)
      (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) step.forward
    intro electra entry member
    rw [processRewardsAndPenalties_frame edge] at member
    exact member
  case slashings =>
    have step : CapStepR config a b :=
      CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))
      (by simp only [EpochStage.Edge] at edge; rw [processSlashings_frame edge])
      (by rw [processSlashings_frame edge])
      (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
        (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) fwd
        (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
    refine ⟨step, ?_⟩
    intro _ _ held
    apply held.transfer (.of_data (congrArg (·.data)
      (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) step.forward
    intro electra entry member
    rw [processSlashings_frame edge] at member
    exact member
  case pendingConsolidations =>
    have targets : getCurrentEpoch a ≤ getCurrentEpoch b →
        ∀ c, TargetsAt c a → TargetsAt c b := by
      intro fwd c held
      simp only [EpochStage.Edge] at edge
      split at edge
      · intro electra entry member index named
        obtain ⟨result, passed, _, queue⟩ := processPendingConsolidations_pass edge
        rw [queue] at member
        have before : entry ∈ (a.pendingConsolidations electra).data.toList :=
          List.mem_of_mem_drop member
        obtain ⟨v, found, assigned, active⟩ := held electra entry before index named
        -- The pass keeps each validator up to its effective balance, so its activation epoch.
        obtain ⟨w, located, erased⟩ := (processPendingConsolidations_kept edge).1.lookup found
        have activation : w.activationEpoch = v.activationEpoch :=
          congrArg (·.activationEpoch) erased
        exact ⟨w, located, activation ▸ assigned,
          fun reach => activation ▸ UInt64.le_trans (active reach) fwd⟩
      · cases edge; exact held
    have step : CapStepR config a b := by
      by_cases early : f < .pq
      swap
      · exact CapStepR.pendingConsolidationsPq (Nat.le_of_not_lt early) edge targets
      refine CapStepR.data (congrArg (·.data) (edge.validators_eq
        ⟨nofun, nofun, nofun, fun pq => absurd pq (Nat.not_le_of_lt early)⟩)) ?_ ?_ targets
      · simp only [EpochStage.Edge] at edge
        split at edge
        · exact (frame_processPendingConsolidations edge).slot
        · exact edge ▸ rfl
      · simp only [EpochStage.Edge] at edge
        split at edge
        · exact processPendingConsolidations_proposerLookahead edge
        · exact edge ▸ rfl
    refine ⟨step, ?_⟩
    · intro early _ held
      apply held.transfer (.of_data (congrArg (·.data) (edge.validators_eq
        ⟨nofun, nofun, nofun, fun pq => absurd pq (Nat.not_le_of_lt early)⟩))) step.forward
      simp only [EpochStage.Edge] at edge
      split at edge
      · rw [processPendingConsolidations_pendingPartialWithdrawals edge]
        exact fun _ _ => id
      · cases edge; exact fun _ _ => id
  case proposerLookahead =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · have assigned := fun held => AssignedProposers.refresh held edge
      simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨{ CapStepR.data (s := a) (t := a) with
        proposers := fun _ => assigned }, fun _ _ => id⟩
    · exact edge ▸ ⟨CapStepR.refl _, fun _ _ => id⟩
  all_goals
    suffices fields : b.proposerLookahead = a.proposerLookahead ∧
        b.pendingPartialWithdrawals = a.pendingPartialWithdrawals by
      have step : CapStepR config a b :=
        CapStepR.data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))
        edge.slot_eq fields.1
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data)
          (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) fwd
          (fun _ _ member => (edge.samePendingQueue nofun) ▸ member))
      exact ⟨step, fun _ _ held => held.transfer (.of_data (congrArg (·.data)
      (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))) step.forward
        (by rw [fields.2]; exact fun _ _ => id)⟩
    constructor <;>
    simp only [EpochStage.Edge] at edge
    all_goals
    first
    | (obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
       · rfl
       · have rest := weighJustificationAndFinalization_frame weighed
         rw [← rest])
    | (split at edge
       · rw [processInactivityUpdates_frame edge]
       · exact edge ▸ rfl)
    | (split at edge
       · rw [processEth1DataReset_frame edge]
       · exact edge ▸ rfl)
    | (split at edge
       · rw [processBuilderPendingPayments_eq edge]
       · exact edge ▸ rfl)
    | (obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; rfl)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; rfl)
    | (split at edge
       · unfold processHistoricalSummariesUpdate at edge
         simp only [bind, Except.bind, pure, Except.pure] at edge
         repeat' (split at edge <;> try cases edge)
         all_goals rfl
       · unfold processHistoricalRootsUpdate at edge
         simp only [bind_ok_iff, liftAccessor_ok] at edge
         obtain ⟨_, _, edge⟩ := edge
         split at edge
         · cases edge
         split at edge
         · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
           obtain ⟨_, _, _, _, rfl⟩ := edge
           rfl
         · cases edge; rfl)
    | (split at edge
       · subst edge; rfl
       · obtain ⟨u, computed, _, _, restored⟩ :=
           processParticipationRecordUpdates_eq (state := a) (Nat.lt_of_not_le (by assumption))
         obtain rfl := Except.ok.inj (computed.symm.trans edge)
         first
         | exact congrArg (·.proposerLookahead) restored
         | exact congrArg (·.pendingPartialWithdrawals) restored)
    | (split at edge
       · unfold processSyncCommitteeUpdates at edge
         simp only [bind, Except.bind, pure, Except.pure] at edge
         repeat' (split at edge <;> try cases edge)
         all_goals rfl
       · exact edge ▸ rfl)
    | (split at edge
       · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
         obtain ⟨_, _, _, _, rfl⟩ := edge; rfl
       · exact edge ▸ rfl)
    | (split at edge
       · -- From PQ the attesting set update writes only the core entry balance and the sets.
         rw [processAttestingSetUpdate_eq] at edge
         obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
         obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
         obtain ⟨⟨_, _⟩, coreOk, edge⟩ := bind_ok_iff.mp edge
         obtain ⟨⟨_, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
         obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
         obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
         cases edge
         rfl
       · exact edge ▸ rfl)

private theorem CapStep.epoch_of
    -- Two states, and a property `Q` of the stages left and a state.
    {f : Fork} {s t : BeaconState preset f}
    (Q : List EpochStage → BeaconState preset f → Prop)
    -- The property holds at the start, with all stages left.
    (start : Q EpochStage.epochStages s)
    -- Each stage from `a` to `b` carries it, given the facts from `s` to `a`.
    (each : ∀ k rest a b, EpochStage.Edge config checks k a b →
      -- These facts are a step from `s` to `a`, and the balances still match the registry.
      CapStepR config s a → (BalancesMatch s → BalancesMatch a) →
      -- And, under the conditions of the conclusion, unassigned keys keep funding and threshold.
      (f < .izar → s.RegistryIndexable →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance a) →
      Q (k :: rest) a → Q rest b)
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, assume a registry of at most `2^64` validators.
      (f < .izar → s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- The property holds at `t`, with no stage left.
      Q [] t := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (f < .pq → ∀ c, PartialsAt c a → PartialsAt c b) ∧
    (a.RegistryIndexable → b.RegistryIndexable) ∧
    (f < .izar → a.RegistryIndexable →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      BalancesMatch a → AssignedTargets a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ _ => id, id, fun _ _ _ _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      fun early c => two.2.2.1 early c ∘ one.2.2.1 early c, two.2.2.2.1 ∘ one.2.2.2.1,
      fun early indexable activation aligned caps matched targets held =>
        two.2.2.2.2 early (one.2.2.2.1 indexable) activation aligned caps (one.2.1 matched)
          (one.1.targets early targets)
          (one.2.2.2.2 early indexable activation aligned caps matched targets held)⟩
  have step k {a b : BeaconState preset f}
      (edge : EpochStage.Edge config checks k a b) : R a b := by
      refine ⟨(CapStep.epochEdge edge).1, ?_, (CapStep.epochEdge edge).2, ?_, ?_⟩
      · by_cases justification : k = .justification
        · subst k
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          simpa only [BalancesMatch, validators, balances] using (id : BalancesMatch a → _)
        · exact (EpochStage.Edge.frame edge justification).balancesMatch
      · exact edge.registryIndexable
      · intro early indexable activation aligned caps matched targets held
        cases k
        case registry =>
          exact (CapStepR.registry edge).2.1 (Nat.lt_trans early (by decide)) activation held
        case rewards => exact held.rewards (Nat.lt_trans early (by decide)) indexable edge
        case slashings => exact held.slashings indexable edge
        case effectiveBalances =>
          exact (CapStep.effective (config := config) edge).2.1 aligned
            (caps early) held
        case pendingDeposits | pendingConsolidations =>
          simp only [EpochStage.Edge] at edge
          split at edge
          · first
            | exact (CapStep.pendingAtFork edge).2.1 matched held
            | exact held.consolidations (Nat.lt_trans early (by decide)) targets edge
          · cases edge; exact held
        all_goals
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          exact held.transfer (congrArg (·.data) validators)
            (fun _ _ b _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
  have whole := (processEpoch_trace ok).induction_on
    (fun rest b => R s b ∧ Q rest b) ⟨refl s, start⟩ (by
      intro k rest a b computed held
      have edge := EpochStage.action_cases.mp computed
      exact ⟨trans held.1 (step k edge),
        each k rest a b edge held.1.1 held.1.2.1 held.1.2.2.2.2 held.2⟩)
  exact ⟨whole.1.1, whole.1.2.2.1, whole.1.2.2.2.2, whole.2⟩

private theorem CapStepR.epoch
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, assume a registry of at most `2^64` validators.
      (f < .izar → s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Before Izar, assume the invariant, and a current epoch below `FAR_FUTURE_EPOCH`.
      (f < .izar → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume reached consolidation ends, funded unassigned keys and reserved scheduled keys.
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          -- Then the keys scheduled after the next epoch of `s` keep their activation reserve.
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  classical
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    rest <:+ EpochStage.epochStages ∧ a.slot = s.slot ∧
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
    (f < .izar → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      MaxEffectiveBalancesAligned preset →
      (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
        preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
      TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
        a.RegistryIndexable ∧ a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
        ScheduledFree a ((getCurrentEpoch s).toNat +
          if EpochStage.effectiveBalances ∈ rest then 0 else 1))
  have initial : Q EpochStage.epochStages s := by
    refine ⟨List.suffix_rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro _ valid _ _ _ _ _ _ held
    refine ⟨valid.registryIndexable,
      UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
        (UInt64.le_trans valid.settled (getPreviousEpoch_le s))), ?_⟩
    simpa [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages] using held
  have whole := CapStep.epoch_of Q initial (fun k rest a b edge previous matched funded state => by
    obtain ⟨stageSchedule, slot, first, carried⟩ := state
    have stageScheduleStep := epoch_stageSchedule_step edge first
    have slotStep := edge.slot_eq
    refine ⟨(List.suffix_cons k rest).trans stageSchedule, slotStep.trans slot,
      stageScheduleStep.1, ?_⟩
    · intro early valid finite activation aligned caps targets unassigned held
      obtain ⟨indexable, checkpoint, reserve⟩ := carried early valid finite activation aligned
        caps targets unassigned held
      have checkpointStep := stageScheduleStep.2 valid checkpoint
      refine ⟨edge.registryIndexable indexable, checkpointStep, ?_⟩
      by_cases before : .effectiveBalances ∈ rest
      · have input : ScheduledFree a := by
          simpa only [List.mem_cons, before, or_true, ↓reduceIte, Nat.add_zero,
            getCurrentEpoch, slot] using reserve
        have output : ScheduledFree b := by
          cases k
          case registry =>
            exact (CapStepR.registry edge).2.2.2.2 (Nat.lt_trans early (by decide)) activation
              (UInt64.lt_of_le_of_lt checkpoint finite)
              (funded early valid.registryIndexable activation aligned.1
                caps valid.balancesMatch targets.old unassigned) input
          case rewards =>
            exact input.rewards (Nat.lt_trans early (by decide)) indexable edge
          case slashings =>
            exact input.slashings indexable edge
          case effectiveBalances =>
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq, false_and, false_or, true_and, or_false] at stageSchedule
            obtain rfl := stageSchedule
            simp at before
          case pendingDeposits =>
            simp only [EpochStage.Edge] at edge
            split at edge
            · exact (CapStep.pendingAtFork edge).2.2.2.2 (matched valid.balancesMatch) input
            · subst b
              exact input
          case pendingConsolidations =>
            simp only [EpochStage.Edge] at edge
            split at edge
            · exact input.consolidations (Nat.lt_trans early (by decide))
                (previous.targetsAt early True targets) edge
            · subst b
              exact input
          all_goals
            obtain ⟨validators, balances, _⟩ :=
              edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
            exact input.reframe (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
              (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
              (congrArg (·.data) validators) (congrArg (·.data) balances)
        simpa only [before, ↓reduceIte, Nat.add_zero, getCurrentEpoch, slotStep, slot] using output
      · by_cases effective : k = .effectiveBalances
        · subst k
          have input : ScheduledFree a := by
            simpa only [List.mem_cons, true_or, ↓reduceIte, Nat.add_zero, getCurrentEpoch, slot]
              using reserve
          have output := (CapStep.effective (config := config) edge).2.2.2.2 aligned.1
            (caps early) (input.restrict (Nat.le_succ _))
          simpa only [before, ↓reduceIte, getCurrentEpoch, slot] using output
        · have input : ScheduledFree a ((getCurrentEpoch s).toNat + 1) := by
            simpa only [List.mem_cons, eq_comm, effective, before, false_or, or_false,
              ↓reduceIte] using reserve
          have late : k ≠ .rewards ∧ k ≠ .registry ∧
              k ≠ .slashings ∧ k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations := by
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq] at stageSchedule
            rcases stageSchedule with
              h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
            all_goals obtain ⟨rfl, rfl⟩ := h
            all_goals simp_all
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨late.1, late.2.1, late.2.2.1, late.2.2.2.1,
              late.2.2.2.2, effective⟩
          have output := input.reframe (Nat.le_refl _)
            (by simp only [getCurrentEpoch, slotStep, Nat.le_refl])
            (congrArg (·.data) validators) (congrArg (·.data) balances)
          simpa only [before, ↓reduceIte] using output) ok
  exact ⟨whole.1, whole.2.1, whole.2.2.1, by
    intro early valid finite activation aligned caps targets unassigned held
    exact (whole.2.2.2.2.2.2 early valid finite activation aligned caps targets unassigned
      held).2.2⟩

private theorem CapStepR.slot
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- One slot, with the epoch processing if it ends an epoch, takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t ∧
      -- It keeps the queued partial withdrawals assigned, and reached when `c` holds.
      (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      -- Before Izar, assume a registry of at most `2^64` validators.
      (f < .izar → s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Before Izar, assume the invariant, and a current epoch below `FAR_FUTURE_EPOCH`.
      (f < .izar → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume reached consolidation ends, funded unassigned keys and reserved scheduled keys.
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          -- Then the keys scheduled after the current epoch of `t` keep their activation reserve.
          ScheduledFree t) := by
  have later := (runKept_advanceSlot ok).later
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cache := run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at cache advance
  have cachedInvariant := fun (valid : Invariant s) => (frame_processSlot cache).invariant valid
  obtain ⟨boundary, advance⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases advance
  · obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch advance
    have same : run.epoched.slot = s.slot := by
      obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame advance
      rw [frame.slot, processJustificationAndFinalization_slot justifiedOk]
    refine ⟨{
      capped := step.capped
      stored := step.stored
      monotone := step.monotone
      forward := later
      forks := step.forks
      proposers := step.proposers
      retired := step.retired
      withdrawal := step.withdrawal
      appended := step.appended
      frozen := step.frozen
      unqueued := step.unqueued
      targetsAt := ?_
      capRises := step.capRises }, ?_, ?_, ?_⟩
    · intro early c held
      refine (step.targetsAt early c held).transfer (.of_data rfl) ?_ (fun _ _ => id)
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact UInt64.le_trans (UInt64.le_of_eq this) later
    · intro early c held
      refine (partials early c held).transfer (.of_data rfl) ?_ (fun _ _ => id)
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact UInt64.le_trans (UInt64.le_of_eq this) later
    · intro early indexable activation aligned caps matched targets held
      exact (funded early indexable activation aligned caps matched targets held).transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩)
    · intro early valid finite activation aligned caps targets unassigned held
      have reserve := scheduled early (cachedInvariant valid) finite activation aligned caps
        targets unassigned held
      have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
      exact reserve.reframe (by simpa only [getCurrentEpoch_toNat] using Nat.le_of_eq epochs.symm)
        (by simp only [getCurrentEpoch_toNat, same]; omega) rfl rfl
  · rw [AdvanceSlotRun.result, unchanged]
    exact ⟨{
      capped := fun _ => id
      stored := fun _ stored => stored
      monotone := fun _ v found => ⟨v, found, UInt64.le_refl _⟩
      forward := later
      forks := Nat.le_refl _
      proposers := fun _ => id
      targetsAt := fun _ _ held => held.transfer (.of_data rfl) later (fun _ _ => id)
      retired := (CapStepR.refl (config := config) s).retired
      withdrawal := (CapStepR.refl s).withdrawal
      appended := (CapStepR.refl s).appended
      frozen := (CapStepR.refl (config := config) s).frozen
      unqueued := (CapStepR.refl (config := config) s).unqueued
      capRises := fun _ _ _ v found => ⟨v, found, UInt64.le_refl _⟩ },
      fun _ _ held => held.transfer (.of_data rfl) later (fun _ _ => id),
      fun _ _ _ _ _ _ _ held => held.transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩),
      fun _ _ _ _ _ _ _ _ held => held.transfer later rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.carry
    -- The state `s` is of the fork `f`, and the state `t` of the fork `h`.
    {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    -- The registry of `t` is the registry of `s`.
    (same : t.validators.data = s.validators.data)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `t` is at or after that of `s`.
    (forks : f ≤ h)
    -- The slot of `t` is the slot of `s`.
    (slot : t.slot = s.slot := by rfl)
    -- From Fulu, the lookahead keeps proposers with assigned activation epochs.
    (proposers : AssignedProposers s → AssignedProposers t := by
      intro _
      unfold AssignedProposers
      intro fulu
      have impossible := fulu
      simp +decide at impossible)
    -- The queued consolidations keep assigned ends, reached when `c` holds.
    (targets : ∀ c, TargetsAt c s → TargetsAt c t := by
      intro c held
      unfold TargetsAt
      intro electra entry member
      first
      | (have impossible := electra; simp +decide at impossible)
      | simp [carryFields] at member)
    -- The fork of `t` is before Izar.
    (early : h < .izar) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s t where
  capped _ capped v member := UInt64.le_trans (capped v (same ▸ member))
    (capBoundAt_fork_mono caps (fun _ late => absurd late (Nat.not_le_of_lt early)) forks rfl)
  stored _ _ late := absurd late (Nat.not_le_of_lt early)
  monotone _i v found := ⟨v, same ▸ found,
    capBoundAt_fork_mono caps (fun _ late => absurd late (Nat.not_le_of_lt early)) forks rfl⟩
  forward := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  forks := forks
  proposers _ := proposers
  targetsAt _ := targets
  capRises back _ _ v found := by
    have e : f = h := by
      have := Nat.le_antisymm forks back
      cases f <;> cases h <;> first | rfl | exact absurd this (by decide)
    subst e
    exact ⟨v, same ▸ found, UInt64.le_refl _⟩
  retired _ i v w before after _ flag _ := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨flag, rfl, rfl⟩
  withdrawal i v w before after := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩

  appended _ j w outside found _ := by
    rw [same] at found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  frozen i v w before after _ := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact ⟨.inl rfl, id⟩
  unqueued i v w before after assigned := by
    rw [same, before, Option.some.injEq] at after
    subst w
    exact assigned

private theorem CapStep.preActivation {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : queuePreActivation s electra i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
  obtain ⟨v, _, _, _, _, found, _, _, validator, rfl⟩ := queuePreActivation_steps ok
  refine ⟨?_, ?_, ?_⟩
  · have changed := CapStep.setValidator (config := config) (v := v)
      (by simpa only [getValidator, BeaconState.putBalance] using found)
      (by intro _; exact UInt64.le_refl _) (by intro _ _; exact UInt64.zero_le) validator
    exact {
      capped := changed.capped
      stored := changed.stored
      monotone := changed.monotone
      forward := changed.forward
      forks := changed.forks
      proposers := changed.proposers
      targetsAt := changed.targetsAt
      capRises := changed.capRises
      retired := changed.retired
      withdrawal := changed.withdrawal
      appended := changed.appended
      frozen := changed.frozen
      unqueued := changed.unqueued }
  · intro held
    obtain ⟨_, rfl⟩ := setValidator_ok validator
    intro j w located pending
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at located
    split at located
    · rename_i equal
      subst j
      cases located
      have before := getValidator_eq_ok_iff.mp found
      have unslashed := (held i.toNat v before pending).2.2
      exact ⟨⟨0, by simp [BeaconState.putValidator, BeaconState.putBalance], UInt64.le_refl _⟩,
        fun impossible => (impossible rfl).elim, unslashed⟩
    · rename_i different
      obtain ⟨⟨b, read, low⟩, eligible, unslashed⟩ := held j w located pending
      refine ⟨⟨b, ?_, low⟩, eligible, unslashed⟩
      simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, different] using read
  · obtain ⟨_, rfl⟩ := setValidator_ok validator
    rfl

/-- Queueing a waiting key leaves each assigned key, with its record and balance, as it was. -/
private theorem queuePreActivation_assigned
    -- Two Electra states and the index of a key.
    {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    -- The key at `index` has no assigned activation epoch.
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    -- Queueing the key takes `a` to `b`.
    (ok : queuePreActivation a (by decide) index = .ok b) :
    -- The slot stays.
    b.slot = a.slot ∧
      -- The size of the registry stays.
      b.validators.data.size = a.validators.data.size ∧
      -- Each position keeps a validator with the same activation epoch.
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          -- If that epoch is assigned, the validator and its balance stay.
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ b.balances.data[j]? = a.balances.data[j]?) := by
  obtain ⟨v, _, _, _, _, found, _, _, validator, rfl⟩ := queuePreActivation_steps ok
  obtain ⟨inside, rfl⟩ := setValidator_ok validator
  have read : a.validators.data[index.toNat]? = some v := by
    unfold getValidator at found
    split at found <;> simp_all
  refine ⟨rfl, by simp [BeaconState.putValidator, BeaconState.putBalance], ?_⟩
  intro j old oldFound
  by_cases equal : index.toNat = j
  · subst j
    have same := Option.some.inj (oldFound.symm.trans read)
    subst old
    exact ⟨{ v with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH },
      by simp [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set],
      rfl, fun assigned => (assigned (pending v read)).elim⟩
  · refine ⟨old, ?_, rfl, fun _ => ⟨rfl, ?_⟩⟩
    · simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, equal] using oldFound
    · simp [BeaconState.putValidator, BeaconState.putBalance, equal]

/-- Every index that the Electra upgrade queues belongs to a key with no assigned activation. -/
private theorem preActivationIndices_waiting {a : BeaconState preset .pectra}
    {index : ValidatorIndex} (member : index ∈ preActivationIndices a) :
    ∃ v, a.validators.data[index.toNat]? = some v ∧ v.activationEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨⟨v, i⟩, sorted, rfl⟩ := List.mem_map.mp member
  rw [List.mem_mergeSort] at sorted
  obtain ⟨member, waiting⟩ := List.mem_filter.mp sorted
  have found : a.validators.data[i]? = some v := by
    simpa using List.mem_zipIdx_iff_getElem?.mp member
  have small := toNat_toUInt64_of_lt (state := a) (a.validators.size_le (by decide))
    (Array.getElem?_eq_some_iff.mp found).1
  exact ⟨v, by simpa [small] using found, by simpa using waiting⟩

/-- The queued keys leave the assigned ones of the registry as they were. -/
private theorem queuePreActivation_fold_assigned
    -- Two Electra states.
    (a b : BeaconState preset .pectra)
    -- Queueing each waiting key of `a` in turn takes `a` to `b`.
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    -- The slot stays.
    b.slot = a.slot ∧
      -- The size of the registry stays.
      b.validators.data.size = a.validators.data.size ∧
      -- Each position keeps a validator with the same activation epoch.
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          -- If that epoch is assigned, the validator and its balance stay.
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ b.balances.data[j]? = a.balances.data[j]?) := by
  refine foldlM_ok_invariant_of_mem (xs := preActivationIndices a)
    (P := fun s => s.slot = a.slot ∧ s.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, s.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ s.balances.data[j]? = a.balances.data[j]?))
    ?_ ⟨rfl, rfl, fun j v found => ⟨v, found, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩ ok
  intro s x t member ⟨slot, size, kept⟩ step
  obtain ⟨va, foundA, waiting⟩ := preActivationIndices_waiting member
  obtain ⟨w, located, epoch, _⟩ := kept x.toNat va foundA
  obtain ⟨slot', size', next⟩ := queuePreActivation_assigned (a := s) (b := t) (index := x)
    (fun v found => by
      rw [located, Option.some.injEq] at found
      subst v
      exact epoch.trans waiting) step
  refine ⟨slot'.trans slot, size'.trans size, ?_⟩
  intro j v found
  obtain ⟨u, locatedU, epochU, keepU⟩ := kept j v found
  obtain ⟨z, locatedZ, epochZ, keepZ⟩ := next j u locatedU
  refine ⟨z, locatedZ, epochZ.trans epochU, fun assigned => ?_⟩
  obtain ⟨rfl, balanceU⟩ := keepU assigned
  obtain ⟨sameZ, balanceZ⟩ := keepZ (epochU ▸ assigned)
  exact ⟨sameZ, balanceZ.trans balanceU⟩

private theorem ScheduledFree.preActivation
    -- Two Electra states.
    {a b : BeaconState preset .pectra}
    -- In `a`, each key scheduled after the current epoch keeps its activation reserve.
    (held : ScheduledFree a)
    -- The slot stays.
    (slot : b.slot = a.slot)
    -- The size of the registry stays.
    (size : b.validators.data.size = a.validators.data.size)
    -- Each position keeps a validator with the same activation epoch.
    (kept : ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
      ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        -- If that epoch is assigned, the validator and its balance stay.
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          w = v ∧ b.balances.data[j]? = a.balances.data[j]?)) :
    -- In `b`, each key scheduled after the current epoch keeps its activation reserve.
    ScheduledFree b := by
  intro j w located future assigned
  have outside : j < a.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp located).1
    omega
  have read : a.validators.data[j]? = some a.validators.data[j] :=
    Array.getElem?_eq_some_iff.mpr ⟨outside, rfl⟩
  obtain ⟨u, locatedU, epoch, keep⟩ := kept j _ read
  obtain rfl := Option.some.inj (located.symm.trans locatedU)
  obtain ⟨same, balances⟩ := keep (epoch ▸ assigned)
  have cur : getCurrentEpoch b = getCurrentEpoch a := by simp only [getCurrentEpoch, slot]
  have future' : (getCurrentEpoch a).toNat < a.validators.data[j].activationEpoch.toNat := by
    rw [← cur, ← epoch]
    exact future
  obtain ⟨minimum, funding, unslashed⟩ := held j _ read future' (epoch ▸ assigned)
  subst same
  refine ⟨minimum, fun distant => ?_, unslashed⟩
  obtain ⟨balance, located, low⟩ := funding (by rw [← cur]; exact distant)
  exact ⟨balance, by rw [balances]; exact located, low⟩

private theorem ScheduledFree.compoundingExcess {config : Config}
    {a b : BeaconState preset .pectra}
    {index : Nat} (held : ScheduledFree a)
    (bound : ∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
    (ok : queueCompoundingExcess a (by decide) index = .ok b) :
    ScheduledFree b ∧ ∀ v ∈ b.validators.data,
      v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, excess⟩
  · exact ⟨held, bound⟩
  · exact ⟨(CapStep.excess (config := config) excess).2.2.2 held
        (fun v found _ _ => bound v (Array.mem_of_getElem? found)),
      fun w member => bound w
        (by rw [queueExcessActiveBalance_validators excess] at member; exact member)⟩


/-- The upgrade to PQ keeps a validator's credentials, effective balance and slashed flag.

It keeps its exit or lowers it to the upgrade epoch.

It keeps the withdrawable epoch of a slashed validator.

It keeps a retired validator's exit and withdrawable epochs. -/
private theorem upgradePqValidator_epochs {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.slashed = v.slashed ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.effectiveBalance = v.effectiveBalance ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = epoch) ∧ w.exitEpoch ≤ v.exitEpoch ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.exitEpoch ≤ epoch → v.withdrawableEpoch ≤ epoch →
        w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) := by
  unfold upgradePqValidator at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  -- A registered validator is unchanged.
  split at ok
  · cases ok
    exact ⟨rfl, rfl, rfl, .inl rfl, UInt64.le_refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  split at ok
  · -- A slashed validator keeps its withdrawable epoch.
    cases ok
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ => rfl, fun le _ => ⟨?_, rfl⟩⟩
    · simp only [UInt64.min_def]; split <;> simp
    · simp only [UInt64.min_def]; split <;> simp_all [UInt64.le_of_lt]
    · simp only [UInt64.min_def]; split <;> simp_all
  · split at ok
    · cases ok
    rename_i late lateOk
    cases ok
    have sum := Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp lateOk))
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun s => by simp_all, fun le wd => ⟨?_, ?_⟩⟩
    · simp only [UInt64.min_def]; split <;> simp
    · simp only [UInt64.min_def]; split <;> simp_all [UInt64.le_of_lt]
    · simp only [UInt64.min_def]; split <;> simp_all
    · -- A withdrawable epoch by the upgrade epoch is below the late one.
      simp only [UInt64.min_def]
      split
      · rfl
      · rename_i big
        have b := UInt64.le_iff_toNat_le.mp wd
        exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) big

/-- A successful upgrade to Izar is not at `FAR_FUTURE_EPOCH`.

It draws the proposers of its own epoch, whose seed exists only below that epoch. -/
theorem upgradeToIzar_epoch_ne_far {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (slot : post.slot = pre.slot) :
    getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH := by
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  rw [← epoch]
  have drawn := upgradeToIzar_proposerLookahead ok
  by_cases zero : preset.SLOTS_PER_EPOCH.toNat = 0
  · intro far
    have none : preset.SLOTS_PER_EPOCH = 0 := UInt64.toNat_inj.mp (by simpa using zero)
    simp only [getCurrentEpoch, computeEpochAtSlot, none, UInt64.div_zero] at far
    exact absurd far (by decide)
  obtain ⟨e, proposers, eNat, computed, -⟩ := initializeProposerLookahead_drawn drawn 0
    (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero zero))
  rw [Nat.zero_div, Nat.add_zero] at eNat
  obtain rfl : e = getCurrentEpoch post := UInt64.toNat_inj.mp eNat
  unfold getBeaconProposerIndices at computed
  simp only [show ¬ Fork.pq ≤ Fork.izar by decide, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨_, -, seed, seedOk, -⟩ := computed
  exact UInt64.ne_of_lt (getSeed_lt_farFuture seedOk)

/-- The direct upgrade keeps each effective balance at most `MAX_EFFECTIVE_BALANCE_IZAR`.

It needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`. -/
private theorem capped_upgradeToIzar1880 {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : upgradeToIzar1880 config pre = .ok post)
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ capBoundAt preset .hegota v) :
    ∀ w ∈ post.validators.data, w.effectiveBalance ≤ capBoundAt preset .pq w := by
  have early : Fork.hegota < .izar := by decide
  have lift : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
    fun v member => UInt64.le_trans (capped v member) (by
      rw [capBoundAt_of_lt_izar early]
      exact UInt64.le_trans (maxEffectiveBalanceAtFork_le_electra caps early v) order)
  intro w member
  rw [capBoundAt_of_izar (by decide)]
  exact (upgradeToIzar1880_credentials_effective ok w member).2 lift
    (upgradeToIzar1880_capsBounded caps.compounding order lift ok)

/-- The direct upgrade from Heze to Izar, at the Izar fork epoch, is a cap step.

It needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`.

A legacy exit is lowered to the fork epoch.

A legacy withdrawal due at the fork epoch can move later at this step. -/
private theorem CapStepR.upgradeToIzar1880_parts {pre : BeaconState preset .hegota}
    -- The preset orders its effective-balance caps.
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    -- The direct upgrade from Heze takes `pre` to `post`.
    (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state `pre` is at the Izar fork epoch, and the upgrade keeps the slot.
    (due : getCurrentEpoch pre = config.IZAR_FORK_EPOCH) (slot : post.slot = pre.slot)
    -- The upgrade keeps every validator of `pre`.
    (size : pre.validators.data.size ≤ post.validators.data.size)
    -- Each old validator keeps its slashed flag and its activation epochs.
    (each : ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
      post.validators.data[i]? = some w →
      -- A legacy validator takes the exit dates of the upgrade, and any other keeps its own.
      let dates := if IzarUpgrade.legacy v w then
        legacyValidatorExit (getCurrentEpoch pre)
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v
        else v
      w.slashed = v.slashed ∧
        w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
        w.activationEpoch = v.activationEpoch ∧
        w.exitEpoch = dates.exitEpoch ∧ w.withdrawableEpoch = dates.withdrawableEpoch) :
    -- The upgrade is a date step: the registry grows, the epoch rises, and the dates follow.
    DateStep config pre post ∧
      -- With the Electra cap at most the Izar cap, it is also a cap step.
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
        CapStepR config pre post) := by
  have early : Fork.hegota < .izar := by decide
  have records := upgradeToIzar1880_credentials_effective ok
  -- Every position of the Heze registry has a validator after the upgrade.
  have read (i : Nat) (v : Validator) (found : pre.validators.data[i]? = some v) :
      ∃ w, post.validators.data[i]? = some w := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside size)⟩
  -- An assigned exit is kept or lowered to the fork epoch, and the slashing flag stays.
  have dates (i : Nat) (v w : Validator) (before : pre.validators.data[i]? = some v)
      (after : post.validators.data[i]? = some w) :
      w.slashed = v.slashed ∧ (v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = config.IZAR_FORK_EPOCH) ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH) ∧
      (v.slashed = true → w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch) := by
    obtain ⟨slashed, -, -, exit, withdraw⟩ := each i v w before after
    -- The legacy exit is the identity on a slashed or withdrawable validator.
    have kept (same : legacyValidatorExit (getCurrentEpoch pre)
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v = v) :
        w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
      by_cases legacy : IzarUpgrade.legacy v w = true
      · simp only [legacy, ↓reduceIte, same] at exit withdraw
        exact ⟨exit, withdraw⟩
      · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
        exact ⟨exit, withdraw⟩
    refine ⟨slashed, fun assigned => ?_, fun flag => kept (legacyValidatorExit_slashed flag)⟩
    by_cases flag : v.slashed = true
    · rw [(kept (legacyValidatorExit_slashed flag)).1]
      exact ⟨.inl rfl, assigned⟩
    by_cases withdrawn : v.withdrawableEpoch < getCurrentEpoch pre
    · rw [(kept (legacyValidatorExit_withdrawn withdrawn)).1]
      exact ⟨.inl rfl, assigned⟩
    -- A queued legacy exit comes forward to the fork epoch.
    have unslashed : v.slashed = false := by simpa using flag
    have queued := legacyValidatorExit_queued
      (withdrawable := getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
      (v := v) unslashed (UInt64.not_lt.mp withdrawn) assigned
    have low : w.exitEpoch = v.exitEpoch ∨ w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) := by
      by_cases legacy : IzarUpgrade.legacy v w = true
      · simp only [legacy, ↓reduceIte, queued] at exit
        exact .inr exit
      · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at exit
        exact .inl exit
    have minCases : min v.exitEpoch (getCurrentEpoch pre) = v.exitEpoch ∨
        min v.exitEpoch (getCurrentEpoch pre) = getCurrentEpoch pre := by
      rw [UInt64.min_def]; split
      · exact .inl rfl
      · exact .inr rfl
    have minLe : (min v.exitEpoch (getCurrentEpoch pre)).toNat ≤ v.exitEpoch.toNat := by
      rw [UInt64.toNat_min]; exact Nat.min_le_left _ _
    refine ⟨?_, fun far => ?_⟩
    · rcases low with same | same
      · exact .inl same
      · rw [same]
        rcases minCases with m | m
        · exact .inl m
        · exact .inr (m.trans due)
    · -- An exit at `FAR_FUTURE_EPOCH` is the largest epoch, so the old exit was there too.
      apply assigned
      have top := v.exitEpoch.toNat_lt
      rcases low with same | same
      · exact same ▸ far
      · rw [same] at far
        have farNat := congrArg UInt64.toNat far
        change _ = 18446744073709551615 at farNat
        apply UInt64.toNat_inj.mp
        change v.exitEpoch.toNat = 18446744073709551615
        change _ < 18446744073709551616 at top
        omega
  have date : DateStep config pre post := by
    refine {
      persists := read
      forward := ?_
      forks := by decide
      retired := fun delay => by
        rcases delay.2 with crossed | crossed <;> exact absurd crossed (by decide)
      withdrawal := ?_
      appended := ?_
      frozen := ?_
      unqueued := ?_ }
    · rw [getCurrentEpoch, getCurrentEpoch, slot]
      exact UInt64.le_refl _
    · intro i v w before after
      obtain ⟨slashed, -, kept⟩ := dates i v w before after
      refine ⟨fun flag assigned => ?_, fun _ unslashed flag => ?_⟩
      · obtain ⟨exit, withdraw⟩ := kept flag
        exact ⟨slashed.trans flag, exit ▸ assigned, withdraw⟩
      · exact absurd (slashed.symm.trans flag) (by simp [unslashed])
    · -- A validator that the upgrade adds is not slashed.
      intro _ j w outside after flag
      obtain ⟨_, _, _, -, -, rfl⟩ := upgradeToIzar1880_new ok outside after
      cases flag
    · intro i v w before after assigned
      obtain ⟨-, exits, -⟩ := dates i v w before after
      refine ⟨?_, fun compounding => ?_⟩
      · rcases (exits assigned).1 with same | lowered
        · exact .inl same
        · exact .inr ⟨by decide, lowered⟩
      · -- After the upgrade every validator has zero credentials, which do not compound.
        have zero := (records w (Array.mem_of_getElem? after)).1
        simp only [hasCompoundingWithdrawalCredential, zero] at compounding
        exact absurd compounding (by decide)
    · intro i v w before after assigned
      exact ((dates i v w before after).2.1 assigned).2

  refine ⟨date, fun order => ?_⟩
  -- A Heze effective balance within its bound is at most `MAX_EFFECTIVE_BALANCE_IZAR`.
  have lift (capped : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ capBoundAt preset .hegota v) :
      ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
    fun v member => UInt64.le_trans (capped v member) (by
      rw [capBoundAt_of_lt_izar early]
      exact UInt64.le_trans (maxEffectiveBalanceAtFork_le_electra caps early v) order)
  have storedPost (capped : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ capBoundAt preset .hegota v) :=
    upgradeToIzar1880_capsBounded caps.compounding order (lift capped) ok
  exact {
    capped := fun _ capped => capped_upgradeToIzar1880 caps order ok capped
    stored := fun capped _ _ => storedPost (capped (by decide))
    monotone := fun i v found => by
      obtain ⟨w, after⟩ := read i v found
      refine ⟨w, after, ?_⟩
      rw [capBoundAt_of_izar (fork := .pq) (by decide), capBoundAt_of_lt_izar early]
      exact UInt64.le_trans (maxEffectiveBalanceAtFork_le_electra caps early v) order
    forward := date.forward
    forks := date.forks
    proposers := fun early => absurd early (by decide)
    targetsAt := fun early => absurd early (by decide)
    capRises := fun back => absurd back (by decide)
    retired := date.retired
    withdrawal := date.withdrawal
    appended := date.appended
    frozen := date.frozen
    unqueued := date.unqueued }

/-- The direct upgrade from Heze to Izar, at the Izar fork epoch, is a cap step.

It needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`. -/
private theorem CapStepR.upgradeToIzar1880 {pre : BeaconState preset .hegota}
    -- The preset orders its effective-balance caps.
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    -- The largest effective balance of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The direct upgrade from Heze takes `pre` to `post`.
    (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state `pre` is at the Izar fork epoch, and the upgrade keeps the slot.
    (due : getCurrentEpoch pre = config.IZAR_FORK_EPOCH) (slot : post.slot = pre.slot)
    -- The upgrade keeps every validator of `pre`.
    (size : pre.validators.data.size ≤ post.validators.data.size)
    -- Each old validator keeps its slashed flag and its activation epochs.
    (each : ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
      post.validators.data[i]? = some w →
      -- A legacy validator takes the exit dates of the upgrade, and any other keeps its own.
      let dates := if IzarUpgrade.legacy v w then
        legacyValidatorExit (getCurrentEpoch pre)
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v
        else v
      w.slashed = v.slashed ∧
        w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
        w.activationEpoch = v.activationEpoch ∧
        w.exitEpoch = dates.exitEpoch ∧ w.withdrawableEpoch = dates.withdrawableEpoch) :
    -- The upgrade is a cap step.
    CapStepR config pre post :=
  (CapStepR.upgradeToIzar1880_parts caps ok due slot size each).2 order

/-- The direct upgrade from Heze to Izar keeps the slashing and exit dates, with no cap order.

A legacy exit is lowered to the fork epoch.

A legacy withdrawal due at the fork epoch can move later at this step. -/
private theorem DateStep.upgradeToIzar1880 {pre : BeaconState preset .hegota}
    -- The preset orders its effective-balance caps.
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    -- The direct upgrade from Heze takes `pre` to `post`.
    (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state `pre` is at the Izar fork epoch, and the upgrade keeps the slot.
    (due : getCurrentEpoch pre = config.IZAR_FORK_EPOCH) (slot : post.slot = pre.slot)
    -- The upgrade keeps every validator of `pre`.
    (size : pre.validators.data.size ≤ post.validators.data.size)
    -- Each old validator keeps its slashed flag and its activation epochs.
    (each : ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
      post.validators.data[i]? = some w →
      -- A legacy validator takes the exit dates of the upgrade, and any other keeps its own.
      let dates := if IzarUpgrade.legacy v w then
        legacyValidatorExit (getCurrentEpoch pre)
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v
        else v
      w.slashed = v.slashed ∧
        w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
        w.activationEpoch = v.activationEpoch ∧
        w.exitEpoch = dates.exitEpoch ∧ w.withdrawableEpoch = dates.withdrawableEpoch) :
    -- The upgrade is a date step: the registry grows, the epoch rises, and the dates follow.
    DateStep config pre post :=
  (CapStepR.upgradeToIzar1880_parts caps ok due slot size each).1

private theorem CapStepR.upgrade
    -- The state `s` comes with its fork.
    {s : ForkedBeaconState preset}
    -- The state `t` comes with a fork later than that of `s`.
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- An upgrade to Izar does not lower the largest cap.
    (order : s.fork < .izar → .izar ≤ t.val.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The next upgrade takes `s` to `t`.
    (ok : upgradeNext config checks s = .ok t)
    -- An upgrade to Izar runs at the Izar fork epoch.
    (due : s.fork < .izar → .izar ≤ t.val.fork →
      getCurrentEpoch s.state = config.IZAR_FORK_EPOCH) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s.state t.val.state ∧
      -- Before Izar, it keeps the queued partials assigned, and reached when `c` holds.
      (t.val.fork < .izar → ∀ c, PartialsAt c s.state → PartialsAt c t.val.state) ∧
      -- Before Izar, assume the effective balance of each validator of `s` is within its cap.
      (t.val.fork < .izar → (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      -- Before Izar, assume that if `t` is at Electra or later, `s` is within its caps.
      (t.val.fork < .izar → (.pectra ≤ t.val.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s.state → ScheduledFree t.val.state) := by
  have frame := upgradeFrame_upgradeNext ok
  have pqDates := fun (pq : Fork.pq ≤ t.val.fork) => upgradeNext_validators_of_pq ok pq
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨CapStep.carry (early := by dsimp only; decide) (upgradeToAltair_spec upgraded).1
      caps (by change Fork.phase0 ≤ .altair; decide) frame.slot,
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .altair) impossible |>.elim,
      fun _ _ held => held.transfer (upgradeToAltair_spec upgraded).1
        (fun _ _ b _ _ read low => ⟨b, by
          rw [(upgradeToAltair_spec upgraded).2.1]; exact read, low⟩),
      fun _ _ held => held.reframe
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (by
          change (getCurrentEpoch state).toNat ≤ (getCurrentEpoch _).toNat
          rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot])
        (upgradeToAltair_spec upgraded).1
        (upgradeToAltair_spec upgraded).2.1⟩
  · subst ok
    exact ⟨CapStep.carry (early := by dsimp only; decide) rfl caps
        (by change Fork.altair ≤ .bellatrix; decide),
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .bellatrix) impossible |>.elim,
      (fun _ _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry (early := by dsimp only; decide) rfl caps
        (by change Fork.bellatrix ≤ .shapella; decide),
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .shapella) impossible |>.elim,
      (fun _ _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry (early := by dsimp only; decide) rfl caps
        (by change Fork.shapella ≤ .dencun; decide),
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .dencun) impossible |>.elim,
      (fun _ _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    let R := fun (a b : BeaconState preset .pectra) => CapStepR config a b ∧
      ((∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) ∧
      ((∀ v ∈ a.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
      b.pendingPartialWithdrawals = a.pendingPartialWithdrawals
    have trans {a b c} (one : R a b) (two : R b c) : R a c :=
      ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
        (fun bound => two.2.2.1 (one.2.1 bound) ∘ one.2.2.1 bound),
        two.2.2.2.trans one.2.2.2⟩
    have queuedStep : R _ _ := foldlM_ok_invariant (R _)
      (fun a index b previous computed => trans previous (by
        refine ⟨(CapStep.preActivation computed).1, ?_,
          (fun _ => (CapStep.preActivation (config := config) computed).2.1),
          (CapStep.preActivation (config := config) computed).2.2⟩
        intro bound
        obtain ⟨v, _, _, _, last, _, _, _, validator, rfl⟩ := queuePreActivation_steps computed
        obtain ⟨inside, rfl⟩ := setValidator_ok validator
        intro w member
        rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
        · exact bound w old
        · exact UInt64.zero_le))
      ⟨CapStepR.refl _, id, (by intro _; exact id), rfl⟩ queued
    have compoundedStep : R _ _ := foldlM_ok_invariant (R _)
      (fun a index b previous computed => trans previous (by
        rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, excess⟩
        · exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩
        · exact ⟨(CapStep.excess excess).1,
            fun bound w member => bound w
              (by rw [queueExcessActiveBalance_validators excess] at member; exact member),
            (fun bound held => (CapStep.excess (config := config) excess).2.1 held
              (fun v found _ => bound v (Array.mem_of_getElem? found))),
            (CapStep.excess (config := config) excess).2.2.1⟩))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ compounded
    refine ⟨(CapStep.carry (early := by decide) (s := state) (by rfl)
      caps (by decide) (by rfl)
      (by intro _ fulu; exact (by decide : ¬ Fork.fusaka ≤ .pectra) fulu |>.elim)
      (by intro _ _ electra entry member
          simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member)).trans
        (queuedStep.1.trans compoundedStep.1), ?_, ?_,
        ?_⟩
    · intro _ _ _ electra entry member
      rw [compoundedStep.2.2.2, queuedStep.2.2.2] at member
      simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member
    · intro _ capped held
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [maxEffectiveBalanceAtFork, capBoundAt, show ¬ Fork.pectra ≤ .dencun by decide,
            show ¬ Fork.izar ≤ .dencun by decide] using caps.activation)
      exact compoundedStep.2.2.1 (queuedStep.2.1 bound)
        (queuedStep.2.2.1 bound (held.transfer rfl
          (fun _ _ b _ _ read low => ⟨b, read, low⟩)))
    · intro _ cappedAll held
      have capped := cappedAll (show Fork.pectra ≤ .pectra by decide)
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [maxEffectiveBalanceAtFork, capBoundAt, show ¬ Fork.pectra ≤ .dencun by decide,
            show ¬ Fork.izar ≤ .dencun by decide] using caps.activation)
      have kept := queuePreActivation_fold_assigned _ _ queued
      have waiting := ScheduledFree.preActivation
        (held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl) kept.1 kept.2.1 kept.2.2
      exact (foldlM_ok_invariant (fun b => ScheduledFree b ∧
        ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE)
        (fun _ _ _ previous computed =>
          ScheduledFree.compoundingExcess (config := config) previous.1 previous.2
            computed)
        ⟨waiting, queuedStep.2.1 bound⟩ compounded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    refine ⟨CapStep.carry (early := by dsimp only; decide) (upgradeToFulu_spec upgraded).1
      caps (by change Fork.pectra ≤ .fusaka; decide) frame.slot
      (fun _ => ?_) (fun _ held => ?_), ?_, fun _ _ held =>
        held.transfer (upgradeToFulu_spec upgraded).1
          (fun _ _ b _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩),
        fun _ _ held => held.transfer
          (by rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
              exact UInt64.le_refl _)
          (upgradeToFulu_spec upgraded).1
          (fun _ _ b _ _ _ read low => ⟨b, by
            rw [(upgradeToFulu_spec upgraded).2.1]; exact read, low⟩)⟩
    · obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      intro _ i member
      exact initializeProposerLookahead_assigned (liftAccessor_ok.mp initialized) i member
    · obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      intro electra entry member index named
      obtain ⟨v, found, assigned, active⟩ :=
        held (show Fork.pectra ≤ .pectra by decide) entry
          (by simpa [carryFields, carryList] using member) index named
      refine ⟨v, by simpa [carryFields, carryRooted] using found, assigned,
        fun reach => UInt64.le_trans (active reach) ?_⟩
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    · intro _ c held electra entry member
      obtain ⟨lookahead, initialized, final⟩ := bind_ok_iff.mp upgraded
      cases final
      obtain ⟨v, found, assigned, active⟩ :=
        held (show Fork.pectra ≤ .pectra by decide) entry
          (by simpa [carryFields, carryList] using member)
      refine ⟨v, by simpa [carryFields, carryRooted] using found, assigned,
        fun reach => UInt64.le_trans (active reach) ?_⟩
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
  · obtain ⟨after, upgraded, rfl⟩ := ok
    obtain ⟨same, balances, -⟩ := upgradeToGloas_spec upgraded
    obtain ⟨-, queue, -⟩ := upgradeToGloas_kept upgraded
    have cache := upgradeToGloas_proposerLookahead upgraded
    have partials := upgradeToGloas_pendingPartialWithdrawals upgraded
    have forward : getCurrentEpoch state ≤ getCurrentEpoch after := by
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    refine ⟨CapStep.carry (early := by dsimp only; decide) same caps
      (by change Fork.fusaka ≤ .glamsterdam; decide) frame.slot
      (fun held => held.transfer (.of_data same)
        fun _ => ⟨by change Fork.fusaka ≤ .fusaka; decide, cache⟩)
      (fun c held electra entry member index named => ?_), fun _ c held electra entry member => ?_,
      fun _ _ held => held.transfer same (fun _ _ b _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩)⟩
    · have before : entry ∈ (state.pendingConsolidations (by decide)).data.toList := by
        rw [← queue]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.fusaka by decide) entry before
        index named
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
    · have before : entry ∈ (state.pendingPartialWithdrawals (by decide)).data.toList := by
        rw [← partials]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.fusaka by decide) entry before
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨same, balances, -, -, -, -, partials, queue, -⟩ := upgradeHezeFields_lists
      (config := config) state
    have forward : getCurrentEpoch state ≤ getCurrentEpoch (upgradeHezeFields config state) := by
      rw [getCurrentEpoch, getCurrentEpoch, show _ = state.slot from frame.slot]
      exact UInt64.le_refl _
    refine ⟨CapStep.carry (early := by dsimp only; decide) same caps
      (by change Fork.glamsterdam ≤ .hegota; decide) frame.slot
      (fun held => held.transfer (.of_data same)
        fun _ => ⟨by change Fork.fusaka ≤ .glamsterdam; decide, rfl⟩)
      (fun c held electra entry member index named => ?_), fun _ c held electra entry member => ?_,
      fun _ _ held => held.transfer same (fun _ _ b _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩),
      fun _ _ held => held.transfer forward same (fun _ _ b _ _ _ read low => ⟨b, by
        rw [balances]; exact read, low⟩)⟩
    · have before : entry ∈ (state.pendingConsolidations (by decide)).data.toList := by
        rw [← queue]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.glamsterdam by decide) entry before
        index named
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
    · have before : entry ∈ (state.pendingPartialWithdrawals (by decide)).data.toList := by
        rw [← partials]; exact member
      obtain ⟨v, found, assigned, active⟩ := held
        (show Fork.pectra ≤ Fork.glamsterdam by decide) entry before
      exact ⟨v, by rw [same]; exact found, assigned,
        fun reach => UInt64.le_trans (active reach) forward⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    -- The direct upgrade from Heze reaches the complete Izar state, tagged `.pq`.
    refine ⟨?_, fun early => ((by decide : ¬ Fork.pq < .izar) early).elim,
      fun early => ((by decide : ¬ Fork.pq < .izar) early).elim,
      fun early => ((by decide : ¬ Fork.pq < .izar) early).elim⟩
    obtain ⟨st, same, -, size, each⟩ := pqDates (by simp +decide)
    obtain rfl := eq_of_heq (ForkedBeaconState.mk.inj same).2
    exact CapStepR.upgradeToIzar1880 caps (order (by simp +decide) (by simp +decide)) upgraded
      (due (by simp +decide) (by simp +decide)) frame.slot size.1 each

private theorem preKeyCharge_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t)
    (electra : .pectra ≤ s.fork) (early : t.val.fork < .izar)
    (candidate : Nat → Bool) :
    ∀ i, preKeyCharge candidate t.val.state i = preKeyCharge candidate s.state i := by
  obtain ⟨fork, state⟩ := s
  cases fork <;> simp +decide at electra
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToFulu_spec upgraded
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .pectra from by decide,
      show Fork.pectra ≤ .fusaka from by decide,
      show ¬ Fork.izar ≤ .pectra from by decide,
      show ¬ Fork.izar ≤ .fusaka from by decide,
      ↓reduceIte]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, balances, _⟩ := upgradeToGloas_spec upgraded
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .fusaka from by decide,
      show Fork.pectra ≤ .glamsterdam from by decide,
      show ¬ Fork.izar ≤ .fusaka from by decide,
      show ¬ Fork.izar ≤ .glamsterdam from by decide,
      ↓reduceIte]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, _⟩ := upgradeHezeFields_lists (config := config) state
    intro i
    simp only [preKeyCharge, validators, balances, maxEffectiveBalanceAtFork,
      show Fork.pectra ≤ .glamsterdam from by decide,
      show Fork.pectra ≤ .hegota from by decide,
      show ¬ Fork.izar ≤ .glamsterdam from by decide,
      show ¬ Fork.izar ≤ .hegota from by decide,
      ↓reduceIte]
  · obtain ⟨_, _, rfl⟩ := ok
    simp +decide at early

private theorem upgradeDue_pq_epoch {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (due : upgradeDue config s = true) (ok : upgradeNext config checks s = .ok t)
    (early : s.fork < .izar) (late : .izar ≤ t.val.fork) :
    getCurrentEpoch s.state = config.IZAR_FORK_EPOCH := by
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  all_goals
    obtain ⟨_, _, rfl⟩ := ok
    first
      | (simp +decide at late; done)
      | exact upgradeDue_izar_epoch due

private theorem CapStep.upgrades
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Upgrades that cross Izar do not lower the largest cap.
    (order : s.fork < .izar → .izar ≤ t.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The upgrades due at the slot of `s` take it to `t`.
    (ok : processUpgrades config checks s = .ok t) :
    -- The step keeps the facts of every validator and of the ends of the queued consolidations.
    CapStepR config s.state t.state ∧
      -- Before Izar, it keeps the queued partials assigned, and reached when `c` holds.
      (t.fork < .izar → ∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      -- Before Izar, assume the effective balance of each validator of `s` is within its cap.
      (t.fork < .izar → (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      -- From Electra until Izar, the charge of each position stays.
      (.pectra ≤ s.fork → t.fork < .izar → ∀ candidate i,
        preKeyCharge candidate t.state i = preKeyCharge candidate s.state i) ∧
      -- Before Izar, assume that if `t` is at Electra or later, `s` is within its caps.
      (t.fork < .izar → (.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then the keys scheduled after the current epoch keep their activation reserve.
        ScheduledFree s.state → ScheduledFree t.state) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have reaches : next.val.fork ≤ t.fork :=
      processUpgrades_fork_le (forked := next.val) rest
    obtain ⟨first, partials, funded, scheduled⟩ :=
      CapStepR.upgrade caps (fun early late => order early (Nat.le_trans late reaches)) nextOk
        (upgradeDue_pq_epoch due nextOk)
    obtain ⟨last, assigned, retained, charge, reserve⟩ :=
      ih next (fun early late => order (Nat.lt_trans next.property early) late) rest
    -- Before Izar at the end, each fork on the way is before Izar.
    have middle (early : t.fork < .izar) : next.val.fork < .izar :=
      Nat.lt_of_le_of_lt last.forks early
    have within (early : t.fork < .izar)
        (capped : ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) :
        ∀ v ∈ next.val.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset next.val.fork v :=
      have stored := stored_of_lt_izar (Nat.lt_trans next.property (middle early))
      capped_of_lt_izar (middle early) (first.capped stored (capped_lift stored capped))
    exact ⟨first.trans last,
      (fun early c => assigned early c ∘ partials (middle early) c),
      (fun early capped => retained early (within early capped) ∘ funded (middle early) capped),
      fun electra early candidate i =>
        (charge (Nat.le_trans electra first.forks) early candidate i).trans
          (preKeyCharge_upgrade nextOk electra (middle early) candidate i),
      fun early capped => reserve early
          (fun reached => within early (capped reached)) ∘
        scheduled (middle early) (fun reached => capped (Nat.le_trans reached last.forks))⟩
  | case2 s notDue =>
    cases ok
    exact ⟨CapStepR.refl _, fun _ _ => id, (fun _ _ => id), (fun _ _ _ _ => rfl), fun _ _ => id⟩

/-- Upgrades that end before Izar need no premise on the preset. -/
private theorem CapStep.upgrades_early {s t : ForkedBeaconState preset}
    -- The caps of the preset are in order, and the upgrades end before Izar.
    (caps : CapOrder preset) (early : t.fork < .izar)
    -- Processing the upgrades of `s` succeeds with `t`.
    (ok : processUpgrades config checks s = .ok t) :
    -- The change from `s` to `t` keeps what `CapStepR` states.
    CapStepR config s.state t.state ∧
      -- The validators of queued partial withdrawals keep their assigned activation.
      (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      -- Assume that each effective balance of `s` is at most its cap.
      ((∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned validators keep their funding and eligibility threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      -- From Electra, the charge of each candidate does not change.
      (.pectra ≤ s.fork → ∀ candidate i,
        preKeyCharge candidate t.state i = preKeyCharge candidate s.state i) ∧
      -- If `t` is at Electra or later, assume each effective balance of `s` is at most its cap.
      ((.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then scheduled keys keep their activation reserve.
        ScheduledFree s.state → ScheduledFree t.state) := by
  obtain ⟨step, partials, funded, charge, scheduled⟩ :=
    CapStep.upgrades caps (fun _ late => absurd late (Nat.not_le_of_lt early)) ok
  exact ⟨step, partials early, funded early, fun electra => charge electra early,
    scheduled early⟩

private theorem CapStep.step {s t : ForkedBeaconState preset}
    (step : Step config checks s t)
    (caps : CapOrder preset)
    (early : t.fork < .izar) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have block := CapStepR.block caps blockRun.processedOk
    exact ⟨block.1, block.2.1 early⟩
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨first, partials, _⟩ := CapStepR.slot slotOk
    obtain ⟨last, assigned, _⟩ := CapStep.upgrades_early caps early upgrades
    exact ⟨first.trans last, fun c => assigned c ∘
      partials (Nat.lt_trans (Nat.lt_of_le_of_lt last.forks early) (by decide)) c⟩

/-- A run does not go back a fork. -/
private theorem Run.fork_le' {s t : ForkedBeaconState preset} (run : Run config checks s t) :
    s.fork ≤ t.fork := by
  induction run with
  | nil => exact Nat.le_refl _
  | snoc _ step ih => exact Nat.le_trans ih step.chainStep.fork_le

/-- Each step of a run is a cap step, at every fork. -/
private theorem CapStepR.run_all {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset)
    (order : s.fork < .izar → .izar ≤ t.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    CapStepR config s.state t.state := by
  induction run with
  | nil => exact CapStepR.refl _
  | snoc pre step ih =>
    refine (ih fun early late => order early (Nat.le_trans late step.chainStep.fork_le)).trans ?_
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact (CapStepR.block caps blockRun.processedOk).1
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact (CapStepR.slot slotOk).1.trans
        (CapStep.upgrades (config := config) (s := ⟨_, advanced⟩) (ok := upgrades) caps
          (fun early late => order (Nat.lt_of_le_of_lt (Run.fork_le' pre) early) late)).1

/-- A validator's largest effective balance at a fork is at least that before Electra. -/
theorem minimum_cap
    (caps : CapOrder preset)
    {h : Fork} (early : h < .izar) (v : Validator) :
    preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v := by
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  have before : ¬ Fork.izar ≤ h := Nat.not_le_of_lt early
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  simp only [before, ↓reduceIte]
  rw [UInt64.le_iff_toNat_le]
  split
  · split <;> omega
  · exact Nat.le_refl _

private theorem genesis_assigned_queues {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    AssignedPartials g.state ∧ AssignedTargets g.state ∧ AssignedProposers g.state := by
  have before := genesis.before
  refine ⟨?_, ?_, ?_⟩ <;> intro fork
  all_goals exact (Nat.not_le_of_lt before (Nat.le_trans (by decide) fork)).elim

private theorem genesis_reached_queues {g : ForkedBeaconState preset} (reached : Prop)
    (genesis : Genesis (config := config) (checks := checks) g) :
    PartialsAt reached g.state ∧ TargetsAt reached g.state := by
  have before := genesis.before
  refine ⟨?_, ?_⟩ <;> intro fork
  all_goals exact (Nat.not_le_of_lt before (Nat.le_trans (by decide) fork)).elim

private theorem CapStep.run_of
    -- Three states, and a run from `s` to `t`.
    {g s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    -- A run from `g` to `s`.
    (shared : Run config checks g s)
    -- The caps of the preset are in order, and a bound on the forks, before Izar.
    (caps : CapOrder preset) (bound : Fork) (small : bound < .izar)
    -- From `g` to `s`, the facts of every validator hold, with the queued partial withdrawals.
    (base : CapStepR config g.state s.state ∧
      (∀ c, PartialsAt c g.state → PartialsAt c s.state) ∧
      -- The invariant is carried from `g` to `s`.
      (Invariant g.state → Invariant s.state) ∧
      -- Assume `g` is a genesis state, and the largest effective balances are aligned.
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        -- If the current epoch of `s` is not far future, its unassigned keys keep funding.
        getCurrentEpoch s.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s.state))
    -- A property `Q` of the runs from `s`, which holds for the empty run.
    (Q : ∀ {a}, Run config checks s a → Prop) (initial : Q .nil)
    -- A step to a fork within the bound carries `Q`, given the same facts from `g` to its start.
    (next : ∀ {a b}, (pre : Run config checks s a) → (step : Step config checks a b) →
      b.fork ≤ bound → CapStepR config g.state a.state →
      (∀ c, PartialsAt c g.state → PartialsAt c a.state) →
      (Invariant g.state → Invariant a.state) →
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch a.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance a.state) →
      Q pre → Q (pre.snoc step))
    -- The fork of `t` is within the bound.
    (within : t.fork ≤ bound) :
    -- From `g` to `t`, the facts of every validator hold, with the queued partial withdrawals.
    (CapStepR config g.state t.state ∧ (∀ c, PartialsAt c g.state → PartialsAt c t.state) ∧
      -- The invariant is carried from `g` to `t`.
      (Invariant g.state → Invariant t.state) ∧
      -- Assume `g` is a genesis state, and the largest effective balances are aligned.
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        -- If the current epoch of `t` is not far future, its unassigned keys keep funding.
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state)) ∧
      -- The property holds for the run from `s` to `t`.
      Q run := by
  induction run with
  | nil => exact ⟨base, initial⟩
  | snoc pre step ih =>
    obtain ⟨⟨first, assigned, invariant, funded⟩, carried⟩ :=
      ih (Nat.le_trans step.chainStep.fork_le within)
    refine ⟨?_, next pre step within first assigned invariant funded carried⟩
    have early := Nat.lt_of_le_of_lt within small
    obtain ⟨last, partials⟩ := CapStep.step step caps early
    refine ⟨first.trans last, fun c => partials c ∘ assigned c, ?_, ?_⟩
    · intro held
      cases step with
      | block _ _ _ ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (frame_processBlock blockRun.processedOk).invariant
          (invariant held)
      | slot ok => exact (advanceSlotAcross_invariant (invariant held) ok).1
    · intro genesis aligned finite
      have finiteBefore := UInt64.lt_of_le_of_lt last.forward finite
      have held := funded genesis aligned finiteBefore
      have genesisWitness := genesis
      obtain ⟨_, _, _, _, initialized⟩ := genesisWitness
      obtain ⟨initialPartials, initialTargets, _⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      have capped := first.capped
        (stored_of_lt_izar (genesis.phase0 ▸ (by decide : Fork.phase0 < .izar)))
        (capped_lift (stored_of_lt_izar (genesis.phase0 ▸ (by decide : Fork.phase0 < .izar)))
          genesis.effectiveBalance_capped)
      have targets := first.targets (Nat.lt_of_le_of_lt last.forks early) initialTargets
      have assigned := (assigned False initialPartials.at).old
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps blockRun.processedOk).2.2.1 early
          (activationExitOrder_of_lt_pq early
            ((shared.append pre).activationExitOrder genesis)) valid.exitsOrdered assigned
          finiteBefore capped
          valid.balancesMatch
          (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
            (shared.append pre).chainSteps early).2
          (fun altair => ((shared.append pre).syncCommittee_activation_assigned genesis altair).1)
          held
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        obtain ⟨slotStep, _, slotFunded, _⟩ := CapStepR.slot slotOk
        obtain ⟨upStep, _, upFunded, _⟩ :=
          CapStep.upgrades_early caps early upgrades
        have slotEarly := Nat.lt_of_le_of_lt upStep.forks early
        exact upFunded (capped_of_lt_izar slotEarly
            (slotStep.capped (stored_of_lt_izar slotEarly) capped))
          (slotFunded slotEarly valid.registryIndexable caps.activation aligned.1
            (fun early => minimum_cap caps early) valid.balancesMatch targets held)

private theorem CapStepR.run {s t : ForkedBeaconState preset}
    -- A run leads from `s` to `t`.
    (run : Run config checks s t)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The run ends before Izar.
    (early : t.fork < .izar) :
    -- The run keeps what `CapStepR` states, and the activations of queued partial withdrawals.
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      -- It keeps the properties that each valid block keeps.
      (Invariant s.state → Invariant t.state) ∧
      -- Assume that `s` is a genesis state, and that the caps are whole numbers of increments.
      (Genesis (config := config) (checks := checks) s → MaxEffectiveBalancesAligned preset →
        -- If the epoch of `t` is before the far future, its unassigned validators are funded.
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  (CapStep.run_of run .nil caps t.fork early
    ⟨CapStepR.refl _, fun _ => id, id,
      fun genesis _ _ => genesis_unassigned_eligible_balance genesis⟩
    (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) (Nat.le_refl _)).1

private theorem genesis_scheduled_reserve {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ScheduledFree g.state := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  intro i v found future assigned
  have classified := initializeBeaconStateFromEth1_activation_epochs initialized v
    (Array.mem_of_getElem? found)
  rcases classified with unassigned | first
  · exact False.elim (assigned unassigned)
  · simp only [first, GENESIS_EPOCH, UInt64.toNat_zero] at future
    omega

private theorem run_scheduled_walk {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .izar) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledFree x.state := by
  let Q := fun {a} (_ : Run config checks g a) =>
    getCurrentEpoch a.state < FAR_FUTURE_EPOCH → ScheduledFree a.state
  have whole := CapStep.run_of run .nil caps x.fork early
    ⟨CapStepR.refl _, fun _ => id, id, fun h _ _ => genesis_unassigned_eligible_balance h⟩
    Q (fun _ => genesis_scheduled_reserve genesis)
    (fun {a b} pre step within first assigned invariant funded held => by
      intro finiteB
      have before := Nat.lt_of_le_of_lt within early
      have last := (CapStep.step step caps before).1
      have finiteA := UInt64.lt_of_le_of_lt last.forward finiteB
      have valid := invariant genesis.invariant
      have capped := first.capped
        (stored_of_lt_izar (genesis.phase0 ▸ (by decide : Fork.phase0 < .izar)))
        (capped_lift (stored_of_lt_izar (genesis.phase0 ▸ (by decide : Fork.phase0 < .izar)))
          genesis.effectiveBalance_capped)
      obtain ⟨partials, targets⟩ := genesis_reached_queues True genesis
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps blockRun.processedOk).2.2.2.2 before
          (activationExitOrder_of_lt_pq before
            (pre.activationExitOrder genesis)) valid.exitsOrdered (assigned True partials)
          capped valid.balancesMatch
          (by obtain ⟨_, _, _, _, initialized⟩ := genesis
              exact (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
                pre.chainSteps before).2)
          (fun altair => (pre.syncCommittee_activation_bounded genesis altair).1)
          (held finiteA)
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have slot := CapStepR.slot slotOk
        have upgrade := CapStep.upgrades_early caps before upgrades
        have slotEarly := Nat.lt_of_le_of_lt last.forks before
        exact upgrade.2.2.2.2 (fun _ => capped_of_lt_izar slotEarly
            (slot.1.capped (stored_of_lt_izar slotEarly) capped))
          (slot.2.2.2 slotEarly valid finiteA caps.activation aligned
            (fun early => minimum_cap caps early)
            (first.targetsAt slotEarly True targets)
            (funded genesis aligned finiteA) (held finiteA))) (Nat.le_refl _)
  exact ⟨whole.1.2.2.2 genesis aligned finite, whole.2 finite⟩

theorem run_scheduled_reserve {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .izar) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    ScheduledEligibleBalance x.state :=
  fun _ => (run_scheduled_walk run genesis caps aligned early finite).2

/-- A key without an activation epoch keeps its effective balance funded.

From Electra, the eligible keys that are not yet active also keep their activation reserve. -/
theorem run_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .izar) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledEligibleBalanceElectra x.state := by
  obtain ⟨unassigned, scheduled⟩ :=
    run_scheduled_walk run genesis caps aligned early finite
  refine ⟨unassigned, fun _ i v found guard future => ?_⟩
  by_cases far : v.activationEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨⟨b, read, low⟩, minimum, unslashed⟩ := unassigned i v found far
    exact ⟨fun _ => ⟨b, read, low⟩, minimum (guard.resolve_left (not_not.mpr far)), unslashed⟩
  · obtain ⟨minimum, funding, unslashed⟩ :=
      scheduled i v found (UInt64.lt_iff_toNat_lt.mp future) far
    exact ⟨funding, minimum, unslashed⟩

theorem run_unassigned_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .izar) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state :=
  (run_eligible_balance run genesis caps aligned early finite).1

private theorem preKeyCharge_assigned {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (lifecycle : RegistryLifecycle s t)
    (candidate : Nat → Bool) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    preKeyCharge candidate t i = preKeyCharge candidate s i := by
  obtain ⟨w, read, kept⟩ := lifecycle.validators i v found
  have later : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [kept.activationEpoch assigned]
    exact assigned
  simp only [preKeyCharge, found, read, Option.map_some, assigned, later,
    ↓reduceIte, Option.getD_some]

private theorem preKeyCharge_pending
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and `candidate` selects the positions whose charge counts.
    {electra : .pectra ≤ f} (candidate : Nat → Bool)
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- The balances of `s` match its registry.
    (matched : BalancesMatch s)
    -- Each validator of `s` activates at or before its exit epoch.
    (activation : ActivationExitOrder s)
    -- Each validator of `s` exits at or before its withdrawable epoch.
    (exits : ExitsOrdered s)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The number `budget` bounds the growth below.
    (budget : Nat)
    -- The sum adds the balance growth of each key not withdrawable at the current epoch of `s`.
    (funded : (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0)) +
      -- That sum plus the deposit balance to consume of `t` is at most the budget.
      (t.depositBalanceToConsume electra).toNat ≤ budget) :
    -- The charges of `t` and its deposit balance to consume are at most those of `s` plus `budget`.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) + budget := by
  have growth := (CapStep.pending (config := config) ok).2.2.2.1 matched candidate
  have each (i : Nat) : preKeyCharge candidate t i ≤ preKeyCharge candidate s i +
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0) := by
    split
    · rename_i withdrawn
      cases found : s.validators.data[i]? with
      | none => simp [found] at withdrawn
      | some v =>
        have member := Array.mem_of_getElem? found
        have first := UInt64.le_iff_toNat_le.mp (activation v member)
        have second := UInt64.le_iff_toNat_le.mp (exits v member)
        have last := UInt64.lt_iff_toNat_lt.mp finite
        have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
          simp only [found, Option.map_some, Option.getD_some, decide_eq_true_eq] at withdrawn
          intro far
          rw [far] at first
          omega
        rw [preKeyCharge_assigned (registryLifecycle_processPendingDeposits ok)
          candidate found assigned]
        omega
    · exact growth i
  have sums := Finset.sum_le_sum (s := Finset.range t.validators.data.size)
    (fun i _ => each i)
  rw [Finset.sum_add_distrib] at sums
  rw [preKeyCharge_sum_range candidate s (registryLifecycle_processPendingDeposits ok).size_le]
    at sums
  omega

private theorem preKeyCharge_epoch
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later, and before Izar.
    (electra : .pectra ≤ f) (early : f < .izar)
    -- `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Each cap, at every fork before Izar, is at least `MAX_EFFECTIVE_BALANCE`.
    (minimum : ∀ {h : Fork}, h < .izar → ∀ (v : Validator),
      preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v)
    -- The invariant of the transition holds for `s`.
    (valid : Invariant s)
    -- Each validator of `s` activates at or before its exit epoch.
    (ordered : ActivationExitOrder s)
    -- From Electra, both ends of each queued consolidation of `s` have assigned activation epochs.
    (targets : AssignedTargets s)
    -- The unassigned validators of `s` keep their funding and threshold, and none is slashed.
    (held : UnassignedEligibleBalance s)
    -- The current epoch of `s` is below `FAR_FUTURE_EPOCH`.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The number `cap` bounds the growth of one epoch.
    (cap : Nat)
    -- With matched balances, pending deposits add at most `cap` to growth and amount to consume.
    (pendingLaw : ∀ (a b : BeaconState preset f),
      processPendingDeposits config checks a electra = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume electra).toNat ≤
          (a.depositBalanceToConsume electra).toNat + cap)
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The charges plus the deposit balance to consume grow by at most `cap`.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat + cap := by
  let pendingStage : EpochStage → Bool := fun k =>
    match k with | .pendingDeposits => true | _ => false
  let total (a : BeaconState preset f) :=
    (∑ i ∈ Finset.range a.validators.data.size, preKeyCharge candidate a i) +
      (a.depositBalanceToConsume electra).toNat
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
      a.slot = s.slot ∧
      ActivationExitOrder a ∧ ExitsOrdered a ∧ a.RegistryIndexable ∧
      a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
      total a + cap * rest.countP pendingStage ≤ total s + cap
  have finalized : s.finalizedCheckpoint.epoch ≤ getCurrentEpoch s :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le s)))
  have start : Q EpochStage.epochStages s := by
    refine ⟨fun _ => ⟨rfl, rfl⟩, rfl, ordered, valid.exitsOrdered, valid.registryIndexable,
      finalized, ?_⟩
    simp [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, pendingStage]
  have whole := CapStep.epoch_of Q start (fun k rest a b edge previous matched funded state => by
    obtain ⟨first, slot, activationOrder, exits, indexable, checkpoint, budget⟩ := state
    have finiteA : getCurrentEpoch a < FAR_FUTURE_EPOCH := by
      simpa only [getCurrentEpoch, slot] using finite
    have stageScheduleStep := epoch_stageSchedule_step edge first
    refine ⟨stageScheduleStep.1, edge.slot_eq.trans slot,
      activationExitOrder_of_lt_pq (config := config) early
        (edge.activationExitOrder early
          fun v member => .inl (activationOrder v member)),
      ?_, edge.registryIndexable indexable, stageScheduleStep.2 valid checkpoint, ?_⟩
    · by_cases justification : k = .justification
      · subst k
        obtain ⟨validators, _, _⟩ := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
        simpa only [ExitsOrdered, validators] using exits
      · exact (EpochStage.Edge.frame edge justification).exitsOrdered exits
    · by_cases pending : k = .pendingDeposits
      · subst k
        have processed : processPendingDeposits config checks a electra = .ok b := by
          rw [← processPendingDepositsAtFork_of_before config checks a electra
            (Nat.lt_trans early (by decide))]
          simpa only [EpochStage.Edge, electra, ↓reduceDIte] using edge
        have paid := preKeyCharge_pending candidate processed (matched valid.balancesMatch)
          activationOrder exits finiteA _ (pendingLaw a b processed (matched valid.balancesMatch))
        have count : (EpochStage.pendingDeposits :: rest).countP pendingStage =
            rest.countP pendingStage + 1 := by
          simp only [List.countP_cons, pendingStage, ↓reduceIte]
        rw [count] at budget
        rw [Nat.mul_add, Nat.mul_one] at budget
        change total b + cap * rest.countP pendingStage ≤ total s + cap
        have paid' : total b ≤ total a + cap := by
          simpa only [total, Nat.add_assoc] using paid
        omega
      · have keywise := preKeyCharge_epochEdge edge pending (Nat.lt_trans early (by decide))
          electra indexable activation
          (funded early valid.registryIndexable activation aligned.1 minimum valid.balancesMatch
            targets held)
          (previous.targets early targets) (UInt64.lt_of_le_of_lt checkpoint finite)
          candidate
        have summed := Finset.sum_le_sum (s := Finset.range b.validators.data.size)
          (fun i _ => keywise i)
        rw [preKeyCharge_sum_range candidate a
          (edge.registryLifecycle (Nat.lt_trans early (by decide))).size_le] at summed
        have carry := edge.depositCarry pending
        have absent : pendingStage k = false := by cases k <;> simp_all [pendingStage]
        simp only [List.countP_cons, absent, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at budget
        change total b + cap * rest.countP pendingStage ≤ total s + cap
        dsimp only [total] at budget ⊢
        rw [carry]
        omega) ok
  simpa only [total, List.countP_nil, Nat.mul_zero, Nat.add_zero]
    using whole.2.2.2.2.2.2.2.2.2

private theorem preKeyCharge_slot
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is Electra or later.
    (electra : .pectra ≤ f)
    -- The function `candidate` selects the positions whose charge counts.
    (candidate : Nat → Bool)
    -- The number `cap` bounds the growth of one epoch.
    (cap : Nat)
    -- After the slot is cached, the epoch processing grows the charges by at most `cap`.
    (epochBound : ∀ (a b : BeaconState preset f),
      processSlot s = .ok a →
      getCurrentEpoch s < FAR_FUTURE_EPOCH →
      a.validators = s.validators → a.balances = s.balances →
      a.slot = s.slot → a.depositBalanceToConsume = s.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
            (s.depositBalanceToConsume electra).toNat + cap)
    -- One slot takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch t).toNat - (getCurrentEpoch s).toNat) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have slot := (frame_processSlot run.cachedOk).slot
  have sum := run.next_toNat
  have fields : run.cached.validators = s.validators ∧ run.cached.balances = s.balances ∧
      run.cached.depositBalanceToConsume = s.depositBalanceToConsume := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epoch := nextSlot_epoch_of_boundary sum boundary
    have finite : getCurrentEpoch s < FAR_FUTURE_EPOCH := by
      have limit := run.next.toNat_lt
      have lower := getCurrentEpoch_toNat_le_slot s
      apply UInt64.lt_iff_toNat_lt.mpr
      change (getCurrentEpoch s).toNat < 18446744073709551615
      omega
    have paid := epochBound run.cached run.epoched run.cachedOk finite fields.1 fields.2.1 slot
      fields.2.2 epochedOk
    have difference : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat -
        s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = 1 := by omega
    simpa only [preKeyCharge, getCurrentEpoch_toNat, difference, Nat.mul_one] using paid
  · rw [AdvanceSlotRun.result, same]
    have epoch := nextSlot_epoch_of_inside sum inside
    have difference : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat -
        s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = 0 := by omega
    simp only [preKeyCharge, getCurrentEpoch_toNat, difference, Nat.mul_zero,
      Nat.add_zero, fields.1, fields.2.1, fields.2.2, Nat.le_refl]

private theorem preKeyCharge_upgrades
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The fork of `s` is Electra or later.
    (electra : .pectra ≤ s.fork)
    -- The candidates.
    (candidate : Nat → Bool)
    -- The charge of each position stays.
    (charge : ∀ i, preKeyCharge candidate t.state i = preKeyCharge candidate s.state i)
    -- The upgrades due at the slot of `s` take it to `t`.
    (ok : processUpgrades config checks s = .ok t) :
    -- The charges plus the deposit balance to consume do not rise.
    --
    -- The upgrade to Izar drops that balance, and any other keeps it.
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (t.state.depositBalanceToConsume (Nat.le_trans electra
        (processUpgrades_fork_le ok))).toNat ≤
        (∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i) +
          (s.state.depositBalanceToConsume electra).toNat := by
  have total :
      (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) =
        ∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i := by
    rw [← preKeyCharge_sum_range candidate t.state
      (Nat.le_max_right s.state.validators.data.size t.state.validators.data.size),
      ← preKeyCharge_sum_range candidate s.state (Nat.le_max_left _ _)]
    exact Finset.sum_congr rfl (fun i _ => charge i)
  have carry := depositCarry_processUpgrades ok
  have later : .pectra ≤ t.fork := Nat.le_trans electra (processUpgrades_fork_le ok)
  simp only [electra, later, ↓reduceDIte] at carry
  rw [total]
  exact Nat.add_le_add_left carry _

private theorem preKeyCharge_step
    -- Two states, possibly at two different forks.
    {s t : ForkedBeaconState preset}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `s` is Electra or later, and that of `t` is before Izar.
    (electra : .pectra ≤ s.fork) (early : t.fork < .izar)
    -- The candidates, and the cap of the growth of one epoch.
    (candidate : Nat → Bool) (cap : Nat)
    -- A block on `s` does not raise the charges plus the deposit balance to consume.
    (blocks : ∀ (engine : ExecutionEngine preset s.fork)
      (block : BeaconBlock preset s.fork) (b : BeaconState preset s.fork),
      processBlock config checks engine s.state block = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i) + (s.state.depositBalanceToConsume electra).toNat)
    -- After the slot of `s` is cached, the epoch processing raises them by at most `cap`.
    (epochs : ∀ (a b : BeaconState preset s.fork),
      processSlot s.state = .ok a →
      getCurrentEpoch s.state < FAR_FUTURE_EPOCH →
      a.validators = s.state.validators → a.balances = s.state.balances →
      a.slot = s.state.slot → a.depositBalanceToConsume = s.state.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i) +
            (s.state.depositBalanceToConsume electra).toNat + cap)
    -- One step of a run takes `s` to `t`.
    (step : Step config checks s t) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (if h : .pectra ≤ t.fork then (t.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i) +
          (s.state.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch t.state).toNat - (getCurrentEpoch s.state).toNat) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have bound := blocks engine signed.message _ run.processedOk
    have slot := (frame_processBlock run.processedOk).slot
    simpa only [electra, ↓reduceDIte, getCurrentEpoch, slot, Nat.sub_self, Nat.mul_zero,
      Nat.add_zero] using bound
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have bound := preKeyCharge_slot electra candidate cap epochs slotOk
    have up := CapStep.upgrades_early caps early upgrades
    have unchanged := preKeyCharge_upgrades (s := ⟨s.fork, advanced⟩) electra candidate
      (up.2.2.2.1 electra candidate) upgrades
    have slot := processUpgrades_slot upgrades
    have later : Fork.pectra ≤ t.fork :=
      Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, advanced⟩) upgrades)
    simp only [later, ↓reduceDIte]
    refine unchanged.trans ?_
    simpa only [getCurrentEpoch, slot] using bound

theorem preKeyCharge_run
    -- A run from `g` to `x`.
    {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    -- The run starts at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run from `x` to `u`.
    (head : Run config checks x u)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The fork of `x` is Electra or later, and that of `u` is before Izar.
    (electra : .pectra ≤ x.fork) (early : u.fork < .izar)
    -- The candidates, and the cap of the growth of one epoch.
    (candidate : Nat → Bool) (cap : Nat)
    -- Up to the fork of `u`, pending deposits from matched balances add at most `cap` in all.
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      f ≤ u.fork → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat + cap)
    -- Up to the fork of `u`, a block keeps the deposit balance to consume.
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f ≤ u.fork → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    -- The charges plus the deposit balance to consume grow by at most `cap` per epoch crossed.
    (∑ i ∈ Finset.range u.state.validators.data.size, preKeyCharge candidate u.state i) +
      (if h : .pectra ≤ u.fork then (u.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range x.state.validators.data.size, preKeyCharge candidate x.state i) +
          (x.state.depositBalanceToConsume electra).toNat +
            cap * ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) := by
  let total (a : ForkedBeaconState preset) :=
    (∑ i ∈ Finset.range a.state.validators.data.size, preKeyCharge candidate a.state i) +
      (if h : .pectra ≤ a.fork then (a.state.depositBalanceToConsume h).toNat else 0)
  let Q := fun {a : ForkedBeaconState preset} (_ : Run config checks x a) =>
    .pectra ≤ a.fork ∧ getCurrentEpoch x.state ≤ getCurrentEpoch a.state ∧
      total a ≤ total x + cap *
        ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat)
  have before := Nat.lt_of_le_of_lt (fork_le_of_chainSteps head.chainSteps) early
  have result := CapStep.run_of head shared caps u.fork early
    (CapStepR.run shared caps before) Q
    ⟨electra, UInt64.le_refl _, by simp [total]⟩
    (fun {a b} pre step within first partials invariant funded previous => by
      have earlyB := Nat.lt_of_le_of_lt within early
      have last := (CapStep.step step caps earlyB).1
      refine ⟨Nat.le_trans previous.1 last.forks,
        UInt64.le_trans previous.2.1 last.forward, ?_⟩
      obtain ⟨_, initialTargets, initialProposers⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      obtain ⟨_, _, _, phase0, initialized⟩ := genesis
      have withinA := Nat.le_trans last.forks within
      have earlyA := Nat.lt_of_le_of_lt last.forks earlyB
      have reachable := shared.append pre
      have ordered := reachable.activationExitOrder ⟨_, _, _, phase0, initialized⟩
      have targets := first.targets earlyA initialTargets
      have paid := preKeyCharge_step caps previous.1 earlyB candidate cap
        (fun engine block after ok => by
          have charge := (CapStepR.block caps ok).2.2.2.1 previous.1 earlyA
            (first.proposers earlyA initialProposers) valid.balancesMatch
            (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
              reachable.chainSteps earlyA).2
            (fun altair => (reachable.syncCommittee_activation_assigned
              ⟨_, _, _, phase0, initialized⟩ altair).1) candidate
          have summed := Finset.sum_le_sum (s := Finset.range after.validators.data.size)
            (fun i _ => charge i)
          rw [preKeyCharge_sum_range candidate a.state
            (frame_processBlock ok).registryGrows] at summed
          rw [blockLaw _ _ engine block withinA ok]
          omega)
        (fun cached after cacheOk finiteA validators balances slot carry ok => by
          have held := funded ⟨_, _, _, phase0, initialized⟩ aligned finiteA
          have cacheValid := (frame_processSlot cacheOk).invariant valid
          have cacheTargets : AssignedTargets cached := by
            obtain ⟨_, rfl⟩ := processSlot_ok cacheOk
            exact targets
          have epoch := preKeyCharge_epoch previous.1 earlyA caps.activation aligned
            (fun early => minimum_cap caps early) cacheValid
            (by simpa only [ActivationExitOrder, validators] using
              activationExitOrder_of_lt_pq earlyA ordered)
            cacheTargets
            (held.transfer (congrArg (·.data) validators) (fun i v amount found pending read low =>
              ⟨amount, by rw [balances]; exact read, low⟩))
            (by simpa only [getCurrentEpoch, slot] using finiteA) candidate cap
            (fun c d ok matched => pendingLaw c d previous.1 withinA ok matched) ok
          simpa only [preKeyCharge, validators, balances, carry] using epoch) step
      have prior := previous.2.2
      have low := UInt64.le_iff_toNat_le.mp previous.2.1
      have high := UInt64.le_iff_toNat_le.mp last.forward
      have difference : (getCurrentEpoch b.state).toNat - (getCurrentEpoch x.state).toNat =
          ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat) +
            ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) := by omega
      dsimp only [total] at prior ⊢
      simp only [previous.1, ↓reduceDIte] at paid prior
      rw [difference, Nat.mul_add]
      omega) (Nat.le_refl _)
  simpa only [Q, total, electra, ↓reduceDIte] using result.2.2.2

/-- Every stage of an epoch trace is a cap step. -/
private theorem CapStepR.epochTrace {f : Fork} {s t : BeaconState preset f}
    {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : CapStepR config s t := by
  apply trace.transport (CapStepR config) CapStepR.refl (fun one two => one.trans two)
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  exact (CapStep.epochEdge edge).1

theorem CapStep.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.processDeposit
    -- The states `s` and `t` are of the fork `f`.
    {f : Fork} {s t : BeaconState preset f}
    -- The fork `f` is before Heze.
    {before : f < .hegota}
    -- The deposit `deposit` comes from a block.
    {deposit : Deposit}
    -- The deposit takes `s` to `t`.
    (ok : processDeposit config checks before s deposit = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- If the balances match the registry, it keeps the funding and threshold of unassigned keys.
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- From Electra, if the balances match the registry, no charge grows.
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, if the balances match the registry, scheduled keys keep their reserve.
      (BalancesMatch s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun matched held early => scheduled matched (held early)⟩

theorem CapStep.registry
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The registry updates take `s` to `t`.
    (ok : processRegistryUpdates config s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
      (f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Before PQ, each queued partial stays on a validator with an assigned activation.
      (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      -- From Electra, under that bound, no charge grows.
      (.pectra ≤ f → f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- It needs unassigned keys with funding and threshold and a finalized epoch not far future.
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      -- Before Electra, under that bound and those conditions, scheduled keys keep their reserve.
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        UnassignedEligibleBalance s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.registry ok
  exact ⟨step.toCapStep, funded, fun early held => (partials early False held.at).old, charge,
    fun activation finite funded held early => scheduled (Nat.lt_trans early (by decide))
      activation finite funded (held early)⟩

theorem CapStep.blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.blsChange ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (caps : CapOrder preset)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.consolidationRequest caps ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge⟩

theorem CapStep.withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) := by
  obtain ⟨step, funded, partials, charge, _⟩ := CapStepR.withdrawalRequest ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge⟩

theorem CapStep.proposerSlashing
    -- Two states and a proposer slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    -- The proposer slashing takes `s` to `t`.
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- Before Izar, if the lookahead proposers have assigned activations, no charge grows.
      (f < .izar → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.attesterSlashing
    -- Two states and an attester slashing.
    {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    -- The attester slashing takes `s` to `t`.
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- It keeps the funding and threshold of unassigned keys.
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- It keeps each queued partial withdrawal on a validator with an assigned activation epoch.
      (AssignedPartials s → AssignedPartials t) ∧
      -- Before Izar, if the lookahead proposers have assigned activations, no charge grows.
      (f < .izar → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.block
    -- Two states, an execution engine and a block.
    {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- Before Izar, each queued partial stays on a validator with an assigned activation.
      (f < .izar → AssignedPartials s → AssignedPartials t) ∧
      -- Before Izar, assume ordered epochs of each validator, and assigned queued partials.
      (f < .izar → ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        -- Assume a current epoch below `FAR_FUTURE_EPOCH` and effective balances within caps.
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- From Electra until Izar, assume lookahead proposers with assigned activation epochs.
      (.pectra ≤ f → f < .izar → AssignedProposers s →
        -- Assume balances that match the registry, and distinct keys.
        BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        -- Then no charge grows.
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      -- Assume ordered activation, exit and withdrawable epochs.
      (ActivationExitOrder s → ExitsOrdered s →
        -- Assume capped effective balances, balances that match the registry, and distinct keys.
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        -- From Altair, each sync committee key is of a validator with an assigned activation.
        (∀ altair : .altair ≤ f ∧ f < .izar,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              -- That activation epoch is at most the next epoch.
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        -- Then, before Electra, the scheduled keys keep their activation reserve.
        ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, charge, scheduled⟩ := CapStepR.block caps ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded, charge,
    fun activation exits capped matched unique bounded held earlyPectra =>
      scheduled (Nat.lt_trans earlyPectra (by decide)) activation exits
        (fun electra => (Nat.not_le_of_lt earlyPectra electra).elim) capped matched unique
        bounded (held earlyPectra)⟩

theorem CapStep.epoch
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- Before PQ, each queued partial stays on a validator with an assigned activation.
      (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      -- Before Izar, assume a registry of at most `2^64` validators.
      (f < .izar → s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume assigned consolidation ends, funded unassigned keys and reserved scheduled keys.
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          -- Then, before Electra, keys scheduled after the next epoch of `s` keep their reserve.
          ScheduledEligibleBalance t ((getCurrentEpoch s).toNat + 1)) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled (Nat.lt_trans early (by decide)) valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.slot
    -- Two states.
    {f : Fork} {s t : BeaconState preset f}
    -- One slot, with the epoch processing if it ends an epoch, takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s t ∧
      -- Before PQ, each queued partial stays on a validator with an assigned activation.
      (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      -- Before Izar, assume a registry of at most `2^64` validators.
      (f < .izar → s.RegistryIndexable →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`, and aligned.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume balances that match the registry, and queued consolidations with assigned ends.
        BalancesMatch s → AssignedTargets s →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      -- Assume the invariant of `s`, and a current epoch below `FAR_FUTURE_EPOCH`.
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        -- Assume `MAX_EFFECTIVE_BALANCE` is at most `MIN_ACTIVATION_BALANCE`.
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        -- Assume the largest effective balances of the preset are whole numbers of increments.
        MaxEffectiveBalancesAligned preset →
        -- Assume each cap, at every fork, is at least `MAX_EFFECTIVE_BALANCE`.
        (∀ {h : Fork}, h < .izar → ∀ (v : Validator),
          preset.MAX_EFFECTIVE_BALANCE ≤ maxEffectiveBalanceAtFork preset h v) →
        -- Assume assigned consolidation ends, funded unassigned keys and reserved scheduled keys.
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          -- Then, before Electra, the keys scheduled after the current epoch keep their reserve.
          ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.slot ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled (Nat.lt_trans early (by decide)) valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.upgrade
    -- The state `s` comes with its fork.
    {s : ForkedBeaconState preset}
    -- The state `t` comes with a fork later than that of `s`.
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- An upgrade to Izar does not lower the largest cap.
    (order : s.fork < .izar → .izar ≤ t.val.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The next upgrade takes `s` to `t`.
    (ok : upgradeNext config checks s = .ok t)
    -- An upgrade to Izar runs at the Izar fork epoch.
    (due : s.fork < .izar → .izar ≤ t.val.fork →
      getCurrentEpoch s.state = config.IZAR_FORK_EPOCH) :
    -- The step from `s` to `t` keeps the facts of every validator.
    CapStep config s.state t.val.state ∧
      -- Before Izar, each queued partial stays on a validator with an assigned activation.
      (t.val.fork < .izar → AssignedPartials s.state → AssignedPartials t.val.state) ∧
      -- Before Izar, assume the effective balance of each validator of `s` is within its cap.
      (t.val.fork < .izar → (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset s.fork v) →
        -- Then unassigned keys keep their funding and threshold.
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      -- Before Electra, it keeps the activation reserve of each scheduled key.
      (ScheduledEligibleBalance s.state → ScheduledEligibleBalance t.val.state) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.upgrade caps order ok due
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun held early =>
      scheduled (Nat.lt_trans early (by decide))
        (fun reached => (Nat.not_le_of_lt early reached).elim)
        (held (Nat.lt_trans t.property early))⟩

/-- The upgrade to the next fork keeps each effective balance at most its bound, at any epoch.

From Izar the bound is `MAX_EFFECTIVE_BALANCE_IZAR`; no upgrade starts from Izar. -/
theorem CapStep.upgrade_capped {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (order : s.fork < .izar → .izar ≤ t.val.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : upgradeNext config checks s = .ok t)
    (capped : ∀ v ∈ s.state.validators.data, v.effectiveBalance ≤ capBoundAt preset s.fork v) :
    ∀ w ∈ t.val.state.validators.data, w.effectiveBalance ≤ capBoundAt preset t.val.fork w := by
  by_cases cross : s.fork < .izar ∧ .izar ≤ t.val.fork
  · obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals first
      | (obtain ⟨_, upgraded, rfl⟩ := ok
         first
           | exact capped_upgradeToIzar1880 caps (order cross.1 cross.2) upgraded capped
           | simp +decide at cross)
  · -- No upgrade starts from Izar, so the stored caps are not read before it.
    have early : s.fork < .izar := by
      obtain ⟨fork, state⟩ := s
      cases fork <;>
        simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
          throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
      all_goals simp +decide
    have none : s.fork < .izar → .izar ≤ t.val.fork → False := fun early late => cross ⟨early, late⟩
    exact (CapStep.upgrade caps (fun early late => (none early late).elim) ok
      (fun early late => (none early late).elim)).1.capped (stored_of_lt_izar early) capped

/-- Along a run, each step is a cap step, and the invariant of the transition is kept. -/
theorem CapStep.run
    -- A run from `s` to `t`.
    {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- A run that crosses Izar does not lower the largest cap.
    (order : s.fork < .izar → .izar ≤ t.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    -- The run keeps the facts of every validator.
    CapStep config s.state t.state ∧
      -- Before Izar, the queued partial withdrawals stay assigned.
      (t.fork < .izar → AssignedPartials s.state → AssignedPartials t.state) ∧
      -- The invariant of the transition is kept.
      (Invariant s.state → Invariant t.state) ∧
      -- Before Izar, assume the run starts at genesis, and the caps are aligned.
      (t.fork < .izar → Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        -- With a finite current epoch of `t`, unassigned keys keep their funding and threshold.
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  ⟨(CapStepR.run_all run caps order).toCapStep,
    fun early held => ((CapStepR.run run caps early).2.1 False held.at).old,
    fun held => Run.invariant held run,
    fun early => (CapStepR.run run caps early).2.2.2⟩

/-- An upgrade keeps the slashing and exit dates, whether or not it crosses into Izar.

It needs no order of the Electra and Izar caps. -/
private theorem DateStep.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (ok : upgradeNext config checks s = .ok t)
    (due : s.fork < .izar → .izar ≤ t.val.fork →
      getCurrentEpoch s.state = config.IZAR_FORK_EPOCH) :
    DateStep config s.state t.val.state := by
  by_cases cross : s.fork < .izar ∧ .izar ≤ t.val.fork
  · have frame := upgradeFrame_upgradeNext ok
    have pqDates := fun (pq : Fork.pq ≤ t.val.fork) => upgradeNext_validators_of_pq ok pq
    obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals first
      | (obtain ⟨_, upgraded, rfl⟩ := ok
         first
           | (obtain ⟨st, same, -, size, each⟩ := pqDates (by simp +decide)
              obtain rfl := eq_of_heq (ForkedBeaconState.mk.inj same).2
              exact DateStep.upgradeToIzar1880 caps upgraded (due cross.1 cross.2) frame.slot
                size.1 each)
           | simp +decide at cross)
  · have none : s.fork < .izar → .izar ≤ t.val.fork → False := fun early late => cross ⟨early, late⟩
    exact (CapStep.upgrade caps (fun early late => (none early late).elim) ok due).1.toDate

private theorem DateStep.upgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (ok : processUpgrades config checks s = .ok t) : DateStep config s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    exact (DateStep.upgrade caps nextOk (upgradeDue_pq_epoch due nextOk)).trans (ih next rest)
  | case2 s notDue =>
    cases ok
    exact (CapStep.refl (config := config) _).toDate

/-- Along a run, each step keeps the slashing and exit dates.

It needs no order of the Electra and Izar caps, so a run that crosses into Izar is covered. -/
theorem DateStep.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset) :
    DateStep config s.state t.state := by
  induction run with
  | nil => exact (CapStep.refl (config := config) _).toDate
  | snoc pre step ih =>
    refine ih.trans ?_
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact (CapStepR.block caps blockRun.processedOk).1.toCapStep.toDate
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact (CapStepR.slot slotOk).1.toCapStep.toDate.trans
        (DateStep.upgrades (s := ⟨_, advanced⟩) caps upgrades)

/-- Every stage of an epoch trace is a cap step. -/
theorem CapStep.epochTrace {f : Fork} {s t : BeaconState preset f}
    {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : CapStep config s t :=
  (CapStepR.epochTrace trace).toCapStep

/-- A block is a cap step. -/
theorem CapStep.processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t) : CapStep config s t :=
  (CapStepR.block caps ok).1.toCapStep

/-- Before Izar, a block lowers no validator's own cap.

A conversion moves a validator from the activation balance to at least that.

From Izar, `maxEffectiveBalance_eq_processBlock` keeps the stored maximum. -/
theorem maxEffectiveBalanceAtFork_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (caps : CapOrder preset)
    (early : f < .izar)
    (ok : processBlock config checks engine s block = .ok t) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w :=
  (CapStepR.block caps ok).1.capRises (Nat.le_refl _) early i v found

/-- From Gloas and before Izar, the payload of the parent lowers no validator's own cap. -/
theorem maxEffectiveBalanceAtFork_processParentExecutionPayload {f : Fork}
    {s t : BeaconState preset f} {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (caps : CapOrder preset) (early : f < .izar)
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) (i : Nat)
    (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w := by
  let Rises (a b : BeaconState preset f) : Prop := ∀ (i : Nat) (v : Validator),
    a.validators.data[i]? = some v → ∃ w, b.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w
  refine processParentExecutionPayload_step_of Rises
    (fun _ _ v found => ⟨v, found, UInt64.le_refl _⟩)
    (fun one two i v found => by
      obtain ⟨w, atW, le⟩ := one i v found
      obtain ⟨x, atX, le'⟩ := two i w atW
      exact ⟨x, atX, UInt64.le_trans le le'⟩)
    (fun _ validators _ v found => ⟨v, by rw [validators]; exact found, UInt64.le_refl _⟩)
    (fun ok => (CapStepR.withdrawalRequest ok).1.capRises (Nat.le_refl _) early)
    (fun ok => (CapStepR.consolidationRequest caps ok).1.capRises (Nat.le_refl _) early)
    ok i v found

/-- From Izar the parent payload keeps stored maxima within `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_processParentExecutionPayload {f : Fork}
    {s t : BeaconState preset f} {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (caps : CapOrder preset) (izar : .izar ≤ f)
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  let Stored (a : BeaconState preset f) : Prop :=
    ∀ v ∈ a.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  have kept {a b : BeaconState preset f} (step : CapStepR config a b) : Stored a → Stored b :=
    fun held => step.stored (fun early => absurd izar (Nat.not_le_of_lt early))
      (fun _ => held) (Nat.le_trans izar step.forks)
  refine processParentExecutionPayload_step_of (fun a b => Stored a → Stored b)
    (fun _ => id) (fun one two => two ∘ one)
    (fun _ validators held v member => held v (by rw [← validators]; exact member))
    (fun ok => kept (CapStepR.withdrawalRequest ok).1)
    (fun ok => kept (CapStepR.consolidationRequest caps ok).1) ok stored

/-- A slot, with its epoch transition when it ends an epoch, lowers no validator's own cap.

From PQ no slot step writes a stored maximum, so each cap stays (`StakeFall.slot_max_eq`).

The direct upgrade goes from Heze to `.pq`.

No run starting outside `.izar` reaches that tag, but `Run.nil` can start there. -/
theorem maxEffectiveBalanceAtFork_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (notIzar : f ≠ .izar)
    (ok : advanceSlot config checks s = .ok t) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset f v ≤ maxEffectiveBalanceAtFork preset f w := by
  by_cases early : f < .izar
  · exact (CapStepR.slot ok).1.capRises (Nat.le_refl _) early i v found
  · have pq : Fork.pq ≤ f := by
      cases f <;> simp_all +decide
    obtain ⟨w, read, same⟩ := StakeFall.slot_max_eq pq ok i v found
    exact ⟨w, read, UInt64.le_of_eq same.symm⟩

/-- A slot, with its epoch transition when it ends an epoch, is a cap step. -/
theorem CapStep.advanceSlot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) : CapStep config s t :=
  (CapStepR.slot ok).1.toCapStep

/-- The upgrades due at a slot are a cap step. -/
theorem CapStep.processUpgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (order : s.fork < .izar → .izar ≤ t.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : processUpgrades config checks s = .ok t) : CapStep config s.state t.state :=
  (CapStep.upgrades caps order ok).1.toCapStep

/-- An unslashed validator that has exited and is withdrawable keeps its flag and both epochs.

The epoch does not go back. -/
private def RetiredClean {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  getCurrentEpoch s ≤ getCurrentEpoch t ∧
  (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w) ∧
  ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
    v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch

private theorem RetiredClean.of {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t)
    (delay : (.izar ≤ h → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
      IzarUncrossed f h) :
    RetiredClean s t := by
  refine ⟨step.forward, fun i v found => ?_, fun i v w before after exited clean withdrawn => ?_⟩
  · obtain ⟨w, read, -⟩ := step.monotone i v found
    exact ⟨w, read⟩
  · exact step.retired delay i v w before after exited clean withdrawn

private theorem RetiredClean.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : RetiredClean s t) (two : RetiredClean t u) : RetiredClean s u := by
  refine ⟨UInt64.le_trans one.1 two.1, fun i v found => ?_,
    fun i v z before after exited clean withdrawn => ?_⟩
  · obtain ⟨w, read⟩ := one.2.1 i v found
    exact two.2.1 i w read
  · obtain ⟨w, middle⟩ := one.2.1 i v before
    obtain ⟨flag, exit, withdrawal⟩ := one.2.2 i v w before middle exited clean withdrawn
    obtain ⟨flag', exit', withdrawal'⟩ := two.2.2 i w z middle after
      (exit ▸ UInt64.le_trans exited one.1) flag (withdrawal ▸ UInt64.le_trans withdrawn one.1)
    exact ⟨flag', exit'.trans exit, withdrawal'.trans withdrawal⟩

/-- An upgrade that does not cross into Izar keeps it. -/
private theorem RetiredClean.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (ok : upgradeNext config checks s = .ok t)
    (delay : (.izar ≤ t.val.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
      IzarUncrossed s.fork t.val.fork) :
    RetiredClean s.state t.val.state := by
  have none : s.fork < .izar → .izar ≤ t.val.fork → False := fun early late => by
    rcases delay.2 with before | after
    · exact absurd late (Nat.not_le_of_lt before)
    · exact absurd after (Nat.not_le_of_lt early)
  exact .of (CapStep.upgrade caps (fun early late => (none early late).elim) ok
    (fun early late => (none early late).elim)).1 delay

private theorem RetiredClean.upgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (delay : (.izar ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
      IzarUncrossed s.fork t.fork)
    (ok : processUpgrades config checks s = .ok t) : RetiredClean s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have reaches : next.val.fork ≤ t.fork := processUpgrades_fork_le (forked := next.val) rest
    exact (RetiredClean.upgrade caps nextOk
      ⟨fun pq => delay.1 (Nat.le_trans pq reaches), delay.2.prefix reaches⟩).trans
      (ih next ⟨delay.1, delay.2.suffix (Nat.le_of_lt next.property)⟩ rest)
  | case2 s notDue =>
    cases ok
    exact .of (CapStep.refl (config := config) _) delay

/-- An unslashed retired validator keeps its strict withdrawal margin.

The direct upgrade skips validators withdrawable strictly before the fork. -/
private def RetiredStrict {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w) ∧
  ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
    v.withdrawableEpoch < getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch

/-- The upgrades of one slot keep its epoch. -/
private theorem RetiredStrict.refl {f : Fork} (s : BeaconState preset f) : RetiredStrict s s :=
  ⟨fun _ v found => ⟨v, found⟩, fun _ v w before after _ clean _ => by
    obtain rfl := Option.some.inj (before.symm.trans after)
    exact ⟨clean, rfl, rfl⟩⟩

private theorem RetiredStrict.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : RetiredStrict s t) (two : RetiredStrict t u)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t) : RetiredStrict s u := by
  refine ⟨fun i v found => ?_, fun i v z before after exited clean withdrawn => ?_⟩
  · obtain ⟨w, read⟩ := one.1 i v found
    exact two.1 i w read
  · obtain ⟨w, middle⟩ := one.1 i v before
    obtain ⟨flag, exit, withdrawal⟩ := one.2 i v w before middle exited clean withdrawn
    obtain ⟨flag', exit', withdrawal'⟩ := two.2 i w z middle after
      (exit ▸ UInt64.le_trans exited forward) flag
      (withdrawal ▸ UInt64.lt_of_lt_of_le withdrawn forward)
    exact ⟨flag', exit'.trans exit, withdrawal'.trans withdrawal⟩

/-- Every upgrade preserves strict retirement, including the direct upgrade to Izar. -/
private theorem RetiredStrict.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (ok : upgradeNext config checks s = .ok t)
    (delay : .izar ≤ t.val.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredStrict s.state t.val.state := by
  have frame := upgradeFrame_upgradeNext ok
  have epoch : getCurrentEpoch t.val.state = getCurrentEpoch s.state := by
    rw [getCurrentEpoch, getCurrentEpoch, frame.slot]
  by_cases cross : s.fork < .izar ∧ .izar ≤ t.val.fork
  · have pq : Fork.pq ≤ t.val.fork :=
      (upgradeNext_eq_pq_of_crossing ok cross.1 cross.2).2 ▸ Nat.le_refl _
    obtain ⟨state, sEq, -, size, each⟩ := upgradeNext_validators_of_pq ok pq
    have reads (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v) :
        ∃ w, t.val.state.validators.data[i]? = some w := by
      subst sEq
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      exact ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside size.1)⟩
    refine ⟨reads, fun i v w before after exited clean withdrawn => ?_⟩
    subst sEq
    obtain ⟨slashed, -, -, exit, withdraw⟩ := each i v w before after
    -- The legacy exit skips a validator withdrawable before the upgrade epoch.
    have same := legacyValidatorExit_withdrawn
      (withdrawable := getCurrentEpoch state + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
      (v := v) withdrawn
    have dates : w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
      by_cases legacy : IzarUpgrade.legacy v w = true
      · simp only [legacy, ↓reduceIte, same] at exit withdraw
        exact ⟨exit, withdraw⟩
      · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
        exact ⟨exit, withdraw⟩
    exact ⟨slashed.trans clean, dates.1, dates.2⟩
  · have none : s.fork < .izar → .izar ≤ t.val.fork → False := fun e l => cross ⟨e, l⟩
    have step := (CapStep.upgrade caps (fun e l => (none e l).elim) ok
      (fun e l => (none e l).elim)).1
    have uncrossed : IzarUncrossed s.fork t.val.fork := by
      by_cases late : Fork.izar ≤ s.fork
      · exact .inr late
      · exact .inl (Nat.lt_of_not_le fun l => none (Nat.lt_of_not_le late) l)
    refine ⟨fun i v found => ?_, fun i v w before after exited clean withdrawn => ?_⟩
    · obtain ⟨w, read, -⟩ := step.monotone i v found
      exact ⟨w, read⟩
    · exact step.retired ⟨delay, uncrossed⟩ i v w before after exited clean
        (UInt64.le_of_lt withdrawn)

private theorem RetiredStrict.upgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (delay : .izar ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processUpgrades config checks s = .ok t) : RetiredStrict s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have reaches : next.val.fork ≤ t.fork := processUpgrades_fork_le (forked := next.val) rest
    exact (RetiredStrict.upgrade caps nextOk fun pq => delay (Nat.le_trans pq reaches)).trans
      (ih next delay rest)
      (by
        rw [getCurrentEpoch, getCurrentEpoch, (upgradeFrame_upgradeNext nextOk).slot]
        exact UInt64.le_refl _)
  | case2 s notDue =>
    cases ok
    exact .refl _

/-- Upgrades that change the fork start with one that is due. -/
private theorem processUpgrades_due {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (moved : s.fork < t.fork) :
    upgradeDue config s = true := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due _ => exact due
  | case2 s notDue =>
    cases ok
    exact absurd moved (Nat.lt_irrefl _)

/-- A slot whose upgrades are due ends an epoch, so the epoch rises. -/
private theorem advanceSlot_epoch_lt_of_due {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (due : upgradeDue config ⟨f, t⟩ = true) :
    getCurrentEpoch s < getCurrentEpoch t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
  have epochs := nextSlot_epoch_of_boundary run.next_toNat due.1
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  change _ < run.next.toNat / _
  omega

/-- A slot with its upgrades keeps a retired validator, across the direct upgrade to Izar too.

The slot ends the preceding epoch.

A validator already retired before this slot is withdrawable strictly before the upgrade. -/
private theorem RetiredClean.slot {m last : ForkedBeaconState preset}
    {advanced : BeaconState preset m.fork} (caps : CapOrder preset)
    (slotOk : advanceSlot config checks m.state = .ok advanced)
    (upgrades : processUpgrades config checks ⟨m.fork, advanced⟩ = .ok last)
    (delay : .izar ≤ last.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredClean m.state last.state := by
  have reaches := processUpgrades_fork_le upgrades
  have slotStep := CapStep.advanceSlot (config := config) slotOk
  have slotDelay : .izar ≤ m.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
    fun pq => delay (Nat.le_trans pq reaches)
  by_cases cross : m.fork < .izar ∧ .izar ≤ last.fork
  · -- The slot that crosses ends an epoch, so a retired validator is strictly before it.
    have moved : m.fork < last.fork := Nat.lt_of_lt_of_le cross.1 cross.2
    have rising := advanceSlot_epoch_lt_of_due slotOk (processUpgrades_due upgrades moved)
    have strict := RetiredStrict.upgrades caps delay upgrades
    have upgradesEpoch : getCurrentEpoch advanced ≤ getCurrentEpoch last.state := by
      rw [getCurrentEpoch, getCurrentEpoch, processUpgrades_slot upgrades]
      exact UInt64.le_refl _
    refine ⟨UInt64.le_trans (UInt64.le_of_lt rising) upgradesEpoch, fun i v found => ?_,
      fun i v z before after exited clean withdrawn => ?_⟩
    · obtain ⟨w, read, -⟩ := slotStep.monotone i v found
      exact strict.1 i w read
    · obtain ⟨w, middle, -⟩ := slotStep.monotone i v before
      obtain ⟨flag, exit, withdrawal⟩ := slotStep.retired ⟨slotDelay, .refl _⟩ i v w before
        middle exited clean withdrawn
      obtain ⟨flag', exit', withdrawal'⟩ := strict.2 i w z middle after
        (exit ▸ UInt64.le_trans exited (UInt64.le_of_lt rising)) flag
        (withdrawal ▸ UInt64.lt_of_le_of_lt withdrawn rising)
      exact ⟨flag', exit'.trans exit, withdrawal'.trans withdrawal⟩
  · -- Without a crossing each part keeps a retired validator.
    have uncrossed : IzarUncrossed m.fork last.fork := by
      by_cases late : Fork.izar ≤ m.fork
      · exact .inr late
      · exact .inl (Nat.lt_of_not_le fun l => cross ⟨Nat.lt_of_not_le late, l⟩)
    exact (RetiredClean.of slotStep ⟨slotDelay, .refl _⟩).trans
      (RetiredClean.upgrades (s := ⟨m.fork, advanced⟩) caps ⟨delay, uncrossed⟩ upgrades)

private theorem RetiredClean.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset)
    (delay : .izar ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredClean s.state t.state := by
  induction run with
  | nil => exact .of (CapStep.refl (config := config) _) ⟨delay, .refl _⟩
  | snoc pre step ih =>
    have later := step.chainStep.fork_le
    refine (ih fun pq => delay (Nat.le_trans pq later)).trans ?_
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact .of (CapStep.processBlock caps blockRun.processedOk) ⟨delay, .refl _⟩
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact RetiredClean.slot caps slotOk upgrades delay

/-- Take an unslashed validator that has exited and is withdrawable.

It stays unslashed and both dates stay at most the current epoch.

The direct upgrade skips legacy validators withdrawable strictly before the fork.

A run reaches the fork through the preceding epoch’s last slot, so retirement is strict then.

From Izar the withdrawal delay must be positive. -/
theorem CapStep.run_retired_unslashed {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset)
    (delay : .izar ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (v w : Validator) (before : s.state.validators.data[i]? = some v)
    (after : t.state.validators.data[i]? = some w)
    (exited : v.exitEpoch ≤ getCurrentEpoch s.state) (clean : v.slashed = false)
    (withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s.state) :
    w.slashed = false ∧ w.exitEpoch ≤ getCurrentEpoch t.state ∧
      w.withdrawableEpoch ≤ getCurrentEpoch t.state := by
  have kept := RetiredClean.run run caps delay
  obtain ⟨flag, exit, withdrawal⟩ := kept.2.2 i v w before after exited clean withdrawn
  exact ⟨flag, exit ▸ UInt64.le_trans exited kept.1, withdrawal ▸ UInt64.le_trans withdrawn kept.1⟩

/-- Take an unslashed validator that has exited and is withdrawable.

It stays unslashed and keeps both dates even across the direct upgrade to Izar.

See `run_retired_unslashed` for the crossing argument.

From Izar the withdrawal delay must be positive. -/
theorem CapStep.run_retired {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset)
    (delay : .izar ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (v w : Validator) (before : s.state.validators.data[i]? = some v)
    (after : t.state.validators.data[i]? = some w)
    (exited : v.exitEpoch ≤ getCurrentEpoch s.state) (clean : v.slashed = false)
    (withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s.state) :
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch :=
  (RetiredClean.run run caps delay).2.2 i v w before after exited clean withdrawn

end Internal

end EthLib.Consensus
