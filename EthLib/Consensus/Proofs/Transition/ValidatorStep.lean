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
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
import EthLib.Consensus.Proofs.Transition.MassConsolidation.Caps
import EthLib.Consensus.Proofs.Transition.UpgradeThresholds
import EthLib.Consensus.Proofs.Transition.UpgradeThresholdCaps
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

/-- Before PQ the pointwise order of activation and exit has no exception. -/
private theorem activationExitOrder_of_lt_pq {f : Fork} {s : BeaconState preset f}
    (early : f < .pq)
    (ordered : ∀ v ∈ s.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.pq ≤ f ∧ PqUnqueuedExit config v)) :
    ActivationExitOrder s := fun v member =>
  (ordered v member).resolve_right fun escaped => absurd escaped.1 (Nat.not_le_of_lt early)

/-- At genesis, each validator's effective balance is at most the cap of its credentials. -/
theorem Genesis.effectiveBalance_capped {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    ∀ validator ∈ g.state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset g.fork validator := by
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
            (withdrawalMaxEffectiveBalance preset f v).toNat)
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

private theorem UnassignedEligibleBalance.transfer {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    (held : UnassignedEligibleBalance s) (same : t.validators.data = s.validators.data)
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v → v.activationEpoch = FAR_FUTURE_EPOCH →
      s.balances.data[i]? = some b → v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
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
    {xmssPubkey vrfRoot : Vector UInt8 36}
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

private theorem UnassignedEligibleBalance.setValidatorAt {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v w : Validator}
    (held : UnassignedEligibleBalance s) (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i w = .ok t)
    (kept : w.activationEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧
      w.effectiveBalance ≤ v.effectiveBalance ∧
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) ∧ w.slashed = false) :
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

private theorem queueForActivation_eligibility {f : Fork} {s : BeaconState preset f}
    {v w : Validator}
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (eligible : v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance)
    (ok : queueForActivation s v = .ok w) :
    w.effectiveBalance = v.effectiveBalance ∧ w.activationEpoch = v.activationEpoch ∧
      w.slashed = v.slashed ∧
      (w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance) := by
  unfold queueForActivation at ok
  split at ok
  · rename_i queued
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
    unfold isEligibleForActivationQueue at queued
    split at queued
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at queued
      exact UInt64.le_trans activation queued.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at queued
      exact UInt64.le_of_eq queued.2.symm
  · cases ok
    exact ⟨rfl, rfl, rfl, eligible⟩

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

private theorem ScheduledFree.transfer {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    (held : ScheduledFree s)
    (forward : getCurrentEpoch s ≤ getCurrentEpoch t)
    (same : t.validators.data = s.validators.data)
    (balances : ∀ (i : Nat) (v : Validator) (b : Gwei),
      s.validators.data[i]? = some v →
      (getCurrentEpoch s).toNat + 1 < v.activationEpoch.toNat →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH → s.balances.data[i]? = some b →
      v.effectiveBalance ≤ b →
      ∃ c, t.balances.data[i]? = some c ∧ v.effectiveBalance ≤ c) :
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

private theorem ScheduledFree.effective {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    (held : ScheduledFree s ((getCurrentEpoch s).toNat + 1))
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance) {cap : Gwei}
    (capOf : cap = v.effectiveBalance ∨ cap = withdrawalMaxEffectiveBalance preset f v)
    (scalar : updatedEffectiveBalance preset cap balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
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

private theorem ScheduledFree.setValidatorAt {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {w : Validator}
    (held : ScheduledFree s) (set : s.setValidatorAt i w = .ok t)
    (kept : getCurrentEpoch s < w.activationEpoch →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
        ((getCurrentEpoch s).toNat + 1 < w.activationEpoch.toNat →
          ∃ b, s.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b) ∧ w.slashed = false) :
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
    {xmssPubkey vrfRoot : Vector UInt8 36}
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

private theorem UnassignedEligibleBalance.effective {f : Fork}
    {s t : BeaconState preset f} {i : Nat} {v : Validator} {balance result : Gwei}
    (held : UnassignedEligibleBalance s)
    (aligned : preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (caps : ∀ v ∈ s.validators.data,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (found : getValidatorAt s i = .ok v) (read : getBalanceAt s i = .ok balance) {cap : Gwei}
    (capOf : cap = v.effectiveBalance ∨ cap = withdrawalMaxEffectiveBalance preset f v)
    (scalar : updatedEffectiveBalance preset cap balance v.effectiveBalance = .ok result)
    (set : s.setValidatorAt i { v with effectiveBalance := result } = .ok t) :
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

private theorem UnassignedEligibleBalance.withdrawals {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : UnassignedEligibleBalance s)
    (same : t.validators.data = s.validators.data)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (unwithdrawable : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → getCurrentEpoch s < v.withdrawableEpoch)
    (unqueued : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → ∀ electra : .pectra ≤ f,
        ∀ pending ∈ (s.pendingPartialWithdrawals electra).data,
          pending.validatorIndex.toNat ≠ i)
    (ok : processWithdrawals s capella payload = .ok t) : UnassignedEligibleBalance t := by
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
      delta.1.getD i 0 = 0 ∧ delta.2.getD i 0 = 0 := by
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
      Uint64.saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) b = b := by
    have unchanged : ∀ (ds : List (Array Gwei × Array Gwei)),
        (∀ d ∈ ds, d.1.getD i 0 = 0 ∧ d.2.getD i 0 = 0) →
        ds.foldl (fun balance delta =>
          Uint64.saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) b = b := by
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
      {deltas : Array Gwei × Array Gwei}
      (computed : getAttestationComponentDeltas s attestations = .ok deltas) :
      deltas.2.getD i 0 = 0 := by
    obtain ⟨_, _, _, _, _, _, entries⟩ :=
      getAttestationComponentDeltas_getD
        (BeaconState.RegistryWithinLimit.indexable (s.validators.bound early)) computed
    obtain ⟨eligible, tested, empty, _⟩ := entries i inside
    rw [equal, eligibleAtPosition_false (Nat.lt_trans before (by decide)) found ineligible]
      at tested
    exact (empty tested.symm).2
  have sourceZero : source.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp sourced
    exact component computed
  have targetZero : target.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp targeted
    exact component computed
  have headZero : head.2.getD i 0 = 0 := by
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp headed
    exact component computed
  have inactivityZero : inactivity.2.getD i 0 = 0 := by
    obtain ⟨_, leak, _, quiet, leaking⟩ := getInactivityPenaltyDeltas_getD_of_lt_altair
      before (BeaconState.RegistryWithinLimit.indexable (s.validators.bound early)) penalized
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

private theorem sync_member_not_unassigned {f : Fork} {s : BeaconState preset f}
    {altair : .altair ≤ f ∧ f < .pq} {members : Array ValidatorIndex}
    (mapped : (s.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey s) = .ok members)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v)
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      key ≠ v.pubkey) {member : ValidatorIndex} (named : member ∈ members.toList) :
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

private theorem sync_excluded_balance_not_lowered {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (ok : processSyncAggregate config checks s altair aggregate = .ok t)
    {i : Nat} {v : Validator} {b : Gwei}
    (found : s.validators.data[i]? = some v)
    (excluded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    (read : s.balances.data[i]? = some b) :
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

private theorem UnassignedEligibleBalance.sync {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : UnassignedEligibleBalance s)
    (excluded : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ≠ v.pubkey)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    UnassignedEligibleBalance t := by
  obtain ⟨_, shape⟩ := processSyncAggregate_eq ok
  apply held.transfer (by rw [shape])
  intro i v b found pending read low
  obtain ⟨c, located, raised⟩ :=
    sync_excluded_balance_not_lowered ok found (excluded i v found pending) read
  exact ⟨c, located, UInt64.le_trans low raised⟩

/-- Before PQ, ordered preset caps and retained compounding credentials make a cap monotone. -/
private theorem withdrawalMaxEffectiveBalance_mono {f h : Fork} {v w : Validator}
    (caps : CapOrder preset)
    (forks : f ≤ h) (early : h < .pq)
    (credentials : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true) :
    withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset h w := by
  have notPq : ¬Fork.pq ≤ h := Nat.not_le_of_lt early
  have notPq' : ¬Fork.pq ≤ f := fun pq => notPq (Nat.le_trans pq forks)
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  simp only [notPq, notPq', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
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

/-- A bound does not fall at a later fork, across the PQ upgrade too, while credentials stay.

From PQ the sweep threshold must stay too.

Before PQ the bound is the cap, which is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem capBoundAt_fork_mono {f h : Fork} {v w : Validator} (caps : CapOrder preset)
    (forks : f ≤ h) (same : w.withdrawalCredentials = v.withdrawalCredentials)
    (threshold : .pq ≤ f → w.sweepThreshold = v.sweepThreshold) :
    capBoundAt preset f v ≤ capBoundAt preset h w := by
  have kept := compounding_eq_of_credentials same
  by_cases late : Fork.pq ≤ h
  · have electra' : Fork.pectra ≤ h := Nat.le_trans (by decide) late
    by_cases compounding : hasCompoundingWithdrawalCredential v = true
    · rw [capBoundAt_of_pq late (kept ▸ compounding)]
      by_cases pq : Fork.pq ≤ f
      · have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) pq
        rw [capBoundAt_of_pq pq compounding]
        unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
          hasCompoundingWithdrawalCredential
        simp only [pq, late, electra, electra', decide_true, Bool.true_and, same, threshold pq]
        exact UInt64.le_refl _
      · have early := Nat.lt_of_not_le pq
        rw [capBoundAt_of_lt_pq early]
        have cap := UInt64.le_iff_toNat_le.mp (withdrawalMaxEffectiveBalance_le_capMaxAt caps f v
          fun late => absurd late pq)
        have activation := UInt64.le_iff_toNat_le.mp caps.activation
        have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
        have top : (capMaxAt preset f).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
          simp only [capMaxAt, pq, ↓reduceIte]
          split <;> omega
        exact UInt64.le_trans (UInt64.le_iff_toNat_le.mpr (Nat.le_trans cap top)) Std.right_le_max
    -- Without compounding credentials the cap is `MIN_ACTIVATION_BALANCE` from Electra on.
    · have other : hasCompoundingWithdrawalCredential v = false := by simpa using compounding
      rw [capBoundAt_of_not_compounding other, capBoundAt_of_not_compounding (kept ▸ other)]
      have activation := UInt64.le_iff_toNat_le.mp caps.activation
      rw [UInt64.le_iff_toNat_le]
      unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
      simp only [kept, other, late, electra', decide_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      split
      · exact Nat.le_refl _
      · exact activation
  · have early := Nat.lt_of_not_le late
    rw [capBoundAt_of_lt_pq early, capBoundAt_of_lt_pq (Nat.lt_of_le_of_lt forks early)]
    exact withdrawalMaxEffectiveBalance_mono caps forks early (by
      unfold hasCompoundingWithdrawalCredential
      rw [same]
      exact id)

/-- Before PQ the bound is the cap, so capped balances are within their caps. -/
private theorem capped_of_lt_pq {f : Fork} {s : BeaconState preset f} (early : f < .pq)
    (capped : EffectiveBalancesCapped s) :
    ∀ v ∈ s.validators.data, v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v :=
  fun v member => capBoundAt_of_lt_pq early v ▸ capped v member

/-- Balances within their caps are within their bounds. -/
private theorem capped_lift {f : Fork} {s : BeaconState preset f}
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v) :
    EffectiveBalancesCapped s :=
  fun v member => UInt64.le_trans (capped v member) (withdrawalMaxEffectiveBalance_le_capBoundAt v)

private theorem capped_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator}
    (capped : ∀ w ∈ s.validators.data,
      w.effectiveBalance ≤ capBoundAt preset f w)
    (bound : v.effectiveBalance ≤ capBoundAt preset f v)
    (ok : s.setValidatorAt i v = .ok t) :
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

private theorem property_of_key_provenance {f : Fork} {s : BeaconState preset f}
    (P : Validator → Prop)
    {keys : List Cryptography.Bls.BLSPubkey} (unique : PubkeysDistinct s)
    (assigned : ∀ key ∈ keys,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        P v) :
    ∀ key ∈ keys, ∀ (i : Nat) (v : Validator),
      s.validators.data[i]? = some v → v.pubkey = key →
      P v := by
  intro key member i v found equal
  obtain ⟨j, w, read, keyed, active⟩ := assigned key member
  obtain rfl := unique.index_eq found read (equal.trans keyed.symm)
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact active

private theorem UnassignedEligibleBalance.sync_of_provenance {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : UnassignedEligibleBalance s) (unique : PubkeysDistinct s)
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    UnassignedEligibleBalance t := by
  apply held.sync (ok := ok)
  intro i v found pending key member equal
  exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    unique assigned key member i v found equal.symm pending

private theorem ScheduledFree.sync {f : Fork}
    {s t : BeaconState preset f} {altair : .altair ≤ f ∧ f < .pq}
    {aggregate : SyncAggregate preset}
    (held : ScheduledFree s) (unique : PubkeysDistinct s)
    (bounded : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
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
    obtain ⟨_, _, _, _, raisedOk, written⟩ := processAttestationAltair_writes ok
    have flags (participation : EpochParticipation preset f) :
        PartialsAt reached (setEpochParticipation s
          (attestation.data.target.epoch == getCurrentEpoch s) participation) := by
      unfold setEpochParticipation
      split <;> exact held
    have paid := (flags _).increase raisedOk
    rw [written]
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

private theorem UnassignedEligibleBalance.withdrawals_of_provenance {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : UnassignedEligibleBalance s) (activation : ActivationExitOrder s)
    (exits : ExitsOrdered s) (partials : AssignedPartials s)
    (same : t.validators.data = s.validators.data)
    (before : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (ok : processWithdrawals s capella payload = .ok t) : UnassignedEligibleBalance t := by
  apply held.withdrawals same capped
    (fun i v found pending => by
      rw [unassigned_withdrawable_far activation exits found pending]
      exact before)
    (fun _ _ found pending electra entry member =>
      partials.excludes found pending electra entry member) ok

private theorem ScheduledFree.withdrawals {f : Fork}
    {s t : BeaconState preset f} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (held : ScheduledFree s) (activation : ActivationExitOrder s)
    (exits : ExitsOrdered s) (partials : PartialsAt True s)
    (same : t.validators.data = s.validators.data)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f v)
    (ok : processWithdrawals s capella payload = .ok t) : ScheduledFree t := by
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
    {v : Validator} {reached : Prop} (allowed : canRequest config s v = .ok true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (reached → v.activationEpoch ≤ getCurrentEpoch s) := by
  unfold canRequest at allowed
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

private theorem assigned_of_slashable {v : Validator} {epoch : Epoch}
    (slashable : isSlashableValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt slashable.1.2 slashable.2)
  rw [far] at less
  have bound := v.withdrawableEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.withdrawableEpoch.toNat at less
  omega

/-- From PQ, every validator that has not exited has an effective balance at most its own cap.

A validator has not exited when it has no exit epoch, or its exit epoch is after the current epoch.

An unregistered validator exits at the upgrade to PQ.

Its effective balance may stay above a cap that its credentials store (spec d6491af02).

So the exited validators are left out. -/
def LiveCapped {fork : Fork} (s : BeaconState preset fork) : Prop :=
  .pq ≤ fork → ∀ v ∈ s.validators.data,
    (v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.exitEpoch) →
    v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork v

structure CapStep (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  -- From PQ a compounding validator's bound is at least `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  capped : (∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset f v) →
    ∀ v ∈ t.validators.data, v.effectiveBalance ≤ capBoundAt preset h v
  monotone : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ capBoundAt preset f v ≤ capBoundAt preset h w
  forward : getCurrentEpoch s ≤ getCurrentEpoch t
  forks : f ≤ h
  proposers : h < .glamsterdam → AssignedProposers s → AssignedProposers t
  targets : h < .glamsterdam → AssignedTargets s → AssignedTargets t
  retired : (.pq ≤ h → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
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
  -- An assigned exit stays, unless the upgrade to PQ lowers it to the PQ fork epoch.
  frozen : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (w.exitEpoch = v.exitEpoch ∨ (.pq ≤ h ∧ w.exitEpoch = config.PQ_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true)
  -- An assigned exit stays assigned.
  unqueued : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    w.exitEpoch ≠ FAR_FUTURE_EPOCH
  -- From PQ, the validators that have not exited keep their effective balance under their cap.
  --
  -- A switch to compounding credentials raises a cap to the sweep threshold, which must be floored.
  live : MaxEffectiveBalancesAligned preset → CapOrder preset →
    (∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset f v) →
    SweepThresholdsFloored s → LiveCapped s → LiveCapped t
  -- From PQ, every sweep threshold stays at least `MIN_ACTIVATION_BALANCE`.
  floored : CapOrder preset → SweepThresholdsFloored s → SweepThresholdsFloored t
  -- From PQ, every sweep threshold stays at most `MAX_EFFECTIVE_BALANCE_PQ`.
  --
  -- The upgrade to PQ raises a threshold to an effective balance, which must be within its bound.
  bounded : CapOrder preset →
    (∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset f v) →
    SweepThresholdsBounded s → SweepThresholdsBounded t

theorem CapStep.refl {f : Fork} (s : BeaconState preset f) : CapStep config s s := by
  refine ⟨id, fun _ v found => ⟨v, found, UInt64.le_refl _⟩, UInt64.le_refl _,
    Nat.le_refl _, fun _ => id, fun _ => id, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ => id, fun _ => id,
    fun _ _ => id⟩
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
  capped := two.capped ∘ one.capped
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
      one.retired (fun pq => delay (Nat.le_trans pq two.forks)) i v w before middle assigned flag
        withdrawn
    obtain ⟨flag'', exit', withdrawal'⟩ := two.retired delay i w z middle after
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
  live aligned caps capped floored held :=
    two.live aligned caps (one.capped capped) (one.floored caps floored)
      (one.live aligned caps capped floored held)
  floored caps := two.floored caps ∘ one.floored caps
  bounded caps capped := two.bounded caps (one.capped capped) ∘ one.bounded caps capped

theorem CapStep.data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl)
    (slot : t.slot = s.slot := by rfl)
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    (targets : AssignedTargets s → AssignedTargets t := by
      intro held electra entry member index named
      exact ⟨_, (held electra entry member index named).choose_spec.1,
        (held electra entry member index named).choose_spec.2⟩) :
    CapStep config s t := by
  constructor
  · simpa only [same] using (id : (∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ capBoundAt preset f v) → _)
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
  · intro _ _ _ _ held pq v member live
    refine held pq v (same ▸ member) (live.imp_right fun later => ?_)
    rwa [getCurrentEpoch, slot] at later
  · intro _ held pq v member
    exact held pq v (same ▸ member)
  · intro _ _ held pq v member
    exact held pq v (same ▸ member)

private structure CapStepR (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop extends CapStep config s t where
  targetsAt : h < .glamsterdam → ∀ c, TargetsAt c s → TargetsAt c t
  targets := fun early held => (targetsAt early False held.at).old
  -- Without an upgrade no validator's own cap falls.
  --
  -- A switch to compounding credentials raises a cap to the sweep threshold, which must be floored.
  capRises : h ≤ f → CapOrder preset → SweepThresholdsFloored s →
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset h w

/-- A step that keeps every validator record keeps every cap. -/
private theorem capRises_of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data) :
    f ≤ f → CapOrder preset → SweepThresholdsFloored s →
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧
        withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  fun _ _ _ _ v found => ⟨v, same ▸ found, UInt64.le_refl _⟩

private theorem CapStepR.refl {f : Fork} (s : BeaconState preset f) : CapStepR config s s :=
  { CapStep.refl s with targetsAt := fun _ _ => id, capRises := capRises_of_data rfl }

private theorem CapStepR.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapStepR config s t) (two : CapStepR config t u) : CapStepR config s u :=
  { one.toCapStep.trans two.toCapStep with
    targetsAt := fun early c =>
      two.targetsAt early c ∘ one.targetsAt (Nat.lt_of_le_of_lt two.forks early) c
    capRises := fun back caps floored i v found => by
      have first : h ≤ f := Nat.le_trans two.forks back
      have second : k ≤ h := Nat.le_trans back one.forks
      obtain ⟨w, atW, le⟩ := one.capRises first caps floored i v found
      obtain ⟨x, atX, le'⟩ := two.capRises second caps (one.floored caps floored) i w atW
      exact ⟨x, atX, UInt64.le_trans le le'⟩ }

private theorem CapStepR.data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl)
    (slot : t.slot = s.slot := by rfl)
    (cache : t.proposerLookahead = s.proposerLookahead := by rfl)
    (targets : getCurrentEpoch s ≤ getCurrentEpoch t →
      ∀ c, TargetsAt c s → TargetsAt c t := by
      intro forward c held electra entry member index named
      obtain ⟨v, found, assigned, active⟩ := held electra entry member index named
      exact ⟨v, found, assigned, fun reach => UInt64.le_trans (active reach) forward⟩) :
    CapStepR config s t :=
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  { CapStep.data same slot cache (fun held => (targets forward False held.at).old) with
    targetsAt := fun _ => targets forward
    capRises := capRises_of_data same }

/-- A write of one validator is a cap step under the conditions of a write.

Its cap rises when its sweep threshold is floored, and its bound rises.

It keeps the sweep threshold. -/
private theorem CapStep.setValidatorAtOf {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator} (found : getValidatorAt s i = .ok v)
    (monotone : (.pq ≤ f → preset.MIN_ACTIVATION_BALANCE ≤ v.sweepThreshold) →
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w)
    (rises : capBoundAt preset f v ≤ capBoundAt preset f w)
    (bound : v.effectiveBalance ≤ capBoundAt preset f v →
      w.effectiveBalance ≤ capBoundAt preset f w)
    (ok : s.setValidatorAt i w = .ok t)
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat) := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    (assigned : f < .glamsterdam → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _ _; rfl)
    (retired : (.pq ≤ f → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (w.exitEpoch = v.exitEpoch ∨ (.pq ≤ f ∧ w.exitEpoch = config.PQ_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨.inl rfl, id⟩)
    (unqueued : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro assigned; simpa using assigned)
    -- The effective balance is not raised, or from PQ it is within the new cap.
    (effective : w.effectiveBalance ≤ v.effectiveBalance ∨
      (.pq ≤ f → w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w) := by
      first | exact .inl (UInt64.le_refl _) | exact .inl (by simp))
    -- A validator that has not exited after the write had not exited before it.
    (alive : w.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < w.exitEpoch →
      v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.exitEpoch := by
      intro h; first | exact h | simpa using h)
    -- Compounding credentials stay compounding, so the bound keeps its `max` from PQ.
    (keeps : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true := by
      intro compounding; first | exact compounding | simpa using compounding)
    -- The write keeps the sweep threshold.
    (threshold : w.sweepThreshold = v.sweepThreshold := by rfl) :
    CapStepR config s t := by
  refine {
    capped := ?_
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
    unqueued := ?_
    live := ?live
    floored := ?floored
    bounded := ?bounded }
  case live =>
    intro _ _ _ floor held pq u member live
    have before := mem_of_getValidatorAt found
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    have epoch : getCurrentEpoch (s.putValidator i inside w) = getCurrentEpoch s := rfl
    rw [epoch] at live
    rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
    · exact held pq u old live
    · rcases effective with lower | within
      · exact UInt64.le_trans lower (UInt64.le_trans (held pq v before (alive live))
          (monotone fun late => floor late v before))
      · exact within pq
  case floored =>
    intro _ held pq u member
    have before := mem_of_getValidatorAt found
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
    · exact held pq u old
    · rw [threshold]
      exact held pq v before
  case bounded =>
    intro _ _ held pq u member
    have before := mem_of_getValidatorAt found
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
    · exact held pq u old
    · rw [threshold]
      exact held pq v before
  · intro capped
    exact capped_setValidatorAt capped (bound (capped v (mem_of_getValidatorAt found))) ok
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    have read := getValidatorAt_eq_ok_iff.mp found
    intro j old located
    by_cases eq : j = i
    · subst j
      rw [read, Option.some.injEq] at located
      subst old
      exact ⟨w, by simp [BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set], rises⟩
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
      exact retired delay assigned flag withdrawn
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
    intro _ _ floor j old located
    have before := mem_of_getValidatorAt found
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
    have read := getValidatorAt_eq_ok_iff.mp found
    by_cases eq : j = i
    · subst j
      rw [read, Option.some.injEq] at located
      subst old
      exact ⟨w, by simp [BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set], monotone fun late => floor late v before⟩
    · refine ⟨old, ?_, UInt64.le_refl _⟩
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using located

/-- A write of one validator whose cap rises is a cap step under the conditions of a write.

It keeps the sweep threshold. -/
private theorem CapStep.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator} (found : getValidatorAt s i = .ok v)
    (monotone : withdrawalMaxEffectiveBalance preset f v ≤
      withdrawalMaxEffectiveBalance preset f w)
    (bound : v.effectiveBalance ≤ capBoundAt preset f v →
      w.effectiveBalance ≤ capBoundAt preset f w)
    (ok : s.setValidatorAt i w = .ok t)
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat) := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    (assigned : f < .glamsterdam → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _ _; rfl)
    (retired : (.pq ≤ f → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (w.exitEpoch = v.exitEpoch ∨ (.pq ≤ f ∧ w.exitEpoch = config.PQ_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨.inl rfl, id⟩)
    (unqueued : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro assigned; simpa using assigned)
    -- The effective balance is not raised, or from PQ it is within the new cap.
    (effective : w.effectiveBalance ≤ v.effectiveBalance ∨
      (.pq ≤ f → w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w) := by
      first | exact .inl (UInt64.le_refl _) | exact .inl (by simp))
    -- A validator that has not exited after the write had not exited before it.
    (alive : w.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < w.exitEpoch →
      v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.exitEpoch := by
      intro h; first | exact h | simpa using h)
    -- Compounding credentials stay compounding, so the bound keeps its `max` from PQ.
    (keeps : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true := by
      intro compounding; first | exact compounding | simpa using compounding)
    -- The write keeps the sweep threshold.
    (threshold : w.sweepThreshold = v.sweepThreshold := by rfl) :
    CapStepR config s t :=
  CapStep.setValidatorAtOf found (fun _ => monotone) (capBoundAt_mono monotone keeps) bound ok
    kept newly assigned retired frozen unqueued effective alive keeps threshold

private theorem CapStep.setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator} (found : getValidator s i = .ok v)
    (monotone : withdrawalMaxEffectiveBalance preset f v ≤
      withdrawalMaxEffectiveBalance preset f w)
    (bound : v.effectiveBalance ≤ capBoundAt preset f v →
      w.effectiveBalance ≤ capBoundAt preset f w)
    (ok : s.setValidator i w = .ok t)
    (kept : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, by assumption, rfl⟩)
    (newly : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        ((getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat) := by
      intro _ unslashed slashed
      exact Bool.noConfusion (unslashed.symm.trans slashed))
    (assigned : f < .glamsterdam → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      w.activationEpoch = v.activationEpoch := by intro _ _; rfl)
    (retired : (.pq ≤ f → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
      v.withdrawableEpoch ≤ getCurrentEpoch s →
      w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
      intros; exact ⟨by assumption, rfl, rfl⟩)
    (frozen : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (w.exitEpoch = v.exitEpoch ∨ (.pq ≤ f ∧ w.exitEpoch = config.PQ_FORK_EPOCH)) ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
      intro _; exact ⟨.inl rfl, id⟩)
    (unqueued : v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro assigned; simpa using assigned)
    -- The effective balance is not raised, or from PQ it is within the new cap.
    (effective : w.effectiveBalance ≤ v.effectiveBalance ∨
      (.pq ≤ f → w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f w) := by
      first | exact .inl (UInt64.le_refl _) | exact .inl (by simp))
    -- A validator that has not exited after the write had not exited before it.
    (alive : w.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < w.exitEpoch →
      v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch s < v.exitEpoch := by
      intro h; first | exact h | simpa using h)
    -- Compounding credentials stay compounding, so the bound keeps its `max` from PQ.
    (keeps : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true := by
      intro compounding; first | exact compounding | simpa using compounding)
    -- The write keeps the sweep threshold.
    (threshold : w.sweepThreshold = v.sweepThreshold := by rfl) :
    CapStepR config s t :=
  CapStep.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) monotone bound
    (by rwa [← setValidator_eq_setValidatorAt]) kept newly assigned retired frozen unqueued
    effective alive keeps threshold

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
    {electra : .pectra ≤ f} (early : f < .pq) (candidate : Nat → Bool)
    (sources : AssignedTargets s) (ok : processPendingConsolidations s electra = .ok t) :
    ∀ j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j := by
  obtain ⟨result, passed, balances, _⟩ := processPendingConsolidations_pass ok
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
  have output := (composed.2 rfl).2
  intro j
  simpa only [preKeyCharge, balances, (composed.2 rfl).1,
    (processPendingConsolidations_kept ok).1.1 early] using output j

/-- Record writes compare only the live reserve or its permanent assignment charge. -/
private theorem preKeyCharge_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {i : Nat} {v w : Validator}
    (found : getValidatorAt s i = .ok v) (set : s.setValidatorAt i w = .ok t)
    (effective : w.effectiveBalance = v.effectiveBalance)
    (cap : withdrawalMaxEffectiveBalance preset f w = withdrawalMaxEffectiveBalance preset f v)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (reserve : v.activationEpoch = FAR_FUTURE_EPOCH →
      w.activationEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ v.effectiveBalance) :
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
  · have same := (exitQueue_validators_removed queue).1
    have cache : queued.proposerLookahead = s.proposerLookahead := by
      obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (CapStepR.data (s := s) (t := removeValidatorPqRegistration s i)).trans <|
        (CapStepR.data (congrArg (·.data) same) (frame_exitQueue queue).slot cache
        (by obtain ⟨_, _, rfl⟩ := exitQueue_eq queue; exact fun _ _ => id)).trans
        (CapStep.setValidator (v := v)
          (by rw [getValidator_of_validators_eq same]; exact found)
          (by exact UInt64.le_refl _) (by exact id) set
          (fun _ assigned => False.elim (assigned unassigned))
          (alive := fun _ => .inl unassigned)
          (retired := by
            intro _ assigned _ _
            have later := exitQueue_lt_removed queue
            have epochSame := (frame_exitQueue queue).slot
            have bound := UInt64.le_iff_toNat_le.mp assigned
            rw [getCurrentEpoch, epochSame, ← getCurrentEpoch, unassigned] at bound
            rw [getCurrentEpoch_removeValidatorPqRegistration] at bound
            have limit := epoch.toNat_lt
            change 18446744073709551615 ≤ _ at bound
            omega)
          (frozen := fun assigned => False.elim (assigned unassigned))
          (unqueued := fun assigned => False.elim (assigned unassigned)))
    · intro held
      have balances : queued.balances = s.balances := by
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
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
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      obtain ⟨old, read, assigned, active⟩ := held witness entry
        (by simpa [BeaconState.putValidator, queueSame] using member)
      have epochSame : getCurrentEpoch queued = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_exitQueue queue).slot]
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
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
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
        obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
        rfl
      have middle := held.transfer (t := queued)
        (by simp only [getCurrentEpoch, (frame_exitQueue queue).slot, UInt64.le_refl])
        (congrArg (·.data) same)
        (fun _ _ b _ _ _ read low => ⟨b, by rw [balances]; exact read, low⟩)
      exact middle.setValidatorAt_kept
        (i := i.toNat) (v := v)
        (w := { v with exitEpoch := epoch, withdrawableEpoch := withdrawal })
        (by rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]; exact found)
        (by rwa [← setValidator_eq_setValidatorAt]) rfl rfl rfl

private theorem CapStep.slash {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (slashable : ∀ v, getValidator s i = .ok v →
      isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator config s i whistleblower = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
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
    (CapStep.setValidator found (by exact UInt64.le_refl _) (by exact id) set
      (unqueued := fun assigned => assigned)
      (fun slashed _ => Bool.noConfusion (slashed.symm.trans unslashed))
      (fun delay _ _ => ⟨assigned delay, by
        have sum := Base.Uint64.addChecked_ok_iff.mp summed
        have epoch : getCurrentEpoch exitedState = getCurrentEpoch s := by
          rw [getCurrentEpoch, getCurrentEpoch, (frame_initiateValidatorExit exited).slot]
        change (getCurrentEpoch exitedState).toNat + _ ≤
          (max v.withdrawableEpoch withdrawal).toNat
        rw [epoch, UInt64.toNat_max]
        omega⟩)
      (retired := by
        intro _ assigned flag withdrawn
        have epochSame : getCurrentEpoch exitedState = getCurrentEpoch s := by
          rw [getCurrentEpoch, getCurrentEpoch, (frame_initiateValidatorExit exited).slot]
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
            have later := exitQueue_lt_removed queue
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
    {xmssPubkey vrfRoot : Vector UInt8 36}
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
    have funded : (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat ≤
        amount.toNat := by
      change (min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) _).toNat ≤ amount.toNat
      rw [UInt64.toNat_min]
      apply (Nat.min_le_left _ _).trans
      exact UInt64.le_iff_toNat_le.mp (UInt64.sub_le (Base.Uint64.mod_le _ _))
    simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, ↓reduceIte, Option.map_some, Option.getD_some]
    split
    · change max (getValidatorFromDeposit preset f key credentials amount).effectiveBalance.toNat
        (min amount.toNat _) ≤ _
      omega
    · omega
  · simp only [preKeyCharge, validators, balances, Array.getElem?_push,
      sizes, equal, ↓reduceIte, Nat.add_zero, Nat.le_refl]

private theorem CapStep.add {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey vrfRoot : Vector UInt8 36}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount xmssPubkey vrfRoot = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) := by
  have data := addValidatorToRegistry_validators_eq_push ok
  have partials : t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
    unfold addValidatorToRegistry at ok
    split at ok
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
        pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
      rfl
    · split at ok <;> cases ok
      rfl
  have forward : getCurrentEpoch s ≤ getCurrentEpoch t := by
    rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  refine ⟨?_, (fun matched held => held.add matched ok), fun _ held =>
    held.transfer (.append data) forward (fun _ _ member => partials ▸ member)⟩
  refine {
    capped := ?_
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
    unqueued := ?_
    live := ?live
    floored := ?floored
    bounded := ?bounded }
  case live =>
    -- A new validator starts within its own cap.
    intro _ _ _ _ held pq v member alive
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · rw [getCurrentEpoch, addValidatorToRegistry_slot ok] at alive
      exact held pq v old alive
    · unfold getValidatorFromDeposit
      exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; exact Nat.min_le_right _ _)
  case bounded =>
    -- From PQ a new validator takes the sweep threshold `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    intro caps _ held pq v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact held pq v old
    · show (if .pq ≤ f then preset.MAX_EFFECTIVE_BALANCE_ELECTRA else 0) ≤
        preset.MAX_EFFECTIVE_BALANCE_PQ
      simp only [pq, ↓reduceIte]
      exact caps.pq
  case floored =>
    -- From PQ a new validator takes the sweep threshold `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    intro caps held pq v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact held pq v old
    · show preset.MIN_ACTIVATION_BALANCE ≤
        (if .pq ≤ f then preset.MAX_EFFECTIVE_BALANCE_ELECTRA else 0)
      simp only [pq, ↓reduceIte]
      exact caps.compounding
  · intro capped v member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact capped v old
    · unfold getValidatorFromDeposit
      exact UInt64.le_trans
        (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; exact Nat.min_le_right _ _))
        (withdrawalMaxEffectiveBalance_le_capBoundAt _)
  · intro i v found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    refine ⟨v, ?_, UInt64.le_refl _⟩
    simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using found
  · rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact UInt64.le_refl _
  · exact Nat.le_refl _
  · have cache : t.proposerLookahead = s.proposerLookahead := by
      unfold addValidatorToRegistry at ok
      split at ok
      · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
          pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
        rfl
      · split at ok
        · cases ok; rfl
        · cases ok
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
      simp [getValidatorFromDeposit] at slashed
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
      unfold addValidatorToRegistry at ok
      split at ok
      · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
          pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
        rfl
      · split at ok <;> cases ok
        rfl
    intro _ _ held
    exact held.transfer (.append data) forward (fun _ _ member => queue ▸ member)
  case capRises =>
    intro _ _ _ i v before
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    exact ⟨v, by simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before,
      UInt64.le_refl _⟩

/-- A validator added at the end of the registry raises no balance but its own, from zero. -/
private theorem preKeyCharge_add_growth {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey vrfRoot : Vector UInt8 36}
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
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {xmssPubkey vrfRoot : Vector UInt8 36}
    {index : ValidatorIndex} {validator : Validator} {withdrawable : Epoch} (pq : .pq ≤ f)
    (pushed : added.validators.data = s.validators.data.push
      (getValidatorFromDeposit preset f key credentials amount xmssPubkey vrfRoot))
    (atEnd : index.toNat = s.validators.data.size)
    (read : getValidator added index = .ok validator)
    (sum : Base.Uint64.addChecked (getCurrentEpoch added)
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawable)
    (set : added.setValidator index { validator with
      exitEpoch := getCurrentEpoch added, withdrawableEpoch := withdrawable } = .ok t) :
    CapStepR config added t ∧
      (UnassignedEligibleBalance added → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c added → PartialsAt c t) ∧
      (ScheduledFree added → ScheduledFree t) ∧
      (∀ candidate j, preKeyCharge candidate t j ≤ preKeyCharge candidate added j) ∧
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
      (UInt64.le_refl _) id set
    (fun flag => absurd (slashed.symm.trans flag) (by decide))
    (retired := fun delay late _ _ => ?_)
    (frozen := fun far => absurd exit far) (unqueued := fun far => absurd exit far)
    (alive := fun _ => .inl exit),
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

private theorem preKeyCharge_deposit_growth {f : Fork} {s t : BeaconState preset f}
    (candidate : Nat → Bool) {deposit : PendingDeposit} (matched : BalancesMatch s)
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    ∀ j, ((s.balances.data[j]?.map UInt64.toNat).getD 0) ≤
        ((t.balances.data[j]?.map UInt64.toNat).getD 0) ∧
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

private theorem CapStep.applyDeposit {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (ok : Consensus.applyDeposit config checks s key credentials amount signature = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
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

private theorem CapStepR.processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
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
      queued.sweepThreshold = v.sweepThreshold := by
    unfold queueForActivation at queue
    split at queue
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at queue
      obtain ⟨_, _, rfl⟩ := queue
      exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
    · cases queue; exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨epoch, same, records, threshold⟩ := preserved
  have cap : withdrawalMaxEffectiveBalance preset f queued =
      withdrawalMaxEffectiveBalance preset f v := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [same.2, threshold]
  have first := CapStep.setValidatorAt (config := config) found
    (by rw [cap]; exact UInt64.le_refl _)
    (by rw [same.1, capBoundAt_congr cap (compounding_eq_of_credentials same.2)]; exact id) set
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
    (effective := .inl (UInt64.le_of_eq same.1))
    (alive := fun live => records.2.1 ▸ live)
    (keeps := fun compound => (compounding_eq_of_credentials same.2).trans compound)
    (threshold := threshold)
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
  refine ⟨CapStep.setValidator found (by exact UInt64.le_refl _) (by exact id) set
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

private theorem CapStep.registryElectra {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {i : Nat}
    (ok : updateRegistryEntryElectra config epoch s i = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s →
        ScheduledFree s → ScheduledFree t) := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    refine ⟨CapStep.setValidatorAt found (by exact UInt64.le_refl _)
      (by exact id) set, ?_, (fun _ held =>
        held.transfer (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
          (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)), ?_,
      fun _ _ held => held.setValidatorAt_kept found set rfl rfl rfl⟩
    · intro activation held
      apply held.setValidatorAt found set
      intro pending
      obtain ⟨_, _, unslashed⟩ := held i v (getValidatorAt_eq_ok_iff.mp found) pending
      refine ⟨pending, UInt64.le_refl _, fun _ => ?_, unslashed⟩
      have queued : isEligibleForActivationQueue preset f v = true := by assumption
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queued
      split at queued
      · exact UInt64.le_trans activation (of_decide_eq_true queued.2)
      · exact UInt64.le_of_eq (beq_iff_eq.mp queued.2).symm
    · intro _ _ candidate
      exact preKeyCharge_setValidatorAt candidate found set rfl rfl id
        (fun pending assigned => (assigned pending).elim)
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact ⟨(CapStepR.exit exited).1, (fun _ => (CapStepR.exit exited).2.1),
      (CapStepR.exit (config := config) exited).2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.1,
      fun _ _ => (CapStepR.exit (config := config) exited).2.2.2.2⟩
  split at ok
  · rename_i activating
    -- The pass activates an eligible validator, at every fork.
    have eligible := activating
    have set := liftAccessor_ok.mp ok
    refine ⟨CapStep.setValidatorAt found (by exact UInt64.le_refl _) (by exact id) set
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
  · cases ok; exact ⟨CapStepR.refl _, fun _ => id, fun _ => id, fun _ _ _ _ => Nat.le_refl _,
      fun _ _ => id⟩

private theorem CapStepR.registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) :
    CapStepR config s t ∧
      (f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      (.pectra ≤ f → f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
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
      Nat.lt_of_le_of_lt (middle.validators.bound before) (UInt64.toNat_lt _)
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

private theorem CapStep.excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch = FAR_FUTURE_EPOCH →
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE) →
        UnassignedEligibleBalance t) ∧
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals ∧
      (ScheduledFree s →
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

/-- From Electra, switching a validator's credential prefix to compounding never lowers its cap.

From PQ that holds for a source without compounding credentials.

Its cap is the activation balance before the switch. -/
private theorem cap_le_switched {f : Fork} (caps : CapOrder preset) (electra : .pectra ≤ f)
    {v : Validator} (path : ¬(.pq ≤ f ∧ hasCompoundingWithdrawalCredential v = true))
    (floor : .pq ≤ f → preset.MIN_ACTIVATION_BALANCE ≤ v.sweepThreshold) :
    withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } := by
  have order := UInt64.le_iff_toNat_le.mp caps.compounding
  have switched : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = true := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  rw [UInt64.le_iff_toNat_le]
  by_cases pq : Fork.pq ≤ f
  · have plain : hasCompoundingWithdrawalCredential v = false := by
      cases h : hasCompoundingWithdrawalCredential v
      · rfl
      · exact absurd ⟨pq, h⟩ path
    unfold withdrawalMaxEffectiveBalance
    rw [switched, plain]
    simp only [decide_eq_true pq, Bool.and_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, electra, getMaxEffectiveBalance, plain]
    exact UInt64.le_iff_toNat_le.mp (floor pq)
  · have notPq : decide (Fork.pq ≤ f) = false := decide_eq_false pq
    unfold withdrawalMaxEffectiveBalance
    simp only [notPq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, electra,
      getMaxEffectiveBalance, switched]
    split
    · exact Nat.le_refl _
    · exact order

/-- From Electra, the bound of a validator does not fall when it switches to compounding.

From PQ the source has no compounding credentials, so its bound is `MIN_ACTIVATION_BALANCE`.

A compounding bound from PQ is at least `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem capBound_le_switched {f : Fork} (caps : CapOrder preset) (electra : .pectra ≤ f)
    {v : Validator} (path : ¬(.pq ≤ f ∧ hasCompoundingWithdrawalCredential v = true)) :
    capBoundAt preset f v ≤ capBoundAt preset f
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } := by
  have switched : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = true := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  by_cases pq : Fork.pq ≤ f
  · have plain : hasCompoundingWithdrawalCredential v = false := by
      cases h : hasCompoundingWithdrawalCredential v
      · rfl
      · exact absurd ⟨pq, h⟩ path
    rw [capBoundAt_of_not_compounding plain, capBoundAt_of_pq pq switched]
    have low : withdrawalMaxEffectiveBalance preset f v = preset.MIN_ACTIVATION_BALANCE := by
      unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
      simp only [plain, Bool.and_false, Bool.false_eq_true, ↓reduceIte, electra]
    rw [low]
    exact UInt64.le_trans caps.compounding Std.right_le_max
  · have early := Nat.lt_of_not_le pq
    rw [capBoundAt_of_lt_pq early, capBoundAt_of_lt_pq early]
    exact cap_le_switched caps electra path fun late => absurd late pq

private theorem CapStep.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (caps : CapOrder preset)
    (ok : switchToCompoundingValidator s electra i = .ok t)
    (first : ∀ v, s.validators.data[i.toNat]? = some v →
      hasCompoundingWithdrawalCredential v = false)
    (unassigned : ∀ v, s.validators.data[i.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s →
        (∀ v, s.validators.data[i.toNat]? = some v →
          v.activationEpoch ≠ FAR_FUTURE_EPOCH) → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      ((∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) → ∀ candidate j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (ScheduledFree s → (∀ v, s.validators.data[i.toNat]? = some v →
        v.activationEpoch ≤ getCurrentEpoch s) → ScheduledFree t) := by
  obtain ⟨run, after⟩ := switchToCompoundingValidator_steps ok
  have found := run.validatorOk
  have electraPath : ¬(.pq ≤ f ∧ hasCompoundingWithdrawalCredential run.validator = true) := by
    rw [first _ (getValidator_eq_ok_iff.mp found)]
    simp
  have set := run.switchedOk
  have queued : queueExcessActiveBalance run.switched electra i = .ok t := by
    rw [after]
    exact run.queuedOk
  -- Name the record that the switch reads and the state with the new credentials.
  generalize run.validator = v at found set electraPath
  generalize run.switched = middle at set queued
  -- The switch writes the compounding prefix into byte 0.
  have switched : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials :=
          v.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } = true := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  obtain ⟨cap, funding, partials, scheduled⟩ := CapStep.excess (config := config) queued
  have step : CapStepR config s t := by
    have foundAt := found
    rw [getValidator_eq_getValidatorAt] at foundAt
    have setAt := set
    rw [setValidator_eq_setValidatorAt] at setAt
    -- From PQ the switch raises the cap to the sweep threshold, which is floored.
    exact CapStepR.trans (CapStep.setValidatorAtOf foundAt
      (cap_le_switched caps electra electraPath) (capBound_le_switched caps electra electraPath)
      (fun bound => UInt64.le_trans bound (capBound_le_switched caps electra electraPath)) setAt
      (frozen := fun assigned => False.elim (assigned (unassigned v
        (getValidator_eq_ok_iff.mp found))))
      (unqueued := fun assigned => False.elim (assigned (unassigned v
        (getValidator_eq_ok_iff.mp found))))
      (keeps := fun _ => switched)) cap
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

private theorem CapStepR.setExecutionCredentials {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} {address : ExecutionAddress}
    (found : getValidatorAt s i = .ok v)
    (set : s.setValidatorAt i
      { v with withdrawalCredentials := executionCredentials address } = .ok t)
    (bls : v.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  have before : hasCompoundingWithdrawalCredential v = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls,
      BLS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have after : hasCompoundingWithdrawalCredential
      { v with withdrawalCredentials := executionCredentials address } = false := by
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      executionCredentials_prefix, ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  have cap : withdrawalMaxEffectiveBalance preset f
      { v with withdrawalCredentials := executionCredentials address } =
      withdrawalMaxEffectiveBalance preset f v := by
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, before, after,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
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
  · apply CapStep.setValidatorAt found (UInt64.le_of_eq cap.symm) ?_ set
      (frozen := fun _ => ⟨.inl rfl, fun compound => Bool.noConfusion (after.symm.trans compound)⟩)
      (keeps := fun compound => Bool.noConfusion (before.symm.trans compound))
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
  exact CapStepR.setExecutionCredentials
    (by simpa only [getValidator_eq_getValidatorAt] using run.validatorOk)
    (by simpa only [setValidator_eq_setValidatorAt] using run.nextOk) run.blsPrefix

private theorem CapStep.consolidate {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (sourceAssigned : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (sourceActive : source.activationEpoch ≤ getCurrentEpoch s)
    (target : ∃ v, s.validators.data[targetIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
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
      (CapStep.setValidator read (by exact UInt64.le_refl _) (by exact id) set
        (fun _ assigned => False.elim (assigned far))
        (unqueued := fun assigned => False.elim (assigned far))
        (alive := fun _ => .inl far)
        (retired := by
          intro _ assigned _ _
          have sourceEpoch : getCurrentEpoch churned = getCurrentEpoch s := by
            rw [getCurrentEpoch, getCurrentEpoch,
              (frame_computeConsolidationEpochAndUpdateChurn churn).slot]
          have bound := UInt64.le_iff_toNat_le.mp assigned
          rw [sourceEpoch, far] at bound
          obtain ⟨run, -⟩ := computeConsolidationEpochAndUpdateChurn_steps churn
          have checked := computeActivationExitEpoch_ok_iff.mp run.firstEpochOk
          have limit := run.firstEpoch.toNat_lt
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

private theorem CapStepR.consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (caps : CapOrder preset)
    (ok : processConsolidationRequest config s electra request = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, target, accepted, queued⟩
  · exact ⟨CapStepR.refl _, id, fun _ => id, fun _ _ => Nat.le_refl _, id⟩
  · have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
    have read {v} (found : s.validators.data[index.toNat]? = some v) : v = validator :=
      Option.some.inj (found.symm.trans switch.found)
    have first : hasCompoundingWithdrawalCredential validator = false := by
      have eth1 := valid.1.1.2
      simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
      simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
        ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
    obtain ⟨step, retained, partials, charge, scheduled⟩ := CapStep.compounding caps switched
      (fun _ found => read found ▸ first) (fun _ found => read found ▸ valid.2)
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

private theorem CapStep.partialWithdrawal {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra i v amount owed = .ok t) :
    CapStepR config s t ∧
      (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s →
        (∃ w, s.validators.data[i.toNat]? = some w ∧
          w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ (c → w.activationEpoch ≤ getCurrentEpoch s)) →
        PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨middle, _⟩, churned, _, _, pending, appended, rfl⟩ := ok
    have validators := (computeExitEpochAndUpdateChurn_earliest churned).2.1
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
  · cases ok; exact ⟨CapStepR.refl _, id, fun _ held _ => held, fun _ _ => Nat.le_refl _, id⟩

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

private theorem CapStep.requests {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (caps : CapOrder preset)
    (ok : processExecutionRequests config s body electra = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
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
    (early : f < .glamsterdam)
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
    simpa only [increaseBalance_validators run.raisedOk, Option.getD_none] using read) run.lastOk
  rw [result, run.result_eq_last_of_lt_gloas early]
  intro i
  have down := preKeyCharge_decrease candidate run.loweredOk i
  have markedCharge := markCharge i
  have exitedCharge := (CapStepR.exit run.exitedOk).2.2.2.1 candidate i
  rw [second i, first i]
  exact down.trans (markedCharge.trans exitedCharge)

private theorem CapStepR.proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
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

private theorem CapStep.attesterSlashing_of {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (R : BeaconState preset f → BeaconState preset f → Prop)
    (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (each : ∀ {a b : BeaconState preset f} {index : ValidatorIndex},
      (∀ v, getValidator a index = .ok v →
        isSlashableValidator v (getCurrentEpoch a) = true) →
      slashValidator config a index none = .ok b → R a b)
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧ R s t := by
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

private theorem CapStepR.attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledFree s → ScheduledFree t) := by
  have whole := CapStep.attesterSlashing_of
    (fun a b => CapStepR config a b ∧
      (f < .glamsterdam → AssignedProposers a → ∀ candidate i,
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

private theorem preKeyCharge_sync {f : Fork} {s t : BeaconState preset f}
    {altair : .altair ≤ f ∧ f < .pq} {aggregate : SyncAggregate preset}
    (candidate : Nat → Bool) (matched : BalancesMatch s)
    (assigned : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.pubkey = key →
        v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (proposers : AssignedProposers s)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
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

private theorem CapStep.withdrawals {f : Fork} {s t : BeaconState preset f}
    {capella : .shapella ≤ f} {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (early : f < .glamsterdam)
    (ok : processWithdrawals s capella payload = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.validators.data = s.validators.data ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → ScheduledFree s → ScheduledFree t) := by
  obtain ⟨expected, _, _, applied⟩ := processWithdrawals_expected early ok
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (∀ c, PartialsAt c a → PartialsAt c b) ∧ b.validators.data = a.validators.data ∧
    (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i)
  have kept : R s t := by
    apply applyExpectedWithdrawals_of_updates R
      (fun a => ⟨CapStepR.refl a, fun _ => id, rfl, fun _ _ => Nat.le_refl _⟩)
      (fun one two => ⟨one.1.trans two.1, fun c => two.2.1 c ∘ one.2.1 c,
        two.2.2.1.trans one.2.2.1,
        fun candidate i => (two.2.2.2 candidate i).trans (one.2.2.2 candidate i)⟩)
      (fun withdrawn => by
        obtain ⟨-, ⟨named, -⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases withdrawn
        · exact absurd named.1 (Nat.not_le_of_lt early)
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
  exact ⟨kept.1, kept.2.1, fun activation exits partials before capped held =>
    held.withdrawals_of_provenance activation exits partials kept.2.2.1 before
      (capped_of_lt_pq (Nat.lt_trans early (by decide)) capped) ok,
    kept.2.2.1, kept.2.2.2, fun activation exits partials capped held =>
      held.withdrawals activation exits partials kept.2.2.1
        (capped_of_lt_pq (Nat.lt_trans early (by decide)) capped) ok⟩

private theorem CapStep.execution {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    {bellatrix : .bellatrix ≤ f}
    (early : f < .glamsterdam)
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    CapStepR config s t ∧ (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.validators.data = s.validators.data ∧ t.slot = s.slot ∧
      (∀ candidate i, preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ActivationExitOrder s → ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → ScheduledFree s → ScheduledFree t) := by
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
      · exact one.1.capped capped
      · exact one.2.2.2.2.1 activation exits partials before capped held
    · intro activation exits partials capped held
      apply two.2.2.2.2.2.2
      · simpa only [ActivationExitOrder, one.2.2.1] using activation
      · simpa only [ExitsOrdered, one.2.2.1] using exits
      · exact one.2.1 True partials
      · exact one.1.capped capped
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

private theorem CapStepR.block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t) :
    CapStepR config s t ∧
      (f < .glamsterdam → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam → ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (.pectra ≤ f → f < .glamsterdam → AssignedProposers s →
        BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (f < .glamsterdam → ActivationExitOrder s → ExitsOrdered s → PartialsAt True s →
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        ScheduledFree s → ScheduledFree t) := by
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators)
      (slot : b.slot = a.slot) (cache : b.proposerLookahead = a.proposerLookahead)
      (queue : b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := CapStepR.data (congrArg (·.data) validators) slot cache
        (fun fwd _ held => held.transfer (.of_data (congrArg (·.data) validators)) fwd
          (fun _ _ member => queue ▸ member))
  have framed {a b : BeaconState preset f} (frame : BlockFrame a b)
      (validators : b.validators = a.validators)
      (cache : f < .glamsterdam → b.proposerLookahead = a.proposerLookahead)
      (queue : f < .glamsterdam → b.pendingConsolidations = a.pendingConsolidations) :
      CapStepR config a b := by
    have data := congrArg (·.data) validators
    refine {
      capped := fun held v member => held v (data ▸ member)
      monotone := fun _ v found => ⟨v, data ▸ found, UInt64.le_refl _⟩
      forward := by rw [getCurrentEpoch, getCurrentEpoch, frame.slot]; exact UInt64.le_refl _
      forks := Nat.le_refl _
      proposers := fun early held =>
        held.transfer (.of_data (congrArg (·.data) validators))
          fun late => ⟨late, congrFun (cache early) late⟩
      targetsAt := fun early _ held => held.transfer (.of_data (congrArg (·.data) validators))
        (by rw [getCurrentEpoch, getCurrentEpoch, frame.slot]; exact UInt64.le_refl _)
        (fun _ _ member => queue early ▸ member)
      capRises := fun _ _ _ _ v found => ⟨v, data ▸ found, UInt64.le_refl _⟩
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
        exact assigned
      live := fun _ _ _ _ held pq v member alive =>
        held pq v (data ▸ member) (by rwa [getCurrentEpoch, frame.slot] at alive)
      floored := fun _ held pq v member => held pq v (data ▸ member)
      bounded := fun _ _ held pq v member => held pq v (data ▸ member) }
    intro i v w before after
    rw [data, before, Option.some.injEq] at after
    subst w
    exact ⟨fun flag assigned => ⟨flag, assigned, rfl⟩,
      fun _ unslashed slashed => by simp [unslashed] at slashed⟩
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (f < .glamsterdam → b.validators.data = a.validators.data ∧ b.slot = a.slot ∧
      (∀ c, PartialsAt c a → PartialsAt c b) ∧
      b.currentSyncCommittee = a.currentSyncCommittee ∧
      (ActivationExitOrder a → ExitsOrdered a → AssignedPartials a →
        getCurrentEpoch a < FAR_FUTURE_EPOCH → EffectiveBalancesCapped a →
        UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
      (∀ candidate i, preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
      (ActivationExitOrder a → ExitsOrdered a → PartialsAt True a →
        EffectiveBalancesCapped a → ScheduledFree a → ScheduledFree b))
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, fun _ => ⟨rfl, rfl, fun _ => id, rfl, (fun _ _ _ _ _ => id),
      (fun _ _ => Nat.le_refl _), fun _ _ _ _ => id⟩⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, fun early => ?_⟩
    obtain ⟨registry, slot, partials, committee, funded, charge, scheduled⟩ := one.2 early
    obtain ⟨registry', slot', partials', committee', funded', charge', scheduled'⟩ := two.2 early
    refine ⟨registry'.trans registry, slot'.trans slot, fun c => partials' c ∘ partials c,
      committee'.trans committee, ?_, (fun candidate i => (charge' candidate i).trans
        (charge candidate i)), ?_⟩
    · intro activation exits queue before capped held
      apply funded'
      · simpa only [ActivationExitOrder, registry] using activation
      · simpa only [ExitsOrdered, registry] using exits
      · exact (partials False queue.at).old
      · simpa only [getCurrentEpoch, slot] using before
      · exact one.1.capped capped
      · exact funded activation exits queue before capped held
    · intro activation exits queue capped held
      apply scheduled'
      · simpa only [ActivationExitOrder, registry] using activation
      · simpa only [ExitsOrdered, registry] using exits
      · exact partials True queue
      · exact one.1.capped capped
      · exact scheduled activation exits queue capped held
  have plain {a b : BeaconState preset f} (step : CapStepR config a b)
      (registry : b.validators.data = a.validators.data) (slot : b.slot = a.slot)
      (balances : b.balances = a.balances)
      (partials : b.pendingPartialWithdrawals = a.pendingPartialWithdrawals)
      (committee : b.currentSyncCommittee = a.currentSyncCommittee := by rfl) : R a b :=
    ⟨step, fun _ => ⟨registry, slot,
      fun _ held => held.transfer (.of_data registry) step.forward
        (fun _ _ member => partials ▸ member),
      committee,
      fun _ _ _ _ _ held => held.transfer registry
        (fun _ _ amount _ _ read low => ⟨amount, by rw [balances]; exact read, low⟩),
      (fun candidate i => Nat.le_of_eq (by simp only [preKeyCharge, registry, balances])),
      fun _ _ _ _ held => held.reframe (by simp only [getCurrentEpoch, slot, Nat.le_refl])
        (by simp only [getCurrentEpoch, slot, Nat.le_refl]) registry
        (congrArg (·.data) balances)⟩⟩
  have inputLaws : BlockInputLaws config checks R := {
    refl := refl
    trans := fun one two => trans one two
    parentPayload := fun {_ _ gloas _} paid =>
      ⟨processParentExecutionPayload_step_of (CapStepR config) CapStepR.refl
        (fun one two => one.trans two) (fun frame validators => framed frame validators
          (fun early => (Nat.not_le_of_lt early gloas).elim)
          (fun early => (Nat.not_le_of_lt early gloas).elim))
        (fun ok => (CapStepR.withdrawalRequest ok).1)
        (fun ok => (CapStepR.consolidationRequest caps ok).1)
        (fun {_ _ pq _} ok => by
          rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
          · exact CapStepR.refl _
          · exact (CapStepR.exit exited).1) paid,
        fun early => (Nat.not_le_of_lt early gloas).elim⟩
    header := fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact plain (same rfl rfl rfl rfl) rfl rfl rfl rfl
    execution := fun executed => by
      by_cases early : f < .glamsterdam
      · obtain ⟨step, partials, funded, registry, slot, charge, scheduled⟩ :=
          CapStep.execution early executed
        exact ⟨step, fun _ => ⟨registry, slot, partials,
          funext fun altair => processBlockExecution_currentSyncCommittee altair executed,
          funded, charge, scheduled⟩⟩
      · exact ⟨framed (frame_processBlockExecution executed)
          (processBlockExecution_validators executed)
          (fun _ => processBlockExecution_proposerLookahead executed)
          (fun _ => SamePendingQueue.blockExecution executed),
          fun before => (early before).elim⟩
    randao := fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact plain (same rfl rfl rfl rfl) rfl rfl rfl rfl
    eth1 := fun voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest]
      exact plain (same rfl rfl rfl rfl) rfl rfl rfl rfl }
  let P := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (f < .glamsterdam → ∀ c, PartialsAt c a → PartialsAt c b) ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (BalancesMatch a → UnassignedEligibleBalance a → UnassignedEligibleBalance b) ∧
    (.pectra ≤ f → f < .glamsterdam → AssignedProposers a → BalancesMatch a →
      ∀ candidate i,
        preKeyCharge candidate b i ≤ preKeyCharge candidate a i) ∧
    (BalancesMatch a → ScheduledFree a → ScheduledFree b) ∧
    RegistryLifecycle a b
  have reflP (a) : P a a :=
    ⟨CapStepR.refl a, fun _ _ => id, id, fun _ => id,
      (fun _ _ _ _ _ _ => Nat.le_refl _), (fun _ => id), .refl _⟩
  have transP {a b c} (one : P a b) (two : P b c) : P a c :=
    ⟨one.1.trans two.1, fun early c => two.2.1 early c ∘ one.2.1 early c,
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
      exact ⟨step, fun _ => partials, (frame_processProposerSlashing ok).balancesMatch,
        fun _ => funded, fun _ early proposers _ => charge early proposers,
        fun _ => scheduled, registryLifecycle_processProposerSlashing ok⟩
    attesterSlashing := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
      exact ⟨step, fun _ => partials, (frame_processAttesterSlashing ok).balancesMatch,
        fun _ => funded, fun _ early proposers _ => charge early proposers,
        fun _ => scheduled, registryLifecycle_processAttesterSlashing ok⟩
    attestation := fun attested => ⟨same (processAttestation_registry attested).1
      (frame_processAttestation attested).slot (processAttestation_proposerLookahead attested)
      (by
        by_cases electra : .pectra ≤ f
        · exact SamePendingQueue.attestation electra attested
        · funext witness; exact (electra witness).elim),
      fun _ _ held => held.attestation attested,
      (frame_processAttestation attested).balancesMatch,
      (fun _ held => held.attestation attested),
      (fun electra _ proposers matched candidate i => Nat.le_of_eq
        (preKeyCharge_attestation (Nat.le_trans (by decide) electra)
          candidate matched proposers attested i)),
      (fun _ held => held.attestation attested),
      registryLifecycle_processAttestation attested⟩
    deposit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
      exact ⟨step, fun _ => partials, (frame_processDeposit ok).balancesMatch, funded,
        fun electra _ _ matched => charge electra matched, scheduled,
        registryLifecycle_processDeposit ok⟩
    initiateValidatorExit := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.exit ok
      exact ⟨step, fun _ => partials, (frame_initiateValidatorExit ok).balancesMatch,
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_initiateValidatorExit ok⟩
    setValidatorAt := by
      intro _ _ _ _ _ _ found set bls written
      subst written
      obtain ⟨step, funded, partials, charge, scheduled⟩ :=
        CapStepR.setExecutionCredentials found set bls
      exact ⟨step, fun _ => partials, balancesMatch_of_sameSizes (sameSizes_setValidatorAt set),
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩⟩
    executionRequests := fun ok => by
      obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStep.requests caps ok
      exact ⟨step, fun _ => partials, (frame_processExecutionRequests ok).balancesMatch,
        fun _ => funded, fun _ _ _ _ => charge, fun _ => scheduled,
        registryLifecycle_processExecutionRequests ok⟩ }
  let S := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (f < .glamsterdam → ∀ c, PartialsAt c a → PartialsAt c b)
  obtain ⟨input, last, started, operated, synced, head, operations, tail⟩ :=
    processBlock_parts_of R P S (fun step => inputLaws.walk step)
      (fun ok => operationLaws.processOperations ok) (fun a => ⟨CapStepR.refl a, fun _ _ => id⟩)
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact ⟨same rfl rfl rfl rfl, fun _ _ => id⟩) ok
  refine ⟨head.1.trans (operations.1.trans tail.1), fun early c =>
    tail.2 early c ∘ operations.2.1 early c ∘ (head.2 early).2.2.1 c, ?_, ?_, ?_⟩
  rotate_left
  · intro electra early proposers matched unique assigned
    obtain ⟨registry, slot, _, committee, _, charge, _⟩ := head.2 early
    have inputMatched := (frame_operationsInput started).balancesMatch matched
    have operatedCharge := operations.2.2.2.2.1 electra early
      (head.1.proposers early proposers) inputMatched
    have inputAssigned (altair : .altair ≤ f ∧ f < .pq) :
        ∀ key ∈ (input.currentSyncCommittee altair).value.pubkeys.toList,
          ∃ (i : Nat) (v : Validator), input.validators.data[i]? = some v ∧ v.pubkey = key ∧
            v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      simpa only [committee, registry] using assigned altair
    intro candidate i
    apply Nat.le_trans ?_ ((operatedCharge candidate i).trans (charge candidate i))
    split at synced
    · apply Nat.le_of_eq (preKeyCharge_sync candidate
        (operations.2.2.1 inputMatched) ?_
        (operations.1.proposers early (head.1.proposers early proposers)) synced i)
      exact property_of_key_provenance (fun v => v.activationEpoch ≠ FAR_FUTURE_EPOCH)
        ((frame_processOperations operated).pubkeysDistinct
          ((frame_operationsInput started).pubkeysDistinct unique))
        (processOperations_syncCommittee_activation_assigned _ (inputAssigned _) operated)
    · cases synced; exact Nat.le_refl _
  · intro early activation exits partials capped matched unique bounded held
    obtain ⟨registry, slot, _, committee, _, _, scheduled⟩ := head.2 early
    have inputHeld := scheduled activation exits partials capped held
    have lastHeld := operations.2.2.2.2.2.1
      ((frame_operationsInput started).balancesMatch matched) inputHeld
    have lastSlot : last.slot = s.slot := (frame_processOperations operated).slot.trans slot
    have lastBounded (altair : .altair ≤ f ∧ f < .pq) :
        ∀ key ∈ (last.currentSyncCommittee altair).value.pubkeys.toList,
          ∃ (i : Nat) (v : Validator), last.validators.data[i]? = some v ∧ v.pubkey = key ∧
            v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
            v.activationEpoch.toNat ≤ (getCurrentEpoch last).toNat + 1 := by
      intro key member
      rw [processOperations_currentSyncCommittee altair operated, committee] at member
      obtain ⟨i, v, found, keyed, assigned, bound⟩ := bounded altair key member
      have inputFound : input.validators.data[i]? = some v := registry ▸ found
      obtain ⟨w, read, life⟩ := operations.2.2.2.2.2.2.validators i v inputFound
      have keys := (frame_processOperations operated).pubkeysPrefix
      have pubkey : w.pubkey = v.pubkey := by
        obtain ⟨suffix, eq⟩ := keys
        have entry : (validatorKeys last)[i]? = (validatorKeys input)[i]? := by
          rw [← eq, List.getElem?_append_left]
          simpa [validatorKeys] using (Array.getElem?_eq_some_iff.mp inputFound).1
        simpa [validatorKeys, List.getElem?_map, inputFound, read] using entry
      refine ⟨i, w, read, pubkey.trans keyed, (life.activationEpoch assigned) ▸ assigned, ?_⟩
      simpa only [life.activationEpoch assigned, getCurrentEpoch, lastSlot] using bound
    split at synced
    · exact lastHeld.sync
        ((frame_processOperations operated).pubkeysDistinct
          ((frame_operationsInput started).pubkeysDistinct unique)) (lastBounded _) synced
    · cases synced; exact lastHeld
  intro early activation exits partials finite capped matched unique assigned held
  obtain ⟨registry, slot, _, committee, funded, _, _⟩ := head.2 early
  have inputFunded := funded activation exits partials finite capped held
  have lastFunded := operations.2.2.2.1 (frame_operationsInput started |>.balancesMatch matched)
    inputFunded
  have inputAssigned (altair : .altair ≤ f ∧ f < .pq) :
      ∀ key ∈ (input.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ (i : Nat) (v : Validator), input.validators.data[i]? = some v ∧ v.pubkey = key ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    simpa only [committee, registry] using assigned altair
  split at synced
  · exact lastFunded.sync_of_provenance
      ((frame_processOperations operated).pubkeysDistinct
        ((frame_operationsInput started).pubkeysDistinct unique))
      (processOperations_syncCommittee_activation_assigned _ (inputAssigned _) operated) synced
  · cases synced
    exact lastFunded

private theorem CapStep.pending {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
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
  have refl (a) : R a a :=
    ⟨CapStepR.refl a, id, fun _ => id, fun _ => id, fun _ _ _ => ⟨Nat.le_refl _, by simp⟩,
      fun _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c := by
    refine ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      (fun matched held => two.2.2.1 (one.2.1 matched) (one.2.2.1 matched held)),
      fun c => two.2.2.2.1 c ∘ one.2.2.2.1 c, ?_,
      fun matched held => two.2.2.2.2.2 (one.2.1 matched) (one.2.2.2.2.2 matched held)⟩
    intro matched candidate j
    obtain ⟨first, paid⟩ := one.2.2.2.2.1 matched candidate j
    obtain ⟨second, paid'⟩ := two.2.2.2.2.1 (one.2.1 matched) candidate j
    exact ⟨first.trans second, by omega⟩
  have passed : R s t := processPendingDeposits_of R refl (fun one two => trans one two)
    (fun credited => ⟨(CapStep.deposit credited).1,
      (applyPendingDeposit_kept credited).1, (CapStep.deposit credited).2.1,
      (CapStep.deposit (config := config) credited).2.2.1,
      fun matched candidate => preKeyCharge_deposit_growth candidate matched credited,
      (CapStep.deposit (config := config) credited).2.2.2⟩) (fun _ _ _ => by
      refine ⟨CapStepR.data rfl, id, ?_, fun _ => id,
        fun _ _ _ => ⟨Nat.le_refl _, by simp [preKeyCharge]⟩,
        ?_⟩
      · exact fun _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)
      · exact fun _ held => held.transfer (UInt64.le_refl _) rfl
          (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)) ok
  exact ⟨passed.1, passed.2.2.1,
    passed.2.2.2.1, fun matched candidate j => (passed.2.2.2.2.1 matched candidate j).2,
    passed.2.2.2.2.2⟩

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
    (capOf : cap = v.effectiveBalance ∨ cap = withdrawalMaxEffectiveBalance preset f v)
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
          have same : withdrawalMaxEffectiveBalance preset f { v with effectiveBalance := result } =
              withdrawalMaxEffectiveBalance preset f v := rfl
          rw [same]
          omega
        · exact bound
      · exact Nat.le_refl _
    · simp only [chosen, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · simp only [preKeyCharge, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm equal, ↓reduceIte, Nat.le_refl]

private theorem CapStep.effective {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    CapStepR config s t ∧
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
      (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  have result := processEffectiveBalanceUpdates_induction (fun t => CapStepR config s t ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ v : Validator,
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
      UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
    (∀ c, PartialsAt c s → PartialsAt c t) ∧
    (∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
    t.slot = s.slot ∧
    (preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ v : Validator,
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
      ScheduledFree s ((getCurrentEpoch s).toNat + 1) →
        ScheduledFree t ((getCurrentEpoch s).toNat + 1))) ?_
    ⟨CapStepR.refl s, fun _ _ => id, fun _ => id, fun _ _ => Nat.le_refl _, rfl, fun _ _ => id⟩ ok
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.2⟩
  next =>
  intro middle i final previous ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, balance, read, next, changed, set⟩ := ok
  -- The cap is that of the credentials, at every fork.
  have capOf : withdrawalMaxEffectiveBalance preset f v = v.effectiveBalance ∨
      withdrawalMaxEffectiveBalance preset f v = withdrawalMaxEffectiveBalance preset f v :=
    .inr rfl
  refine ⟨?_, ?_, (fun c held => (previous.2.2.1 c held).transfer
    (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact UInt64.le_refl _)
    (by obtain ⟨_, rfl⟩ := setValidatorAt_ok set; exact fun _ _ => id)),
    fun candidate j => (preKeyCharge_effective candidate found read capOf changed set j).trans
      (previous.2.2.2.1 candidate j), ?_, ?_⟩
  · refine previous.1.trans (CapStep.setValidatorAt found ?_ ?_ set (effective := ?_))
    · exact UInt64.le_refl _
    · intro bound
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
      · have low : min balance.toNat (withdrawalMaxEffectiveBalance preset f v).toNat ≤
            (withdrawalMaxEffectiveBalance preset f v).toNat := Nat.min_le_right _ _
        have within := UInt64.le_iff_toNat_le.mp
          (withdrawalMaxEffectiveBalance_le_capBoundAt (preset := preset) (fork := f) v)
        omega
    · -- A raised effective balance is at most the balance read against the cap.
      by_cases low : next ≤ v.effectiveBalance
      · exact .inl low
      · refine .inr fun _ => ?_
        have potential := pre_effective_le changed
        have high := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp low)
        show next ≤ withdrawalMaxEffectiveBalance preset f v
        apply UInt64.le_iff_toNat_le.mpr
        have bound : min balance.toNat (withdrawalMaxEffectiveBalance preset f v).toNat ≤
            (withdrawalMaxEffectiveBalance preset f v).toNat := Nat.min_le_right _ _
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

private theorem epoch_schedule_step {f : Fork} {s a b : BeaconState preset f}
    {k : EpochStage} {rest : List EpochStage}
    (edge : EpochStage.Edge config checks k a b)
    (first : EpochStage.justification ∈ k :: rest →
      k :: rest = EpochStage.epochStages ∧ a = s) :
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ b = s) ∧
      (Invariant s → a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s →
        b.finalizedCheckpoint.epoch ≤ getCurrentEpoch s) := by
  constructor
  · intro remains
    have schedule := (first (List.mem_cons_of_mem k remains)).1
    simp only [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, List.cons_append, List.nil_append, List.cons.injEq] at schedule
    obtain ⟨rfl, rfl⟩ := schedule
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

private theorem preKeyCharge_epochEdge {f : Fork} {a b : BeaconState preset f} {k : EpochStage}
    (edge : EpochStage.Edge config checks k a b) (other : k ≠ .pendingDeposits)
    (early : f < .pq) (electra : .pectra ≤ f) (indexable : a.RegistryIndexable)
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (held : UnassignedEligibleBalance a) (targets : AssignedTargets a)
    (finite : a.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH)
    (candidate : Nat → Bool) :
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
    exact preKeyCharge_consolidations early candidate targets edge
  all_goals
    obtain ⟨validators, balances, _⟩ :=
      edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact fun i => Nat.le_of_eq
      (preKeyCharge_same candidate (congrArg (·.data) validators) balances i)


/-- The pending deposit stage, from Electra.

From Electra, the same pass serves both sides of PQ. -/
private theorem CapStep.pendingAtFork {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDepositsAtFork config checks s electra = .ok t) :
    CapStepR config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (∀ c, PartialsAt c s → PartialsAt c t) ∧
      (BalancesMatch s → ∀ (candidate : Nat → Bool) j,
        preKeyCharge candidate t j ≤ preKeyCharge candidate s j +
          (((t.balances.data[j]?.map UInt64.toNat).getD 0) -
            ((s.balances.data[j]?.map UInt64.toNat).getD 0))) ∧
      (BalancesMatch s → ScheduledFree s → ScheduledFree t) :=
  -- From the deposit port one applicator serves every fork, so the stage is the pass itself.
  CapStep.pending ok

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
      ⟨(a.pendingConsolidations electra).data.extract result.2, fun before => by
        have bound := (a.pendingConsolidations electra).bound before
        simp only [Array.size_extract]
        omega⟩ } := by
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
       · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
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
    | (split at edge
       · subst edge; rfl
       · exact edge ▸ rfl)

private theorem CapStep.epoch_of {f : Fork} {s t : BeaconState preset f}
    (Q : List EpochStage → BeaconState preset f → Prop)
    (start : Q EpochStage.epochStages s)
    (each : ∀ k rest a b, EpochStage.Edge config checks k a b →
      CapStepR config s a → (BalancesMatch s → BalancesMatch a) →
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance a) →
      Q (k :: rest) a → Q rest b)
    (ok : processEpoch config checks s = .ok t) :
    CapStepR config s t ∧ (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧ Q [] t := by
  let R := fun (a b : BeaconState preset f) => CapStepR config a b ∧
    (BalancesMatch a → BalancesMatch b) ∧
    (f < .pq → ∀ c, PartialsAt c a → PartialsAt c b) ∧
    (f < .glamsterdam →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
      (∀ v : Validator,
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
      BalancesMatch a → AssignedTargets a →
      UnassignedEligibleBalance a → UnassignedEligibleBalance b)
  have refl (a) : R a a := ⟨CapStepR.refl a, id, fun _ _ => id, fun _ _ _ _ _ _ => id⟩
  have trans {a b c} (one : R a b) (two : R b c) : R a c :=
    ⟨one.1.trans two.1, two.2.1 ∘ one.2.1,
      fun early c => two.2.2.1 early c ∘ one.2.2.1 early c,
      fun early activation aligned caps matched targets held =>
        two.2.2.2 early activation aligned caps (one.2.1 matched)
          (one.1.targets early targets)
          (one.2.2.2 early activation aligned caps matched targets held)⟩
  have step k {a b : BeaconState preset f}
      (edge : EpochStage.Edge config checks k a b) : R a b := by
      refine ⟨(CapStep.epochEdge edge).1, ?_, (CapStep.epochEdge edge).2, ?_⟩
      · by_cases justification : k = .justification
        · subst k
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
          simpa only [BalancesMatch, validators, balances] using (id : BalancesMatch a → _)
        · exact (EpochStage.Edge.frame edge justification).balancesMatch
      · intro early activation aligned caps matched targets held
        have indexable : a.RegistryIndexable :=
          BeaconState.RegistryWithinLimit.indexable (a.validators.bound early)
        cases k
        case registry =>
          exact (CapStepR.registry edge).2.1 (Nat.lt_trans early (by decide)) activation held
        case rewards => exact held.rewards (Nat.lt_trans early (by decide)) indexable edge
        case slashings => exact held.slashings indexable edge
        case effectiveBalances =>
          exact (CapStep.effective (config := config) edge).2.1 aligned caps held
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
        each k rest a b edge held.1.1 held.1.2.1 held.1.2.2.2 held.2⟩)
  exact ⟨whole.1.1, whole.1.2.2.1, whole.1.2.2.2, whole.2⟩

private theorem CapStepR.epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    CapStepR config s t ∧ (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (f < .glamsterdam → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          ScheduledFree t ((getCurrentEpoch s).toNat + 1)) := by
  classical
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    rest <:+ EpochStage.epochStages ∧ a.slot = s.slot ∧
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
    (f < .glamsterdam → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
      preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
      MaxEffectiveBalancesAligned preset →
      (∀ v : Validator,
        preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
      TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
        a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
        ScheduledFree a ((getCurrentEpoch s).toNat +
          if EpochStage.effectiveBalances ∈ rest then 0 else 1))
  have initial : Q EpochStage.epochStages s := by
    refine ⟨List.suffix_rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro _ valid _ _ _ _ _ _ held
    refine ⟨UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le s))), ?_⟩
    simpa [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages] using held
  have whole := CapStep.epoch_of Q initial (fun k rest a b edge previous matched funded state => by
    obtain ⟨schedule, slot, first, carried⟩ := state
    have scheduleStep := epoch_schedule_step edge first
    have slotStep := edge.slot_eq
    refine ⟨(List.suffix_cons k rest).trans schedule, slotStep.trans slot,
      scheduleStep.1, ?_⟩
    · intro early valid finite activation aligned caps targets unassigned held
      obtain ⟨checkpoint, reserve⟩ := carried early valid finite activation aligned caps targets
        unassigned held
      have checkpointStep := scheduleStep.2 valid checkpoint
      refine ⟨checkpointStep, ?_⟩
      by_cases before : .effectiveBalances ∈ rest
      · have input : ScheduledFree a := by
          simpa only [List.mem_cons, before, or_true, ↓reduceIte, Nat.add_zero,
            getCurrentEpoch, slot] using reserve
        have indexable : a.RegistryIndexable :=
          BeaconState.RegistryWithinLimit.indexable (a.validators.bound early)
        have output : ScheduledFree b := by
          cases k
          case registry =>
            exact (CapStepR.registry edge).2.2.2.2 (Nat.lt_trans early (by decide)) activation
              (UInt64.lt_of_le_of_lt checkpoint finite)
              (funded early activation aligned.1
                caps valid.balancesMatch targets.old unassigned) input
          case rewards =>
            exact input.rewards (Nat.lt_trans early (by decide)) indexable edge
          case slashings =>
            exact input.slashings indexable edge
          case effectiveBalances =>
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq, false_and, false_or, true_and, or_false] at schedule
            obtain rfl := schedule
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
          have output := (CapStep.effective (config := config) edge).2.2.2.2 aligned.1 caps
            (input.restrict (Nat.le_succ _))
          simpa only [before, ↓reduceIte, getCurrentEpoch, slot] using output
        · have input : ScheduledFree a ((getCurrentEpoch s).toNat + 1) := by
            simpa only [List.mem_cons, eq_comm, effective, before, false_or, or_false,
              ↓reduceIte] using reserve
          have late : k ≠ .rewards ∧ k ≠ .registry ∧
              k ≠ .slashings ∧ k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations := by
            simp only [EpochStage.epochStages, EpochStage.prefixStages,
              EpochStage.middleStages, EpochStage.tailStages, List.cons_append,
              List.nil_append, List.suffix_cons_iff, List.suffix_nil, List.cons.injEq,
              reduceCtorEq] at schedule
            rcases schedule with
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
      held).2⟩

private theorem CapStepR.slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) :
    CapStepR config s t ∧ (f < .pq → ∀ c, PartialsAt c s → PartialsAt c t) ∧
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (f < .glamsterdam → Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        TargetsAt True s → UnassignedEligibleBalance s → ScheduledFree s →
          ScheduledFree t) := by
  have later := (runKept_advanceSlot ok).later
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cache := run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at cache advance
  have cachedInvariant := fun (valid : Invariant s) => (frame_processSlot cache).invariant valid
  obtain ⟨boundary, advance⟩ | ⟨_, unchanged⟩ := epochIfLast_cases advance
  · obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch advance
    have same : run.epoched.slot = s.slot := by
      obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame advance
      rw [frame.slot, processJustificationAndFinalization_slot justifiedOk]
    refine ⟨{
      capped := step.capped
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
      capRises := step.capRises
      live := ?_
      floored := step.floored
      bounded := step.bounded }, ?_, ?_, ?_⟩
    · -- A later epoch leaves fewer validators that have not exited.
      intro aligned caps capped floor held pq v member alive
      refine step.live aligned caps capped floor held pq v member (alive.imp_right fun lt => ?_)
      have : getCurrentEpoch run.epoched = getCurrentEpoch s := by
        rw [getCurrentEpoch, getCurrentEpoch, same]
      exact UInt64.lt_of_le_of_lt (UInt64.le_trans (UInt64.le_of_eq this) later) lt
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
    · intro early activation aligned caps matched targets held
      exact (funded early activation aligned caps matched targets held).transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩)
    · intro early valid finite activation aligned caps targets unassigned held
      have reserve := scheduled early (cachedInvariant valid) finite activation aligned caps
        targets unassigned held
      have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
      exact reserve.reframe (by simpa only [getCurrentEpoch_toNat] using Nat.le_of_eq epochs.symm)
        (by simp only [getCurrentEpoch_toNat, same]; omega) rfl rfl
  · rw [AdvanceSlotRun.result, unchanged]
    exact ⟨{
      capped := id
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
      capRises := fun _ _ _ _ v found => ⟨v, found, UInt64.le_refl _⟩
      live := fun _ _ _ _ held pq v member alive =>
        held pq v member (alive.imp_right (UInt64.lt_of_le_of_lt later))
      floored := fun _ => id
      bounded := fun _ _ => id },
      fun _ _ held => held.transfer (.of_data rfl) later (fun _ _ => id),
      fun _ _ _ _ _ _ held => held.transfer rfl
        (fun _ _ b _ _ read low => ⟨b, read, low⟩),
      fun _ _ _ _ _ _ _ _ held => held.transfer later rfl
        (fun _ _ b _ _ _ read low => ⟨b, read, low⟩)⟩

private theorem CapStep.carry {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data)
    (caps : CapOrder preset)
    (forks : f ≤ h) (slot : t.slot = s.slot := by rfl)
    (proposers : h < .glamsterdam → AssignedProposers s → AssignedProposers t := by
      intro _ _
      unfold AssignedProposers
      intro fulu
      have impossible := fulu
      simp +decide at impossible)
    (targets : h < .glamsterdam → ∀ c, TargetsAt c s → TargetsAt c t := by
      intro _ c held
      unfold TargetsAt
      intro electra entry member
      first
      | (have impossible := electra; simp +decide at impossible)
      | simp [carryFields] at member)
    -- A carry into PQ starts from PQ; the upgrade to PQ is not a carry.
    (fromPq : .pq ≤ h → .pq ≤ f := by
      intro reached
      first | exact reached | (have impossible := reached; simp +decide at impossible)) :
    CapStepR config s t where
  capped capped v member := UInt64.le_trans (capped v (same ▸ member))
    (capBoundAt_fork_mono caps forks rfl fun _ => rfl)
  monotone _i v found := ⟨v, same ▸ found, capBoundAt_fork_mono caps forks rfl fun _ => rfl⟩
  forward := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  forks := forks
  proposers := proposers
  targetsAt := targets
  capRises back _ _ _ v found := by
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
  floored _ held reached v member := held (fromPq reached) v (same ▸ member)
  bounded _ _ held reached v member := held (fromPq reached) v (same ▸ member)
  live _ _ _ _ held reached v member alive := by
    have early := fromPq reached
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by rw [getCurrentEpoch, slot]; rfl
    rw [epoch] at alive
    have kept := held early v (same ▸ member) alive
    have pectraF : Fork.pectra ≤ f := Nat.le_trans (by decide) early
    have pectraH : Fork.pectra ≤ h := Nat.le_trans (by decide) reached
    have equal : withdrawalMaxEffectiveBalance preset f v =
        withdrawalMaxEffectiveBalance preset h v := by
      simp only [withdrawalMaxEffectiveBalance, decide_eq_true early, decide_eq_true reached,
        pectraF, pectraH, ↓reduceIte, Bool.true_and]
    exact equal ▸ kept

private theorem CapStep.preActivation {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : queuePreActivation s electra i = .ok t) :
    CapStepR config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      t.pendingPartialWithdrawals = s.pendingPartialWithdrawals := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  refine ⟨?_, ?_, ?_⟩
  · have changed := CapStep.setValidator (config := config) (v := v)
      (by simpa only [getValidator, BeaconState.putBalance] using found)
      (by exact UInt64.le_refl _) (by intro _; exact UInt64.zero_le) validator
    exact {
      capped := changed.capped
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
      unqueued := changed.unqueued
      live := changed.live
      floored := changed.floored
      bounded := changed.bounded }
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
private theorem queuePreActivation_assigned {a b : BeaconState preset .pectra}
    {index : ValidatorIndex}
    (pending : ∀ v, a.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : queuePreActivation a (by decide) index = .ok b) :
    b.slot = a.slot ∧ b.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
            w = v ∧ b.balances.data[j]? = a.balances.data[j]?) := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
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
  have small := toNat_toUInt64_of_lt (state := a) (a.validators.bound (by decide))
    (Array.getElem?_eq_some_iff.mp found).1
  exact ⟨v, by simpa [small] using found, by simpa using waiting⟩

/-- The queued keys leave the assigned ones of the registry as they were. -/
private theorem queuePreActivation_fold_assigned (a b : BeaconState preset .pectra)
    (ok : (preActivationIndices a).foldlM
      (fun s i => queuePreActivation s (by decide) i) a = .ok b) :
    b.slot = a.slot ∧ b.validators.data.size = a.validators.data.size ∧
      ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
        ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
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

private theorem ScheduledFree.preActivation {a b : BeaconState preset .pectra}
    (held : ScheduledFree a) (slot : b.slot = a.slot)
    (size : b.validators.data.size = a.validators.data.size)
    (kept : ∀ (j : Nat) (v : Validator), a.validators.data[j]? = some v →
      ∃ w, b.validators.data[j]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH →
          w = v ∧ b.balances.data[j]? = a.balances.data[j]?)) :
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
  unfold queueCompoundingExcess at ok
  split at ok
  · split at ok
    · have excess := liftAccessor_ok.mp ok
      exact ⟨(CapStep.excess (config := config) excess).2.2.2 held
          (fun v found _ _ => bound v (Array.mem_of_getElem? found)),
        fun w member => bound w
          (by rw [queueExcessActiveBalance_validators excess] at member; exact member)⟩
    · cases ok; exact ⟨held, bound⟩
  · cases ok; exact ⟨held, bound⟩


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

/-! ### The consolidation merge at the PQ upgrade -/

/-- What the merge keeps of a validator, at the upgrade epoch `e`, at spec 60f972c2b.

It keeps its slashing.

It keeps its compounding test, or, with no exit before when `Q` holds, gets compounding credentials.

It keeps its exit, or a source exits and withdraws at `e`, with no exit before when `Q` holds.

It keeps its credentials, or gets compounding ones. -/
private def MergeCap (Q : Prop) (e : Epoch) (v w : Validator) : Prop :=
  w.slashed = v.slashed ∧
    (hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v ∨
      ((Q → v.exitEpoch = FAR_FUTURE_EPOCH) ∧ hasCompoundingWithdrawalCredential w = true)) ∧
    ((w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
      ((Q → v.exitEpoch = FAR_FUTURE_EPOCH) ∧ w.exitEpoch = e ∧ w.withdrawableEpoch = e)) ∧
    (w.withdrawalCredentials = v.withdrawalCredentials ∨
      hasCompoundingWithdrawalCredential w = true)

/-- Every position of a Heze state keeps `MergeCap` from the one before. -/
private def MergeCapAt (Q : Prop) (e : Epoch) (pre b : BeaconState preset .hegota) : Prop :=
  b.validators.data.size = pre.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w, b.validators.data[i]? = some w ∧ MergeCap Q e v w

/-- A write of balances keeps `MergeCapAt`. -/
private theorem MergeCapAt.of_validators {Q : Prop} {e : Epoch}
    {pre b b' : BeaconState preset .hegota}
    (held : MergeCapAt Q e pre b) (same : b'.validators = b.validators) : MergeCapAt Q e pre b' :=
  ⟨by rw [same]; exact held.1, fun i v found => by rw [same]; exact held.2 i v found⟩

/-- Let a write of one position put a validator that keeps `MergeCap` from the one it replaces.

Then the write keeps `MergeCapAt`. -/
private theorem MergeCapAt.set {Q : Prop} {e : Epoch} {pre b b' : BeaconState preset .hegota}
    {i : ValidatorIndex} {old w : Validator} (held : MergeCapAt Q e pre b)
    (found : b.validators.data[i.toNat]? = some old)
    (step : ∀ v, pre.validators.data[i.toNat]? = some v → MergeCap Q e v old →
      MergeCap Q e v w)
    (set : b.setValidator i w = .ok b') : MergeCapAt Q e pre b' := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨by simp [BeaconState.putValidator, held.1], fun j v read => ?_⟩
  obtain ⟨u, there, kept⟩ := held.2 j v read
  by_cases same : i.toNat = j
  · subst same
    obtain rfl := Option.some.inj (there.symm.trans found)
    exact ⟨w, by simp [BeaconState.putValidator], step v read kept⟩
  · exact ⟨u, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using there, kept⟩

/-- One move of the merge: the source exits at `e` with no effective balance. -/
private theorem mergeCap_source {Q : Prop} {e : Epoch} {pre b b1 b2 b3 : BeaconState preset .hegota}
    {target source : ValidatorIndex} {d bal : Gwei} {sv : Validator}
    (held : MergeCapAt Q e pre b)
    (far : Q → ∀ v, pre.validators.data[source.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH)
    (inc : increaseBalance b target d = .ok b1) (dec : decreaseBalance b1 source d = .ok b2)
    (sourceRead : getValidator b2 source = .ok sv)
    (set : b2.setValidator source (sourceRecord preset e bal sv) = .ok b3) :
    MergeCapAt Q e pre b3 := by
  obtain ⟨insideT, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨cur, -, zero⟩ := dec
  obtain ⟨insideS, rfl⟩ := setBalance_ok zero
  -- The balance writes keep the registry.
  have mid := held.of_validators
    (b' := (b.putBalance target.toNat insideT (b.balances.data[target.toNat] + d)).putBalance
      source.toNat insideS (Uint64.saturatingSub cur d)) rfl
  have read := getValidator_eq_ok_iff.mp sourceRead
  refine mid.set read (fun v found kept => ?_) set
  obtain ⟨slashed, comp, exits, creds⟩ := kept
  -- A drained source exits at `e`; one with a remainder keeps its epochs.
  unfold sourceRecord
  split
  · exact ⟨slashed, comp, .inr ⟨fun q => far q v found, rfl, rfl⟩, creds⟩
  · exact ⟨slashed, comp, exits, creds⟩

/-- The third loop writes only effective balances: each such write keeps a property it keeps.
-/
private theorem raiseThresholds_effective {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei} {first second : BeaconState preset .hegota}
    (P : BeaconState preset .hegota → Prop)
    (step : ∀ b i v e b', P b → getValidator b i = .ok v →
      b.setValidator i { v with effectiveBalance := e } = .ok b' → P b')
    (start : P first) (fold : raiseThresholds targets thresholds first = .ok (second, out)) :
    P second := by
  unfold raiseThresholds at fold
  refine foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => P st.1)
    ?_ start fold
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ held written
  obtain ⟨v, vOk, ⟨-, same, -⟩ | ⟨-, _, -, set, -⟩⟩ := raiseThresholdStep_ok written
  · subst same; exact held
  · exact step _ _ _ _ _ held vOk set

/-- The merge keeps `MergeCap` at each position, at the current epoch.

When `Q` holds, every registration names an eligible validator. -/
private theorem mergeCap_merge {Q : Prop} {pre merged : BeaconState preset .hegota}
    (registered : Q → RegisteredValidatorsEligible.Eligible pre (by decide))
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    MergeCapAt Q (getCurrentEpoch pre) pre merged := by
  obtain ⟨creds, thresholds, first, credsOk, sub, firstFold, out, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨-, credsSlot, good⟩ := upgradeCredentials_invariant (targets := []) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial credsOk
  -- A registration that the upgrade keeps names an eligible validator.
  have regEligible : Q → ∀ r ∈ upgradeValidatorRegistrations pre, ∀ v,
      pre.validators.data[r.validatorIndex.toNat]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential v = true := by
    intro q r member v found
    rw [upgradeValidatorRegistrations_eq_filter] at member
    obtain ⟨u, read, exit, execution⟩ := registered q r (Array.mem_filter.mp member).1
    rw [found] at read
    obtain rfl := Option.some.inj read
    exact ⟨exit, execution⟩
  -- The first loop switches only eligible `0x01` validators.
  have zero : MergeCapAt Q (getCurrentEpoch pre) pre creds := by
    unfold upgradeCredentials at credsOk
    rw [← Array.foldlM_toList] at credsOk
    refine foldlM_ok_invariant_of_mem (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        MergeCapAt Q (getCurrentEpoch pre) pre st.1) ?_
      ⟨rfl, fun _ v found => ⟨v, found, rfl, .inl rfl, .inl ⟨rfl, rfl⟩, .inl rfl⟩⟩ credsOk
    intro st r st' member held written
    obtain ⟨b, th⟩ := st
    obtain ⟨b', th'⟩ := st'
    dsimp only at held ⊢
    obtain ⟨v, t, vOk, -, ⟨-, -, rfl, -⟩ | ⟨-, switched, kept, -⟩⟩ := upgradeCredentialsStep_ok
      written
    · exact held
    cases eth1 : hasEth1WithdrawalCredential v
    · rw [kept eth1]; exact held
    have set := switched eth1
    have read := getValidator_eq_ok_iff.mp vOk
    obtain ⟨uEq, -⟩ := upgradeCompoundingCredentials_spec v
    have uComp : hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true := by
      simp [upgradeCompoundingCredentials, eth1, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]
    have vPlain : hasCompoundingWithdrawalCredential v = false := by
      simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
      simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
        beq_eq_false_iff_ne]
      decide
    have rIn : r ∈ upgradeValidatorRegistrations pre := Array.mem_toList_iff.mp member
    refine held.set read (fun u found kept => ?_) set
    obtain ⟨slashed, -, exits, -⟩ := kept
    have far : Q → u.exitEpoch = FAR_FUTURE_EPOCH := fun q => (regEligible q r rIn u found).1
    exact ⟨by rw [uEq]; exact slashed, .inr ⟨far, uComp⟩, by rw [uEq]; exact exits, .inr uComp⟩
  have epoch : getCurrentEpoch creds = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, credsSlot]
  have one : MergeCapAt Q (getCurrentEpoch pre) pre first := by
    refine (applyUpgradeConsolidations_invariant
      (fun b => MergeCapAt Q (getCurrentEpoch pre) pre b) ?_ zero firstFold).1
    intro b source target d b1 b2 sv bal b' member _ held inc dec sourceRead _ _ set
    rw [epoch] at set
    -- The source names itself by a registration, so it has no exit before the merge.
    obtain ⟨r, rIn, -, named, -⟩ := getConsolidationTargets_mem rfl _
      (sub.subset (mem_appliedConsolidations_of_transfer member))
    have far : Q → ∀ v, pre.validators.data[source.toNat]? = some v →
        v.exitEpoch = FAR_FUTURE_EPOCH := fun q v found => by
      obtain ⟨u, read, exit, -⟩ := registered q r rIn
      dsimp only at named
      rw [named, found] at read
      obtain rfl := Option.some.inj read
      exact exit
    exact mergeCap_source held far inc dec sourceRead set
  -- The third loop writes only effective balances.
  exact raiseThresholds_effective (MergeCapAt Q (getCurrentEpoch pre) pre)
    (fun b i v e b' held vOk set => held.set (getValidator_eq_ok_iff.mp vOk)
      (w := { v with effectiveBalance := e })
      (fun _ _ kept => ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2⟩) set) one secondFold

/-- Compounding credentials are not `0x01`, so their upgrade keeps them. -/
private theorem upgradeCompoundingCredentials_of_compounding {v : Validator}
    (compounding : hasCompoundingWithdrawalCredential v = true) :
    upgradeCompoundingCredentials v = v := by
  have plain : hasEth1WithdrawalCredential v = false := by
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      beq_iff_eq] at compounding
    simp only [hasEth1WithdrawalCredential, compounding, beq_eq_false_iff_ne]
    decide
  simp [upgradeCompoundingCredentials, plain]

/-- `0x01` credentials upgrade to compounding ones. -/
private theorem upgradeCompoundingCredentials_compounding {v : Validator}
    (eth1 : hasEth1WithdrawalCredential v = true) :
    hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true := by
  simp [upgradeCompoundingCredentials, eth1, hasCompoundingWithdrawalCredential,
    isCompoundingWithdrawalCredential]

/-- `process_validator_pq_registrations` at one position (fork.md :162–203 at 60f972c2b).

A position with a returned threshold is compounding, with an effective balance at most it.

Any other keeps its credentials, and its effective balance does not rise. -/
private theorem processValidatorPqRegistrations_at {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {i : Nat} {v : Validator} (found : pre.validators.data[i]? = some v) :
    ∃ m, merged.validators.data[i]? = some m ∧
      ((∃ t, out[i]? = some t ∧ hasCompoundingWithdrawalCredential m = true ∧
          m.effectiveBalance ≤ t) ∨
        (out[i]? = none ∧ m.withdrawalCredentials = v.withdrawalCredentials ∧
          m.effectiveBalance ≤ v.effectiveBalance)) := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨-, -, good⟩ := upgradeCredentials_invariant (targets := []) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial credsOk
  -- Every recorded position is the index of a registration, so it fits 64 bits.
  have small : ∀ j u, thresholds[j]? = some u → j < 2 ^ 64 := by
    intro j u recorded
    obtain ⟨⟨r, -, named⟩, -⟩ := good j u recorded
    exact named ▸ r.validatorIndex.toNat_lt
  -- The first loop: a recorded position is compounding, and any other stays as it was.
  have loopA : ∀ (j : Nat) (u : Validator), pre.validators.data[j]? = some u →
      ∃ x, creds.validators.data[j]? = some x ∧
        (((∃ t, thresholds[j]? = some t) ∧ hasCompoundingWithdrawalCredential x = true) ∨
          (thresholds[j]? = none ∧ x = u)) := by
    unfold upgradeCredentials at credsOk
    rw [← Array.foldlM_toList] at credsOk
    refine foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∀ (j : Nat) (u : Validator), pre.validators.data[j]? = some u →
        ∃ x, st.1.validators.data[j]? = some x ∧
        (((∃ t, st.2[j]? = some t) ∧ hasCompoundingWithdrawalCredential x = true) ∨
          (st.2[j]? = none ∧ x = u))) ?_ ?_ credsOk
    swap
    · exact fun j u found => ⟨u, found, .inr ⟨by simp, rfl⟩⟩
    rintro ⟨b, th⟩ r ⟨b', th'⟩ held written j u found
    obtain ⟨x, there, cases⟩ := held j u found
    obtain ⟨w, t, wOk, -, ⟨-, -, rfl, rfl⟩ | ⟨-, switched, kept, thEq⟩⟩ :=
      upgradeCredentialsStep_ok written
    · exact ⟨x, there, cases⟩
    have read := getValidator_eq_ok_iff.mp wOk
    -- The step writes at most the registered position, with the credentials it upgrades.
    have writes : b'.validators.data[r.validatorIndex.toNat]? =
          some (upgradeCompoundingCredentials w) ∧
        ∀ k, k ≠ r.validatorIndex.toNat → b'.validators.data[k]? = b.validators.data[k]? := by
      cases eth1 : hasEth1WithdrawalCredential w
      · rw [kept eth1]
        have same : upgradeCompoundingCredentials w = w := by
          simp [upgradeCompoundingCredentials, eth1]
        exact ⟨by rw [same]; exact read, fun _ _ => rfl⟩
      · obtain ⟨inside, rfl⟩ := setValidator_ok (switched eth1)
        exact ⟨by simp [BeaconState.putValidator], fun k other => by
          simp [BeaconState.putValidator, Ne.symm other]⟩
    by_cases here : j = r.validatorIndex.toNat
    · subst here
      obtain rfl := Option.some.inj (there.symm.trans read)
      refine ⟨_, writes.1, ?_⟩
      subst thEq
      split
      · rename_i compounding
        exact .inl ⟨⟨t, Std.TreeMap.getElem?_insert_self⟩, compounding⟩
      · rename_i plain
        -- A position without a compounding upgrade was neither recorded nor switched.
        rcases cases with ⟨-, compounding⟩ | ⟨none, rfl⟩
        · rw [upgradeCompoundingCredentials_of_compounding compounding] at plain
          exact absurd compounding plain
        · refine .inr ⟨none, ?_⟩
          cases eth1 : hasEth1WithdrawalCredential x
          · simp [upgradeCompoundingCredentials, eth1]
          · exact absurd (upgradeCompoundingCredentials_compounding eth1) plain
    · refine ⟨x, by rw [writes.2 j here]; exact there, ?_⟩
      have other : th'[j]? = th[j]? := by
        rw [thEq]
        split
        · rw [Std.TreeMap.getElem?_insert]
          split
          · rename_i equal
            exact absurd (by simpa using equal : r.validatorIndex.toNat = j).symm here
          · rfl
        · rfl
      rw [other]
      exact cases
  -- The second loop keeps every credential and lowers only a source's effective balance.
  have loopB : ∀ (j : Nat) (u : Validator), creds.validators.data[j]? = some u →
      ∃ x, first.validators.data[j]? = some x ∧
        x.withdrawalCredentials = u.withdrawalCredentials ∧
        x.effectiveBalance ≤ u.effectiveBalance := by
    refine (applyUpgradeConsolidations_invariant (fun b => ∀ (j : Nat) (u : Validator),
      creds.validators.data[j]? = some u → ∃ x, b.validators.data[j]? = some x ∧
        x.withdrawalCredentials = u.withdrawalCredentials ∧
        x.effectiveBalance ≤ u.effectiveBalance) ?_
      (fun j u found => ⟨u, found, rfl, UInt64.le_refl _⟩) firstFold).1
    intro b source target d b1 b2 sv bal b' _ _ held inc dec svOk _ _ set j u found
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    unfold decreaseBalance at dec
    simp only [bind_ok_iff] at dec
    obtain ⟨_, -, zero⟩ := dec
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    obtain ⟨x, there, sameCreds, low⟩ := held j u found
    have svRead : b.validators.data[source.toNat]? = some sv := getValidator_eq_ok_iff.mp svOk
    by_cases here : source.toNat = j
    · subst here
      have same : sv = x := Option.some.inj (svRead.symm.trans there)
      -- The source's credentials stay, and its effective balance only falls.
      refine ⟨sourceRecord preset (getCurrentEpoch creds) bal sv,
        by simp [BeaconState.putValidator], ?_, ?_⟩
      · unfold sourceRecord; split <;> simpa only [same] using sameCreds
      · unfold sourceRecord; split <;> exact UInt64.le_trans Std.min_le_left (same ▸ low)
    · exact ⟨x, by simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set,
        here] using there, sameCreds, low⟩
  unfold raiseThresholds at fold
  -- The third loop keeps every credential, and writes only recorded positions.
  have loopC : ∀ (j : Nat) (u : Validator), first.validators.data[j]? = some u →
      ∃ x, merged.validators.data[j]? = some x ∧
        x.withdrawalCredentials = u.withdrawalCredentials ∧ (thresholds[j]? = none → x = u) := by
    refine foldlM_ok_invariant_of_mem (xs := thresholds.toList)
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => ∀ (j : Nat) (u : Validator),
        first.validators.data[j]? = some u → ∃ x, st.1.validators.data[j]? = some x ∧
          x.withdrawalCredentials = u.withdrawalCredentials ∧ (thresholds[j]? = none → x = u))
      ?_ (fun j u found => ⟨u, found, rfl, fun _ => rfl⟩) fold
    rintro ⟨b, th⟩ ⟨i0, t0⟩ ⟨b', th'⟩ member held written j u found
    have recorded := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    obtain ⟨x, there, sameCreds, untouched⟩ := held j u found
    obtain ⟨v, vOk, ⟨-, rfl, -⟩ | ⟨-, bal, -, set, -⟩⟩ := raiseThresholdStep_ok written
    · exact ⟨x, there, sameCreds, untouched⟩
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have fits : i0.toUInt64.toNat = i0 := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small i0 t0 recorded)]
    have mod : i0 % 18446744073709551616 = i0 := Nat.mod_eq_of_lt (small i0 t0 recorded)
    by_cases here : i0 = j
    · subst here
      have read := getValidator_eq_ok_iff.mp vOk
      rw [fits] at read
      have same : v = x := Option.some.inj (read.symm.trans there)
      refine ⟨{ v with
          effectiveBalance :=
            min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ },
        by simp [BeaconState.putValidator, fits], by simpa only [same] using sameCreds,
        fun none => ?_⟩
      rw [none] at recorded
      cases recorded
    · refine ⟨x, ?_, sameCreds, untouched⟩
      have other : i0.toUInt64.toNat ≠ j := by rw [fits]; exact here
      simpa [BeaconState.putValidator, Array.getElem?_set, other, mod, here] using there
  -- The third loop inserts only at recorded positions, and keeps each of them.
  have keys : ∀ j : Nat, (∃ t : Gwei, out[j]? = some t) ↔ ∃ t, thresholds[j]? = some t := by
    have both := foldlM_ok_invariant_of_mem (xs := thresholds.toList)
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        ∀ j : Nat, (∃ t : Gwei, st.2[j]? = some t) ↔ ∃ t, thresholds[j]? = some t)
      (fun st (e : Nat × Gwei) st' member held step => by
        obtain ⟨b, th⟩ := st
        obtain ⟨b', th'⟩ := st'
        obtain ⟨j0, t0⟩ := e
        have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
        intro j
        obtain ⟨v, -, ⟨-, -, rfl⟩ | ⟨-, _, -, -, rfl⟩⟩ := raiseThresholdStep_ok step <;>
        · dsimp only
          rw [Std.TreeMap.getElem?_insert]
          split
          · rename_i equal
            have equal : j0 = j := by simpa using equal
            subst equal
            exact ⟨fun _ => ⟨t0, found⟩, fun _ => ⟨_, rfl⟩⟩
          · exact held j)
      (fun j => Iff.rfl) fold
    exact both
  obtain ⟨x, atCreds, caseA⟩ := loopA i v found
  obtain ⟨y, atFirst, credsB, lowB⟩ := loopB i x atCreds
  obtain ⟨m, atMerged, credsC, untouched⟩ := loopC i y atFirst
  refine ⟨m, atMerged, ?_⟩
  cases hOut : out[i]? with
  | some t =>
    obtain ⟨t', recordedT⟩ := (keys i).mp ⟨t, hOut⟩
    obtain ⟨m', found', le⟩ := MassConsolidation.Ranked.processValidatorPqRegistrations_thresholds
      ok hOut
    obtain rfl := Option.some.inj (found'.symm.trans atMerged)
    refine .inl ⟨t, rfl, ?_, le⟩
    rcases caseA with ⟨-, compounding⟩ | ⟨none, -⟩
    · simpa only [hasCompoundingWithdrawalCredential, credsC, credsB] using compounding
    · rw [none] at recordedT
      cases recordedT
  | none =>
    have notRecorded : thresholds[i]? = none := by
      cases h : thresholds[i]? with
      | none => rfl
      | some t =>
        obtain ⟨t', there⟩ := (keys i).mpr ⟨t, h⟩
        rw [hOut] at there
        cases there
    rcases caseA with ⟨⟨t, recorded⟩, -⟩ | ⟨-, rfl⟩
    · rw [notRecorded] at recorded
      cases recorded
    · rw [untouched notRecorded]
      exact .inr ⟨rfl, credsB, lowB⟩

/-- At Heze the bound is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem capBoundAt_heze_le (caps : CapOrder preset) (v : Validator) :
    capBoundAt preset .hegota v ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  rw [capBoundAt_of_lt_pq (by decide)]
  simp only [withdrawalMaxEffectiveBalance, show ¬ Fork.pq ≤ Fork.hegota by decide,
    show Fork.pectra ≤ Fork.hegota by decide, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, getMaxEffectiveBalance]
  split
  · exact UInt64.le_refl _
  · exact caps.compounding

/-- At the PQ upgrade each validator stays within its own cap, from capped Heze balances.

Its bound does not fall.

A registered compounding validator holds a threshold at least its effective balance.

Any other keeps its credentials and takes the threshold `MAX_EFFECTIVE_BALANCE_ELECTRA`.

Its effective balance does not rise, so it stays within its Heze cap. -/
private theorem upgradeToPq_at {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (caps : CapOrder preset) (ok : upgradeToPq config pre = .ok post) {i : Nat} {v w : Validator}
    (before : pre.validators.data[i]? = some v) (after : post.validators.data[i]? = some w) :
    (v.effectiveBalance ≤ capBoundAt preset .hegota v →
        w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .pq w) ∧
      capBoundAt preset .hegota v ≤ capBoundAt preset .pq w ∧
      preset.MIN_ACTIVATION_BALANCE ≤ w.sweepThreshold := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergedOk
  have assigned := upgradeToPq_validators ok mergedOk
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at assigned
  obtain ⟨size, -⟩ := computeValidators_spec assigned
  obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp after
  have inMerged : i < merged.validators.data.size := size ▸ inPost
  obtain ⟨credsW, effectiveW, -⟩ := computeValidators_kept assigned i inMerged inPost
  have threshold := computeValidators_sweepThreshold_eq assigned i inMerged inPost
  obtain ⟨m, atMerged, cases⟩ :=
    processValidatorPqRegistrations_at (pre := removeUnfinalizedRegistrations pre) pass before
  obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem inMerged).symm.trans atMerged)
  have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
  have pectra : Fork.pectra ≤ Fork.pq := by decide
  rcases cases with ⟨t, recorded, compounding, low⟩ | ⟨none, sameCreds, low⟩
  · -- The threshold, at least the effective balance, is the cap, from the Electra maximum.
    have compW : hasCompoundingWithdrawalCredential post.validators.data[i] = true := by
      simpa only [hasCompoundingWithdrawalCredential, credsW] using compounding
    have tW : post.validators.data[i].sweepThreshold = t := by
      rw [threshold, Std.TreeMap.getD_eq_getD_getElem?, recorded, Option.getD_some]
    have cap : withdrawalMaxEffectiveBalance preset .pq post.validators.data[i] = t := by
      simp only [withdrawalMaxEffectiveBalance, pq, compW, decide_true, Bool.and_self,
        ↓reduceIte, tW]
    refine ⟨fun _ => by rw [cap, effectiveW]; exact low, ?_, ?_⟩
    · rw [capBoundAt_of_pq pq compW]
      exact UInt64.le_trans (capBoundAt_heze_le caps v) Std.right_le_max
    · rw [tW]
      exact processValidatorPqRegistrations_sweepThresholdsFloored caps.compounding pass i t
        recorded
  · -- Any other position keeps its Heze cap: its threshold is `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    have tW : post.validators.data[i].sweepThreshold = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
      rw [threshold, Std.TreeMap.getD_eq_getD_getElem?, none, Option.getD_none]
    have compW : hasCompoundingWithdrawalCredential post.validators.data[i] =
        hasCompoundingWithdrawalCredential v := by
      simp only [hasCompoundingWithdrawalCredential, credsW, sameCreds]
    have cap : withdrawalMaxEffectiveBalance preset .pq post.validators.data[i] =
        capBoundAt preset .hegota v := by
      rw [capBoundAt_of_lt_pq (by decide)]
      have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
      have pectraHeze : Fork.pectra ≤ Fork.hegota := by decide
      unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
      rw [compW, tW]
      cases hasCompoundingWithdrawalCredential v <;>
        simp [pectra, notPq, pectraHeze]
    refine ⟨fun bounded => ?_, ?_, ?_⟩
    · rw [cap, effectiveW]
      exact UInt64.le_trans low bounded
    · rw [← cap]
      exact withdrawalMaxEffectiveBalance_le_capBoundAt _
    · rw [tW]
      exact caps.compounding

/-- The upgrade to PQ keeps each effective balance at most its bound, at any epoch.

Each validator stays within its own cap, which is at most its bound. -/
private theorem capped_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    (ok : upgradeToPq config pre = .ok post)
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ capBoundAt preset .hegota v) :
    ∀ w ∈ post.validators.data, w.effectiveBalance ≤ capBoundAt preset .pq w := by
  intro w member
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have inPre : i < pre.validators.data.size := by
    rw [← upgradeToPq_validators_size ok]
    exact inside
  have at_ := upgradeToPq_at caps ok (Array.getElem?_eq_getElem inPre)
    (Array.getElem?_eq_getElem inside)
  exact UInt64.le_trans (at_.1 (capped _ (Array.getElem_mem inPre)))
    (withdrawalMaxEffectiveBalance_le_capBoundAt _)

/-- A successful upgrade to PQ is not at `FAR_FUTURE_EPOCH`.

It writes the set of the epoch after its own. -/
private theorem currentEpoch_ne_far {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH := by
  have fits := upgradeToPq_epoch_lt ok
  intro same
  have value := congrArg UInt64.toNat same
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [far] at value
  omega

/-- The upgrade to PQ, at the PQ fork epoch, is a cap step.

An exit it lowers is lowered to the fork epoch, outside the exit queue.

It reads each validator through R1's consolidation merge, then `upgradePqValidator`.

A source exits at the fork epoch with no effective balance.

Let every registration name a validator with no exit.

Then a source had none.

The upgrade writes the set of the epoch after its own (`currentEpoch_ne_far`).

So the fork epoch is below FAR, and a retired or slashed exit stays. -/
private theorem CapStepR.upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide))
    (ok : upgradeToPq config pre = .ok post)
    (due : getCurrentEpoch pre = config.PQ_FORK_EPOCH) (slot : post.slot = pre.slot) :
    CapStepR config pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  -- The filter of the upgrade keeps each registration it keeps eligible.
  have keeps := mergeCap_merge (Q := True)
    (fun _ => registered.removeUnfinalizedRegistrations) mergedOk
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToPq_validators ok mergedOk)
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  have live := currentEpoch_ne_far ok
  have sizePre : post.validators.data.size = pre.validators.data.size := size.trans keeps.1
  -- Each validator is the old one through the merge, then `upgradePqValidator`.
  have each (i : Nat) (v : Validator) (before : pre.validators.data[i]? = some v) :
      ∃ m w, post.validators.data[i]? = some w ∧
        MergeCap True (getCurrentEpoch pre) v m ∧ ∃ registered data u,
          upgradePqValidator (getCurrentEpoch pre)
            config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY registered m = .ok u ∧
          ∃ t : Gwei, w = { upgradePqKeys data u with sweepThreshold := t } := by
    obtain ⟨m, read, keep⟩ := keeps.2 i v before
    obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
    have inPost : i < post.validators.data.size := size ▸ inMerged
    obtain ⟨u, stepped, keys⟩ := spec i inMerged inPost
    rw [readEq, mergedEpoch] at stepped
    exact ⟨m, post.validators.data[i], Array.getElem?_eq_getElem inPost, keep, _, _, u, stepped,
      _, keys⟩
  -- An exit before the merge stays through it: a source had none.
  have kept {v m : Validator} (keep : MergeCap True (getCurrentEpoch pre) v m)
      (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
      m.exitEpoch = v.exitEpoch ∧ m.withdrawableEpoch = v.withdrawableEpoch := by
    rcases keep.2.2.1 with same | ⟨far, -⟩
    · exact same
    · exact absurd (far trivial) exited
  -- Below the current epoch, an exit is not FAR.
  have below {v : Validator} (le : v.exitEpoch ≤ getCurrentEpoch pre) :
      v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at le
    exact live (UInt64.le_antisymm (by
      have bound := (getCurrentEpoch pre).toNat_lt
      apply UInt64.le_iff_toNat_le.mpr
      change _ ≤ 18446744073709551615
      omega) le)
  refine {
    capped := ?_
    monotone := ?_
    forward := ?_
    forks := by decide
    proposers := fun early => absurd early (by decide)
    targetsAt := fun early => absurd early (by decide)
    capRises := fun back => absurd back (by decide)
    retired := ?_
    withdrawal := ?_
    appended := ?_
    frozen := ?_
    unqueued := ?_
    live := ?live
    floored := ?floored
    bounded := ?bounded }
  case live =>
    -- Each validator is within its own cap after the upgrade.
    intro _ _ capped _ _ _ w member _
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have insideOld : i < pre.validators.data.size := sizePre ▸ inside
    exact (upgradeToPq_at caps ok (Array.getElem?_eq_getElem insideOld)
      (Array.getElem?_eq_getElem inside)).1 (capped _ (Array.getElem_mem insideOld))
  case floored =>
    -- Every threshold the upgrade writes is at least `MIN_ACTIVATION_BALANCE`.
    intro _ _ _ w member
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have insideOld : i < pre.validators.data.size := sizePre ▸ inside
    exact (upgradeToPq_at caps ok (Array.getElem?_eq_getElem insideOld)
      (Array.getElem?_eq_getElem inside)).2.2
  case bounded =>
    -- Every threshold the upgrade writes is at most `MAX_EFFECTIVE_BALANCE_PQ`.
    intro _ capped _
    exact upgradeToPq_sweepThresholdsBounded caps capped ok
  · exact capped_upgradeToPq caps ok
  · intro i v found
    have inside : i < post.validators.data.size := sizePre ▸ (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨_, Array.getElem?_eq_getElem inside,
      (upgradeToPq_at caps ok found (Array.getElem?_eq_getElem inside)).2.1⟩
  · rw [getCurrentEpoch, getCurrentEpoch, slot]
    exact UInt64.le_refl _
  · intro _ i v w before after retiredExit flag withdrawn
    obtain ⟨m, w', read, keep, _, _, u, stepped, _, rfl⟩ := each i v before
    obtain rfl := Option.some.inj (read.symm.trans after)
    obtain ⟨exitSame, withdrawSame⟩ := kept keep (below retiredExit)
    obtain ⟨slashed, _, _, _, _, _, retired⟩ := upgradePqValidator_epochs stepped
    have mRetired := retired (exitSame ▸ retiredExit) (withdrawSame ▸ withdrawn)
    exact ⟨slashed.trans (keep.1.trans flag), mRetired.1.trans exitSame,
      mRetired.2.trans withdrawSame⟩
  · intro i v w before after
    obtain ⟨m, w', read, keep, _, _, u, stepped, _, rfl⟩ := each i v before
    obtain rfl := Option.some.inj (read.symm.trans after)
    obtain ⟨slashed, _, _, _, lower, keptSlashed, _⟩ := upgradePqValidator_epochs stepped
    refine ⟨fun flag assigned => ?_, ?_⟩
    · obtain ⟨exitSame, withdrawSame⟩ := kept keep assigned
      have mFlag : m.slashed = true := keep.1.trans flag
      refine ⟨slashed.trans mFlag, ?_, (keptSlashed mFlag).trans withdrawSame⟩
      intro far
      replace far : u.exitEpoch = FAR_FUTURE_EPOCH := far
      rw [far, exitSame] at lower
      exact assigned (UInt64.le_antisymm (by
        have bound := v.exitEpoch.toNat_lt
        apply UInt64.le_iff_toNat_le.mpr
        change _ ≤ 18446744073709551615
        omega) lower)
    · intro _ unslashed flag
      exact Bool.noConfusion (unslashed.symm.trans (keep.1.symm.trans (slashed.symm.trans flag)))
  · intro _ j w outside after _
    have inside := (Array.getElem?_eq_some_iff.mp after).1
    omega
  · intro i v w before after assigned
    obtain ⟨m, w', read, keep, _, _, u, stepped, _, rfl⟩ := each i v before
    obtain rfl := Option.some.inj (read.symm.trans after)
    obtain ⟨exitSame, -⟩ := kept keep assigned
    obtain ⟨_, credentials, _, exit, _⟩ := upgradePqValidator_epochs stepped
    refine ⟨?_, fun compound => ?_⟩
    · rcases exit with same | lowered
      · exact .inl (same.trans exitSame)
      · exact .inr ⟨Nat.le_refl _, lowered.trans due⟩
    · -- A validator with an assigned exit holds no registration, so the merge keeps its test.
      rw [← keep.2.1.resolve_right fun ⟨far, _⟩ => assigned (far trivial)]
      simpa only [hasCompoundingWithdrawalCredential, upgradePqKeys_withdrawalCredentials,
        credentials] using compound
  · intro i v w before after assigned
    obtain ⟨m, w', read, keep, _, _, u, stepped, _, rfl⟩ := each i v before
    obtain rfl := Option.some.inj (read.symm.trans after)
    obtain ⟨exitSame, -⟩ := kept keep assigned
    obtain ⟨_, _, _, _, lower, _⟩ := upgradePqValidator_epochs stepped
    intro far
    replace far : u.exitEpoch = FAR_FUTURE_EPOCH := far
    rw [far, exitSame] at lower
    exact assigned (UInt64.le_antisymm (by
      have bound := v.exitEpoch.toNat_lt
      apply UInt64.le_iff_toNat_le.mpr
      change _ ≤ 18446744073709551615
      omega) lower)

private theorem CapStepR.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (registered : t.val.fork = .pq → ∀ (heze : .hegota ≤ s.fork) (before : s.fork < .pq),
      RegisteredValidatorsEligible.Eligible s.state ⟨heze, before⟩)
    (ok : upgradeNext config checks s = .ok t)
    (due : t.val.fork = .pq → getCurrentEpoch s.state = config.PQ_FORK_EPOCH) :
    CapStepR config s.state t.val.state ∧
      (t.val.fork < .glamsterdam → ∀ c, PartialsAt c s.state → PartialsAt c t.val.state) ∧
      (t.val.fork < .glamsterdam →
        (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      (t.val.fork < .glamsterdam →
        (.pectra ≤ t.val.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state → ScheduledFree t.val.state) := by
  have frame := upgradeFrame_upgradeNext ok
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨CapStep.carry (upgradeToAltair_spec upgraded).1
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
    exact ⟨CapStep.carry rfl caps (by change Fork.altair ≤ .bellatrix; decide),
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .bellatrix) impossible |>.elim,
      (fun _ _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.bellatrix ≤ .shapella; decide),
      fun _ _ _ impossible => (by decide : ¬ Fork.pectra ≤ .shapella) impossible |>.elim,
      (fun _ _ held => held.transfer rfl (fun _ _ b _ _ read low => ⟨b, read, low⟩)),
      fun _ _ held => held.reframe (Nat.le_refl _) (Nat.le_refl _) rfl rfl⟩
  · subst ok
    exact ⟨CapStep.carry rfl caps (by change Fork.shapella ≤ .dencun; decide),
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
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at computed
        obtain ⟨v, _, _, _, _, _, middle, balance, last, validator, rfl⟩ := computed
        obtain ⟨_, rfl⟩ := setBalance_ok balance
        obtain ⟨inside, rfl⟩ := setValidator_ok validator
        intro w member
        rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
        · exact bound w old
        · exact UInt64.zero_le))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ queued
    have compoundedStep : R _ _ := foldlM_ok_invariant (R _)
      (fun a index b previous computed => trans previous (by
        unfold queueCompoundingExcess at computed
        split at computed
        · split at computed
          · have excess := liftAccessor_ok.mp computed
            exact ⟨(CapStep.excess excess).1,
              fun bound w member => bound w
                (by rw [queueExcessActiveBalance_validators excess] at member; exact member),
              (fun bound held => (CapStep.excess (config := config) excess).2.1 held
                (fun v found _ => bound v (Array.mem_of_getElem? found))),
              (CapStep.excess (config := config) excess).2.2.1⟩
          · cases computed; exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩
        · cases computed; exact ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩))
      ⟨CapStepR.refl _, id, (fun _ => id), rfl⟩ compounded
    refine ⟨(CapStep.carry (s := state) (by rfl)
      caps (by decide) (by rfl)
      (by intro _ _ fulu; exact (by decide : ¬ Fork.fusaka ≤ .pectra) fulu |>.elim)
      (by intro _ _ _ electra entry member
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
          simpa [withdrawalMaxEffectiveBalance, capBoundAt, show ¬ Fork.pectra ≤ .dencun by decide,
            show ¬ Fork.pq ≤ .dencun by decide] using caps.activation)
      exact compoundedStep.2.2.1 (queuedStep.2.1 bound)
        (queuedStep.2.2.1 bound (held.transfer rfl
          (fun _ _ b _ _ read low => ⟨b, read, low⟩)))
    · intro _ cappedAll held
      have capped := cappedAll (show Fork.pectra ≤ .pectra by decide)
      have bound : ∀ v ∈ state.validators.data,
          v.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
        intro v member
        exact UInt64.le_trans (capped v member) (by
          simpa [withdrawalMaxEffectiveBalance, capBoundAt, show ¬ Fork.pectra ≤ .dencun by decide,
            show ¬ Fork.pq ≤ .dencun by decide] using caps.activation)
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
    refine ⟨CapStep.carry (upgradeToFulu_spec upgraded).1
      caps (by change Fork.pectra ≤ .fusaka; decide) frame.slot
      (fun _ _ => ?_) (fun _ _ held => ?_), ?_, fun _ _ held =>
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
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ⟨CapStep.carry (upgradeToGloas_spec upgraded).1
      caps (by change Fork.fusaka ≤ .glamsterdam; decide) frame.slot
      (fun early => (Nat.lt_irrefl _ early).elim)
      (fun early => (Nat.lt_irrefl _ early).elim),
      (fun early => (Nat.lt_irrefl _ early).elim),
      (fun early => (Nat.lt_irrefl _ early).elim),
      fun early => (Nat.lt_irrefl _ early).elim⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨CapStep.carry (upgradeHezeFields_lists state).1
      caps (by change Fork.glamsterdam ≤ .hegota; decide) frame.slot
      (fun early => ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim)
      (fun early => ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim),
      (fun early => ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim),
      (fun early => ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim),
      fun early => ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    refine ⟨?_, fun early => ((by decide : ¬ Fork.pq < .glamsterdam) early).elim,
      fun early => ((by decide : ¬ Fork.pq < .glamsterdam) early).elim,
      fun early => ((by decide : ¬ Fork.pq < .glamsterdam) early).elim⟩
    exact CapStepR.upgradeToPq caps (registered rfl
      (by change Fork.hegota ≤ .hegota; decide) (by change Fork.hegota < .pq; decide))
      upgraded
      (due rfl) frame.slot

private theorem preKeyCharge_upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t)
    (electra : .pectra ≤ s.fork) (early : t.val.fork < .glamsterdam)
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
    simp only [preKeyCharge, validators, balances, withdrawalMaxEffectiveBalance,
      show Fork.pectra ≤ .pectra from by decide,
      show Fork.pectra ≤ .fusaka from by decide, show ¬Fork.pq ≤ .pectra from by decide,
      show ¬Fork.pq ≤ .fusaka from by decide, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨_, _, rfl⟩ := ok
    exact (Nat.lt_irrefl _ early).elim
  · obtain ⟨_, _, rfl⟩ := ok
    exact ((by decide : ¬ Fork.hegota < .glamsterdam) early).elim
  · obtain ⟨_, _, rfl⟩ := ok
    exact ((by decide : ¬ Fork.pq < .glamsterdam) early).elim

/-- An upgrade to PQ that is due happens at the PQ fork epoch. -/
private theorem upgradeDue_pq_epoch {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (due : upgradeDue config s = true) (ok : upgradeNext config checks s = .ok t)
    (pq : t.val.fork = .pq) : getCurrentEpoch s.state = config.PQ_FORK_EPOCH := by
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  all_goals obtain ⟨_, _, rfl⟩ := ok
  all_goals try (simp at pq; done)
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq] at due
  exact due.2

/-- From Heze until PQ, every registration names a validator.

In that span each named validator has execution credentials and no exit. -/
private def RegAt (x : ForkedBeaconState preset) : Prop :=
  ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .pq), RegisteredValidatorsEligible x.state ⟨heze,
    before⟩

/-- Before Heze there is no registration. -/
private theorem RegAt.of_early {x : ForkedBeaconState preset} (early : x.fork < .hegota) :
    RegAt x := fun heze => absurd heze (Nat.not_le_of_lt early)

/-- A slot keeps it, and so does each upgrade. -/
private theorem RegAt.advanceSlot {x : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork}
    (held : RegAt x) (ok : advanceSlot config checks x.state = .ok advanced) :
    RegAt ⟨x.fork, advanced⟩ := fun heze before =>
  advanceSlot_registeredEligible ok (held heze before)

private theorem RegAt.upgradeNext {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) : RegAt y.val := fun late before =>
  upgradeNext_registeredEligible ok late before

/-- A step of a run keeps it. -/
private theorem RegAt.step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (held : RegAt x) : RegAt y := by
  cases step with
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact fun heze before => processBlock_registeredEligible blockRun.processedOk
      (held heze before)
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := RegAt)
      (fun _ upgraded => RegAt.upgradeNext upgraded) (held.advanceSlot slotOk) upgrades

private theorem CapStep.upgrades {s t : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (registered : .pq ≤ t.fork → RegAt s)
    (ok : processUpgrades config checks s = .ok t) :
    CapStepR config s.state t.state ∧
      (t.fork < .glamsterdam → ∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      (t.fork < .glamsterdam →
        (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      (.pectra ≤ s.fork → t.fork < .glamsterdam → ∀ candidate i,
        preKeyCharge candidate t.state i = preKeyCharge candidate s.state i) ∧
      (t.fork < .glamsterdam →
        (.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state → ScheduledFree t.state) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have reaches : next.val.fork ≤ t.fork :=
      processUpgrades_fork_le (forked := next.val) rest
    obtain ⟨first, partials, funded, scheduled⟩ :=
      CapStepR.upgrade caps
        (fun pq heze before => (registered (pq ▸ reaches) heze before).eligible) nextOk
        (upgradeDue_pq_epoch due nextOk)
    obtain ⟨last, assigned, retained, charge, reserve⟩ :=
      ih next (fun _ => RegAt.upgradeNext nextOk) rest
    exact ⟨first.trans last,
      (fun early c => assigned early c ∘ partials (Nat.lt_of_le_of_lt last.forks early) c),
      (fun early capped => retained early
          (capped_of_lt_pq (Nat.lt_of_le_of_lt last.forks (Nat.lt_trans early (by decide)))
            (first.capped (capped_lift capped))) ∘
        funded (Nat.lt_of_le_of_lt last.forks early) capped),
      fun electra early candidate i =>
        (charge (Nat.le_trans electra first.forks) early candidate i).trans
          (preKeyCharge_upgrade nextOk electra (Nat.lt_of_le_of_lt last.forks early)
            candidate i),
      fun early capped => reserve early
          (fun reached => capped_of_lt_pq
            (Nat.lt_of_le_of_lt last.forks (Nat.lt_trans early (by decide)))
            (first.capped (capped_lift (capped reached)))) ∘
        scheduled (Nat.lt_of_le_of_lt last.forks early)
          (fun reached => capped (Nat.le_trans reached last.forks))⟩
  | case2 s notDue =>
    cases ok
    exact ⟨CapStepR.refl _, fun _ _ => id, (fun _ _ => id), (fun _ _ _ _ => rfl), fun _ _ => id⟩

/-- A run keeps it. -/
private theorem RegAt.run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (held : RegAt x) : RegAt y := by
  induction run with
  | nil => exact held
  | snoc _ step ih => exact RegAt.step step ih

/-- Before Heze the upgrades need no premise. -/
private theorem CapStep.upgrades_early {s t : ForkedBeaconState preset}
    (caps : CapOrder preset) (early : t.fork < .hegota)
    (ok : processUpgrades config checks s = .ok t) :
    CapStepR config s.state t.state ∧
      (t.fork < .glamsterdam → ∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      (t.fork < .glamsterdam →
        (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.state) ∧
      (.pectra ≤ s.fork → t.fork < .glamsterdam → ∀ candidate i,
        preKeyCharge candidate t.state i = preKeyCharge candidate s.state i) ∧
      (t.fork < .glamsterdam →
        (.pectra ≤ t.fork → ∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        ScheduledFree s.state → ScheduledFree t.state) :=
  CapStep.upgrades caps (fun pq => absurd (Nat.lt_of_le_of_lt pq early) (by decide)) ok

private theorem CapStep.step {s t : ForkedBeaconState preset}
    (step : Step config checks s t)
    (caps : CapOrder preset)
    (early : t.fork < .glamsterdam) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have block := CapStepR.block caps blockRun.processedOk
    exact ⟨block.1, block.2.1 early⟩
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨first, partials, _⟩ := CapStepR.slot slotOk
    obtain ⟨last, assigned, _⟩ :=
      CapStep.upgrades_early caps (Nat.lt_trans early (by decide)) upgrades
    exact ⟨first.trans last, fun c => assigned early c ∘
      partials (Nat.lt_trans (Nat.lt_of_le_of_lt last.forks early) (by decide)) c⟩

/-- Each step of a run is a cap step, at every fork. -/
private theorem CapStepR.run_all {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset)
    (registered : .pq ≤ t.fork → RegAt s) :
    CapStepR config s.state t.state := by
  induction run with
  | nil => exact CapStepR.refl _
  | snoc pre step ih =>
    have later := step.chainStep.fork_le
    refine (ih
      (fun pq => registered (Nat.le_trans pq later))).trans ?_
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact (CapStepR.block caps blockRun.processedOk).1
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact (CapStepR.slot slotOk).1.trans
        (CapStep.upgrades caps
          (fun pq => (RegAt.run pre (registered pq)).advanceSlot slotOk) upgrades).1

/-- A validator's withdrawal cap is at least the maximum effective balance before Electra.

From PQ its sweep threshold must be at least `MIN_ACTIVATION_BALANCE`. -/
theorem minimum_cap
    (caps : CapOrder preset)
    {h : Fork} (v : Validator)
    (floor : .pq ≤ h → preset.MIN_ACTIVATION_BALANCE ≤ v.sweepThreshold) :
    preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v := by
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  rw [UInt64.le_iff_toNat_le]
  split
  · rename_i both
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    have floored := UInt64.le_iff_toNat_le.mp (floor both.1)
    omega
  · split
    · split <;> omega
    · exact Nat.le_refl _

/-- Before PQ a validator's withdrawal cap is at least the maximum effective balance. -/
theorem minimum_cap_of_lt_pq (caps : CapOrder preset) {h : Fork} (early : h < .pq)
    (v : Validator) : preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset h v :=
  minimum_cap caps v fun pq => absurd pq (Nat.not_le_of_lt early)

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

private theorem CapStep.run_of {g s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (shared : Run config checks g s)
    (caps : CapOrder preset)
    (base : CapStepR config g.state s.state ∧
      (∀ c, PartialsAt c g.state → PartialsAt c s.state) ∧
      (Invariant g.state → Invariant s.state) ∧
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch s.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance s.state))
    (Q : ∀ {a}, Run config checks s a → Prop) (initial : Q .nil)
    (next : ∀ {a b}, (pre : Run config checks s a) → (step : Step config checks a b) →
      b.fork < .glamsterdam → CapStepR config g.state a.state →
      (∀ c, PartialsAt c g.state → PartialsAt c a.state) →
      (Invariant g.state → Invariant a.state) →
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch a.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance a.state) →
      Q pre → Q (pre.snoc step))
    (early : t.fork < .glamsterdam) :
    (CapStepR config g.state t.state ∧ (∀ c, PartialsAt c g.state → PartialsAt c t.state) ∧
      (Invariant g.state → Invariant t.state) ∧
      (Genesis (config := config) (checks := checks) g → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state)) ∧
      Q run := by
  induction run with
  | nil => exact ⟨base, initial⟩
  | snoc pre step ih =>
    obtain ⟨⟨first, assigned, invariant, funded⟩, carried⟩ :=
      ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early)
    refine ⟨?_, next pre step early first assigned invariant funded carried⟩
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
      have capped := first.capped (capped_lift genesis.effectiveBalance_capped)
      have targets := first.targets (Nat.lt_of_le_of_lt last.forks early) initialTargets
      have assigned := (assigned False initialPartials.at).old
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps blockRun.processedOk).2.2.1 early
          (activationExitOrder_of_lt_pq (Nat.lt_trans early (by decide))
            ((shared.append pre).activationExitOrder genesis)) valid.exitsOrdered assigned
          finiteBefore capped
          valid.balancesMatch
          (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
            (shared.append pre).chainSteps (Nat.lt_trans early (by decide))).2
          (fun altair => ((shared.append pre).syncCommittee_activation_assigned genesis altair).1)
          held
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        obtain ⟨slotStep, _, slotFunded, _⟩ := CapStepR.slot slotOk
        obtain ⟨upStep, _, upFunded, _⟩ :=
          CapStep.upgrades_early caps (Nat.lt_trans early (by decide)) upgrades
        exact upFunded early (capped_of_lt_pq
            (Nat.lt_of_le_of_lt upStep.forks (Nat.lt_trans early (by decide)))
            (slotStep.capped capped))
          (slotFunded (Nat.lt_of_le_of_lt upStep.forks early) caps.activation aligned.1
            (minimum_cap_of_lt_pq caps
              (Nat.lt_of_le_of_lt upStep.forks (Nat.lt_trans early (by decide))))
            valid.balancesMatch targets held)

private theorem CapStepR.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset)
    (early : t.fork < .glamsterdam) :
    CapStepR config s.state t.state ∧ (∀ c, PartialsAt c s.state → PartialsAt c t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (Genesis (config := config) (checks := checks) s → MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  (CapStep.run_of run .nil caps
    ⟨CapStepR.refl _, fun _ => id, id,
      fun genesis _ _ => genesis_unassigned_eligible_balance genesis⟩
    (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) early).1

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
    (early : x.fork < .glamsterdam) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    UnassignedEligibleBalance x.state ∧ ScheduledFree x.state := by
  let Q := fun {a} (_ : Run config checks g a) =>
    getCurrentEpoch a.state < FAR_FUTURE_EPOCH → ScheduledFree a.state
  have whole := CapStep.run_of run .nil caps
    ⟨CapStepR.refl _, fun _ => id, id, fun h _ _ => genesis_unassigned_eligible_balance h⟩
    Q (fun _ => genesis_scheduled_reserve genesis)
    (fun {a b} pre step before first assigned invariant funded held => by
      intro finiteB
      have last := (CapStep.step step caps before).1
      have finiteA := UInt64.lt_of_le_of_lt last.forward finiteB
      have valid := invariant genesis.invariant
      have capped := first.capped (capped_lift genesis.effectiveBalance_capped)
      obtain ⟨partials, targets⟩ := genesis_reached_queues True genesis
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact (CapStepR.block caps blockRun.processedOk).2.2.2.2
          before (activationExitOrder_of_lt_pq (Nat.lt_trans before (by decide))
            (pre.activationExitOrder genesis)) valid.exitsOrdered (assigned True partials)
          capped valid.balancesMatch
          (by obtain ⟨_, _, _, _, initialized⟩ := genesis
              exact (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
                pre.chainSteps (Nat.lt_trans before (by decide))).2)
          (fun altair => (pre.syncCommittee_activation_bounded genesis altair).1)
          (held finiteA)
      | slot ok =>
        obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
        have slot := CapStepR.slot slotOk
        have upgrade :=
          CapStep.upgrades_early caps (Nat.lt_trans before (by decide)) upgrades
        exact upgrade.2.2.2.2 before (fun _ => capped_of_lt_pq
            (Nat.lt_of_le_of_lt upgrade.1.forks (Nat.lt_trans before (by decide)))
            (slot.1.capped capped))
          (slot.2.2.2 (Nat.lt_of_le_of_lt last.forks before) valid finiteA caps.activation aligned
            (minimum_cap_of_lt_pq caps
              (Nat.lt_of_le_of_lt upgrade.1.forks (Nat.lt_trans before (by decide))))
            (first.targetsAt (Nat.lt_of_le_of_lt last.forks before) True targets)
            (funded genesis aligned finiteA) (held finiteA))) early
  exact ⟨whole.1.2.2.2 genesis aligned finite, whole.2 finite⟩

theorem run_scheduled_reserve {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (early : x.fork < .glamsterdam) (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    ScheduledEligibleBalance x.state :=
  fun _ => (run_scheduled_walk run genesis caps aligned early finite).2

/-- A key without an activation epoch keeps its effective balance funded.

From Electra, the eligible keys that are not yet active also keep their activation reserve. -/
theorem run_eligible_balance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (early : x.fork < .glamsterdam)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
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
    (aligned : MaxEffectiveBalancesAligned preset) (early : x.fork < .glamsterdam)
    (finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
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

private theorem preKeyCharge_pending {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (candidate : Nat → Bool)
    (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) (activation : ActivationExitOrder s)
    (exits : ExitsOrdered s) (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (budget : Nat)
    (funded : (∑ i ∈ Finset.range t.validators.data.size,
      if (s.validators.data[i]?.map (fun v =>
        decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch s).toNat))).getD false then 0
      else ((t.balances.data[i]?.map UInt64.toNat).getD 0) -
        ((s.balances.data[i]?.map UInt64.toNat).getD 0)) +
      (t.depositBalanceToConsume electra).toNat ≤ budget) :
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

private theorem preKeyCharge_epoch {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (early : f < .glamsterdam)
    (activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE)
    (aligned : MaxEffectiveBalancesAligned preset)
    (minimum : ∀ v : Validator,
      preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v)
    (valid : Invariant s) (ordered : ActivationExitOrder s) (targets : AssignedTargets s)
    (held : UnassignedEligibleBalance s) (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (candidate : Nat → Bool)
    (pendingLaw : ∀ (a b : BeaconState preset f),
      processPendingDeposits config checks a electra = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume electra).toNat ≤
          (a.depositBalanceToConsume electra).toNat +
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (ok : processEpoch config checks s = .ok t) :
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat +
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat := by
  let cap := config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
  let pendingStage : EpochStage → Bool := fun k =>
    match k with | .pendingDeposits => true | _ => false
  let total (a : BeaconState preset f) :=
    (∑ i ∈ Finset.range a.validators.data.size, preKeyCharge candidate a i) +
      (a.depositBalanceToConsume electra).toNat
  let Q (rest : List EpochStage) (a : BeaconState preset f) :=
    (EpochStage.justification ∈ rest → rest = EpochStage.epochStages ∧ a = s) ∧
      a.slot = s.slot ∧
      ActivationExitOrder a ∧ ExitsOrdered a ∧
      a.finalizedCheckpoint.epoch ≤ getCurrentEpoch s ∧
      total a + cap * rest.countP pendingStage ≤ total s + cap
  have finalized : s.finalizedCheckpoint.epoch ≤ getCurrentEpoch s :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le s)))
  have start : Q EpochStage.epochStages s := by
    refine ⟨fun _ => ⟨rfl, rfl⟩, rfl, ordered, valid.exitsOrdered, finalized, ?_⟩
    simp [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
      EpochStage.tailStages, pendingStage]
  have whole := CapStep.epoch_of Q start (fun k rest a b edge previous matched funded state => by
    obtain ⟨first, slot, activationOrder, exits, checkpoint, budget⟩ := state
    have finiteA : getCurrentEpoch a < FAR_FUTURE_EPOCH := by
      simpa only [getCurrentEpoch, slot] using finite
    have scheduleStep := epoch_schedule_step edge first
    refine ⟨scheduleStep.1, edge.slot_eq.trans slot,
      activationExitOrder_of_lt_pq (config := config) (Nat.lt_trans early (by decide))
        (edge.activationExitOrder (Nat.lt_trans early (by decide))
          fun v member => .inl (activationOrder v member)),
      ?_, scheduleStep.2 valid checkpoint, ?_⟩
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
          simpa only [total, cap, Nat.add_assoc] using paid
        omega
      · have indexable : a.RegistryIndexable :=
          BeaconState.RegistryWithinLimit.indexable (a.validators.bound early)
        have keywise := preKeyCharge_epochEdge edge pending (Nat.lt_trans early (by decide))
          electra indexable activation
          (funded early activation aligned.1 minimum valid.balancesMatch targets held)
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
  simpa only [total, cap, List.countP_nil, Nat.mul_zero, Nat.add_zero]
    using whole.2.2.2.2.2.2.2.2

private theorem preKeyCharge_slot {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (candidate : Nat → Bool)
    (epochBound : ∀ (a b : BeaconState preset f),
      processSlot s = .ok a →
      getCurrentEpoch s < FAR_FUTURE_EPOCH →
      a.validators = s.validators → a.balances = s.balances →
      a.slot = s.slot → a.depositBalanceToConsume = s.depositBalanceToConsume →
      processEpoch config checks a = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
            (s.depositBalanceToConsume electra).toNat +
              config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (ok : advanceSlot config checks s = .ok t) :
    (∑ i ∈ Finset.range t.validators.data.size, preKeyCharge candidate t i) +
      (t.depositBalanceToConsume electra).toNat ≤
        (∑ i ∈ Finset.range s.validators.data.size, preKeyCharge candidate s i) +
          (s.depositBalanceToConsume electra).toNat +
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat *
              ((getCurrentEpoch t).toNat - (getCurrentEpoch s).toNat) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have slot := (frame_processSlot run.cachedOk).slot
  have sum := run.next_toNat
  have fields : run.cached.validators = s.validators ∧ run.cached.balances = s.balances ∧
      run.cached.depositBalanceToConsume = s.depositBalanceToConsume := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases run.epochedOk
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

private theorem preKeyCharge_upgrades {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork)
    (candidate : Nat → Bool)
    (charge : ∀ i, preKeyCharge candidate t.state i = preKeyCharge candidate s.state i)
    (ok : processUpgrades config checks s = .ok t) :
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (t.state.depositBalanceToConsume (Nat.le_trans electra
        (processUpgrades_fork_le ok))).toNat =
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
  rw [total, carry]

private theorem preKeyCharge_step {s t : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (electra : .pectra ≤ s.fork) (early : t.fork < .glamsterdam)
    (candidate : Nat → Bool)
    (blocks : ∀ (engine : ExecutionEngine preset s.fork)
      (block : BeaconBlock preset s.fork) (b : BeaconState preset s.fork),
      processBlock config checks engine s.state block = .ok b →
      (∑ i ∈ Finset.range b.validators.data.size, preKeyCharge candidate b i) +
        (b.depositBalanceToConsume electra).toNat ≤
          (∑ i ∈ Finset.range s.state.validators.data.size,
            preKeyCharge candidate s.state i) + (s.state.depositBalanceToConsume electra).toNat)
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
            (s.state.depositBalanceToConsume electra).toNat +
              config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (step : Step config checks s t) :
    (∑ i ∈ Finset.range t.state.validators.data.size, preKeyCharge candidate t.state i) +
      (if h : .pectra ≤ t.fork then (t.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range s.state.validators.data.size, preKeyCharge candidate s.state i) +
          (s.state.depositBalanceToConsume electra).toNat +
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat *
              ((getCurrentEpoch t.state).toNat - (getCurrentEpoch s.state).toNat) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have bound := blocks engine signed.message _ run.processedOk
    have slot := (frame_processBlock run.processedOk).slot
    simpa only [electra, ↓reduceDIte, getCurrentEpoch, slot, Nat.sub_self, Nat.mul_zero,
      Nat.add_zero] using bound
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have bound := preKeyCharge_slot electra candidate epochs slotOk
    have up := CapStep.upgrades_early caps (Nat.lt_trans early (by decide)) upgrades
    have unchanged := preKeyCharge_upgrades (s := ⟨s.fork, advanced⟩) electra candidate
      (up.2.2.2.1 electra early candidate) upgrades
    have slot := processUpgrades_slot upgrades
    have later : Fork.pectra ≤ t.fork :=
      Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, advanced⟩) upgrades)
    simp only [later, ↓reduceDIte]
    rw [unchanged]
    simpa only [getCurrentEpoch, slot] using bound

theorem preKeyCharge_run {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (head : Run config checks x u)
    (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (early : u.fork < .glamsterdam)
    (candidate : Nat → Bool)
    (pendingLaw : ∀ {f : Fork} (a b : BeaconState preset f) (e : .pectra ≤ f),
      f < .glamsterdam → processPendingDeposits config checks a e = .ok b → BalancesMatch a →
      (∑ i ∈ Finset.range b.validators.data.size,
        if (a.validators.data[i]?.map (fun v =>
          decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch a).toNat))).getD false then 0
        else ((b.balances.data[i]?.map UInt64.toNat).getD 0) -
          ((a.balances.data[i]?.map UInt64.toNat).getD 0)) +
        (b.depositBalanceToConsume e).toNat ≤ (a.depositBalanceToConsume e).toNat +
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (blockLaw : ∀ {f : Fork} (a b : BeaconState preset f)
      (engine : ExecutionEngine preset f) (block : BeaconBlock preset f),
      f < .glamsterdam → processBlock config checks engine a block = .ok b →
      b.depositBalanceToConsume = a.depositBalanceToConsume) :
    (∑ i ∈ Finset.range u.state.validators.data.size, preKeyCharge candidate u.state i) +
      (if h : .pectra ≤ u.fork then (u.state.depositBalanceToConsume h).toNat else 0) ≤
        (∑ i ∈ Finset.range x.state.validators.data.size, preKeyCharge candidate x.state i) +
          (x.state.depositBalanceToConsume electra).toNat +
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat *
              ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) := by
  let total (a : ForkedBeaconState preset) :=
    (∑ i ∈ Finset.range a.state.validators.data.size, preKeyCharge candidate a.state i) +
      (if h : .pectra ≤ a.fork then (a.state.depositBalanceToConsume h).toNat else 0)
  let cap := config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
  let Q := fun {a : ForkedBeaconState preset} (_ : Run config checks x a) =>
    .pectra ≤ a.fork ∧ getCurrentEpoch x.state ≤ getCurrentEpoch a.state ∧
      total a ≤ total x + cap *
        ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat)
  have before := Nat.lt_of_le_of_lt (fork_le_of_chainSteps head.chainSteps) early
  have result := CapStep.run_of head shared caps
    (CapStepR.run shared caps before) Q
    ⟨electra, UInt64.le_refl _, by simp [total]⟩
    (fun {a b} pre step early first partials invariant funded previous => by
      have last := (CapStep.step step caps early).1
      refine ⟨Nat.le_trans previous.1 last.forks,
        UInt64.le_trans previous.2.1 last.forward, ?_⟩
      obtain ⟨_, initialTargets, initialProposers⟩ := genesis_assigned_queues genesis
      have valid := invariant genesis.invariant
      obtain ⟨_, _, _, phase0, initialized⟩ := genesis
      have earlyA := Nat.lt_of_le_of_lt last.forks early
      have reachable := shared.append pre
      have ordered := reachable.activationExitOrder ⟨_, _, _, phase0, initialized⟩
      have capped := first.capped
        (capped_lift (Genesis.effectiveBalance_capped ⟨_, _, _, phase0, initialized⟩))
      have targets := first.targets earlyA initialTargets
      have paid := preKeyCharge_step caps previous.1 early candidate
        (fun engine block after ok => by
          have charge := (CapStepR.block caps ok).2.2.2.1 previous.1 earlyA
            (first.proposers earlyA initialProposers) valid.balancesMatch
            (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
              reachable.chainSteps (Nat.lt_trans earlyA (by decide))).2
            (fun altair => (reachable.syncCommittee_activation_assigned
              ⟨_, _, _, phase0, initialized⟩ altair).1) candidate
          have summed := Finset.sum_le_sum (s := Finset.range after.validators.data.size)
            (fun i _ => charge i)
          rw [preKeyCharge_sum_range candidate a.state
            (frame_processBlock ok).registryGrows] at summed
          rw [blockLaw _ _ engine block earlyA ok]
          omega)
        (fun cached after cacheOk finiteA validators balances slot carry ok => by
          have held := funded ⟨_, _, _, phase0, initialized⟩ aligned finiteA
          have cacheValid := (frame_processSlot cacheOk).invariant valid
          have cacheTargets : AssignedTargets cached := by
            obtain ⟨_, rfl⟩ := processSlot_ok cacheOk
            exact targets
          have epoch := preKeyCharge_epoch previous.1 earlyA caps.activation aligned
            (minimum_cap_of_lt_pq caps (Nat.lt_trans earlyA (by decide))) cacheValid
            (by simpa only [ActivationExitOrder, validators] using
              activationExitOrder_of_lt_pq (Nat.lt_trans earlyA (by decide)) ordered)
            cacheTargets
            (held.transfer (congrArg (·.data) validators) (fun i v amount found pending read low =>
              ⟨amount, by rw [balances]; exact read, low⟩))
            (by simpa only [getCurrentEpoch, slot] using finiteA) candidate
            (fun c d ok matched => pendingLaw c d previous.1 earlyA ok matched) ok
          simpa only [preKeyCharge, validators, balances, carry] using epoch) step
      have prior := previous.2.2
      have low := UInt64.le_iff_toNat_le.mp previous.2.1
      have high := UInt64.le_iff_toNat_le.mp last.forward
      have difference : (getCurrentEpoch b.state).toNat - (getCurrentEpoch x.state).toNat =
          ((getCurrentEpoch a.state).toNat - (getCurrentEpoch x.state).toNat) +
            ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) := by omega
      dsimp only [total, cap] at prior ⊢
      simp only [previous.1, ↓reduceDIte] at paid prior
      rw [difference, Nat.mul_add]
      omega) early
  simpa only [Q, total, cap, electra, ↓reduceDIte] using result.2.2.2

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

theorem CapStep.processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    CapStep config s t ∧
      (BalancesMatch s → UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (.pectra ≤ f → BalancesMatch s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (BalancesMatch s → ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.processDeposit ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun matched held early => scheduled matched (held early)⟩

theorem CapStep.registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) :
    CapStep config s t ∧
      (f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      (.pectra ≤ f → f < .pq → preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        UnassignedEligibleBalance s → s.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH →
        ∀ (candidate : Nat → Bool) j, preKeyCharge candidate t j ≤ preKeyCharge candidate s j) ∧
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

theorem CapStep.proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (f < .glamsterdam → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.proposerSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    CapStep config s t ∧ (UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (AssignedPartials s → AssignedPartials t) ∧
      (f < .glamsterdam → AssignedProposers s → ∀ candidate i,
        preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, funded, partials, charge, scheduled⟩ := CapStepR.attesterSlashing ok
  exact ⟨step.toCapStep, funded, fun held => (partials False held.at).old, charge,
    fun held early => scheduled (held early)⟩

theorem CapStep.block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t) :
    CapStep config s t ∧
      (f < .glamsterdam → AssignedPartials s → AssignedPartials t) ∧
      (f < .glamsterdam → ActivationExitOrder s → ExitsOrdered s → AssignedPartials s →
        getCurrentEpoch s < FAR_FUTURE_EPOCH → EffectiveBalancesCapped s →
        BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (.pectra ≤ f → f < .glamsterdam → AssignedProposers s →
        BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
        ∀ candidate i,
          preKeyCharge candidate t i ≤ preKeyCharge candidate s i) ∧
      (f < .glamsterdam → ActivationExitOrder s → ExitsOrdered s →
        EffectiveBalancesCapped s → BalancesMatch s → PubkeysDistinct s →
        (∀ altair : .altair ≤ f ∧ f < .pq,
          ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList,
            ∃ (i : Nat) (v : Validator), s.validators.data[i]? = some v ∧ v.pubkey = key ∧
              v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
              v.activationEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1) →
        ScheduledEligibleBalance s → ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, charge, scheduled⟩ := CapStepR.block caps ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded, charge,
    fun early activation exits capped matched unique bounded held earlyPectra =>
      scheduled early activation exits
        (fun electra => (Nat.not_le_of_lt earlyPectra electra).elim) capped matched unique
        bounded (held earlyPectra)⟩

theorem CapStep.epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    CapStep config s t ∧ (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          ScheduledEligibleBalance t ((getCurrentEpoch s).toNat + 1)) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.epoch ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled (Nat.lt_trans early (by decide)) valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) :
    CapStep config s t ∧ (f < .pq → AssignedPartials s → AssignedPartials t) ∧
      (f < .glamsterdam →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        BalancesMatch s → AssignedTargets s →
        UnassignedEligibleBalance s → UnassignedEligibleBalance t) ∧
      (Invariant s → getCurrentEpoch s < FAR_FUTURE_EPOCH →
        preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE →
        MaxEffectiveBalancesAligned preset →
        (∀ v : Validator,
          preset.MAX_EFFECTIVE_BALANCE ≤ withdrawalMaxEffectiveBalance preset f v) →
        AssignedTargets s → UnassignedEligibleBalance s → ScheduledEligibleBalance s →
          ScheduledEligibleBalance t) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.slot ok
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun valid finite activation aligned caps _ unassigned held early =>
      scheduled (Nat.lt_trans early (by decide)) valid finite activation aligned caps
        (fun electra => (Nat.not_le_of_lt early electra).elim) unassigned (held early)⟩

theorem CapStep.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (registered : t.val.fork = .pq → ∀ (heze : .hegota ≤ s.fork) (before : s.fork < .pq),
      RegisteredValidatorsEligible.Eligible s.state ⟨heze, before⟩)
    (ok : upgradeNext config checks s = .ok t)
    (due : t.val.fork = .pq → getCurrentEpoch s.state = config.PQ_FORK_EPOCH) :
    CapStep config s.state t.val.state ∧
      (t.val.fork < .glamsterdam → AssignedPartials s.state → AssignedPartials t.val.state) ∧
      (t.val.fork < .glamsterdam →
        (∀ v ∈ s.state.validators.data,
          v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset s.fork v) →
        UnassignedEligibleBalance s.state → UnassignedEligibleBalance t.val.state) ∧
      (ScheduledEligibleBalance s.state → ScheduledEligibleBalance t.val.state) := by
  obtain ⟨step, partials, funded, scheduled⟩ := CapStepR.upgrade caps registered ok due
  exact ⟨step.toCapStep, fun early held => (partials early False held.at).old, funded,
    fun held early =>
      scheduled (Nat.lt_trans early (by decide))
        (fun reached => (Nat.not_le_of_lt early reached).elim)
        (held (Nat.lt_trans t.property early))⟩

/-- The upgrade to the next fork keeps each effective balance at most its bound, at any epoch.

From PQ each validator is within its own cap, which is at most `capBoundAt`. -/
theorem CapStep.upgrade_capped {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t)
    (capped : ∀ v ∈ s.state.validators.data, v.effectiveBalance ≤ capBoundAt preset s.fork v) :
    ∀ w ∈ t.val.state.validators.data, w.effectiveBalance ≤ capBoundAt preset t.val.fork w := by
  by_cases pq : t.val.fork = .pq
  · obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals obtain ⟨_, upgraded, rfl⟩ := ok
    all_goals try (simp at pq; done)
    exact capped_upgradeToPq caps upgraded capped
  · exact (CapStep.upgrade caps (fun reached => absurd reached pq) ok
      (fun reached => absurd reached pq)).1.capped capped

/-- An upgrade keeps each sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances before it must be within their bounds.

The upgrade to PQ needs no other premise: it writes thresholds within that maximum. -/
theorem CapStep.upgrade_bounded {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t)
    (capped : ∀ v ∈ s.state.validators.data, v.effectiveBalance ≤ capBoundAt preset s.fork v)
    (bounded : SweepThresholdsBounded s.state) : SweepThresholdsBounded t.val.state := by
  by_cases pq : t.val.fork = .pq
  · obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals obtain ⟨_, upgraded, rfl⟩ := ok
    all_goals try (simp at pq; done)
    exact upgradeToPq_sweepThresholdsBounded caps capped upgraded
  · exact (CapStep.upgrade caps (fun reached => absurd reached pq) ok
      (fun reached => absurd reached pq)).1.bounded caps capped bounded

/-- Along a run, each step is a cap step, and the invariant of the transition is kept.

Proved only before Gloas: the queued partial withdrawals stay assigned.

Proved only before Gloas: an unassigned validator keeps its eligible balance.

That needs a run from genesis, aligned caps and a finite epoch.

A run that reaches PQ needs one premise.

A registration from Heze must name a validator that can still merge. -/
theorem CapStep.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t)
    (caps : CapOrder preset)
    (registered : .pq ≤ t.fork → ∀ (heze : .hegota ≤ s.fork) (before : s.fork < .pq),
      RegisteredValidatorsEligible s.state ⟨heze, before⟩) :
    CapStep config s.state t.state ∧
      (t.fork < .glamsterdam → AssignedPartials s.state → AssignedPartials t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (t.fork < .glamsterdam → Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  ⟨(CapStepR.run_all run caps registered).toCapStep,
    fun early held => ((CapStepR.run run caps early).2.1 False held.at).old,
    fun held => Run.invariant held run,
    fun early => (CapStepR.run run caps early).2.2.2⟩

/-- From genesis the registrations hold, so no premise stays. -/
theorem CapStep.run_of_genesis {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (genesis : Genesis (config := config) (checks := checks) s)
    (caps : CapOrder preset) :
    CapStep config s.state t.state ∧
      (t.fork < .glamsterdam → AssignedPartials s.state → AssignedPartials t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (t.fork < .glamsterdam → Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  CapStep.run run caps fun _ heze => by
    rw [genesis.phase0] at heze
    exact absurd heze (by decide)

/-- A run that ends before PQ needs no premise. -/
theorem CapStep.run_of_lt_pq {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset) (early : t.fork < .pq) :
    CapStep config s.state t.state ∧
      (t.fork < .glamsterdam → AssignedPartials s.state → AssignedPartials t.state) ∧
      (Invariant s.state → Invariant t.state) ∧
      (t.fork < .glamsterdam → Genesis (config := config) (checks := checks) s →
        MaxEffectiveBalancesAligned preset →
        getCurrentEpoch t.state < FAR_FUTURE_EPOCH → UnassignedEligibleBalance t.state) :=
  CapStep.run run caps (fun pq => absurd pq (Nat.not_le_of_lt early))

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

/-- A block lowers no validator's own cap.

From PQ a switch to compounding credentials raises the cap to the validator's sweep threshold.

So from PQ every sweep threshold must be at least `MIN_ACTIVATION_BALANCE`, the cap it leaves. -/
theorem withdrawalMaxEffectiveBalance_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (caps : CapOrder preset)
    (floored : SweepThresholdsFloored s)
    (ok : processBlock config checks engine s block = .ok t) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStepR.block caps ok).1.capRises (Nat.le_refl _) caps floored i v found

/-- From Gloas, the payload of the parent lowers no validator's own cap. -/
theorem withdrawalMaxEffectiveBalance_processParentExecutionPayload {f : Fork}
    {s t : BeaconState preset f} {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (caps : CapOrder preset) (floored : SweepThresholdsFloored s)
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) (i : Nat)
    (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w := by
  let Rises (a b : BeaconState preset f) : Prop :=
    (SweepThresholdsFloored a → SweepThresholdsFloored b) ∧
      (SweepThresholdsFloored a → ∀ (i : Nat) (v : Validator),
        a.validators.data[i]? = some v → ∃ w, b.validators.data[i]? = some w ∧
          withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w)
  have ofStep {a b : BeaconState preset f} (step : CapStepR config a b) : Rises a b :=
    ⟨step.floored caps, step.capRises (Nat.le_refl _) caps⟩
  refine (processParentExecutionPayload_step_of Rises
    (fun _ => ⟨id, fun _ _ v found => ⟨v, found, UInt64.le_refl _⟩⟩)
    (fun one two => ⟨two.1 ∘ one.1, fun held i v found => by
      obtain ⟨w, atW, le⟩ := one.2 held i v found
      obtain ⟨x, atX, le'⟩ := two.2 (one.1 held) i w atW
      exact ⟨x, atX, UInt64.le_trans le le'⟩⟩)
    (fun _ validators => ⟨fun held pq w member => held pq w (by rw [← validators]; exact member),
      fun _ _ v found => ⟨v, by rw [validators]; exact found, UInt64.le_refl _⟩⟩)
    (fun ok => ofStep (CapStepR.withdrawalRequest ok).1)
    (fun ok => ofStep (CapStepR.consolidationRequest caps ok).1)
    (fun ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
      · exact ofStep (CapStepR.refl _)
      · exact ofStep (CapStepR.exit exited).1) ok).2 floored i v found

/-- A slot, with its epoch transition when it ends an epoch, lowers no validator's own cap. -/
theorem withdrawalMaxEffectiveBalance_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (caps : CapOrder preset) (floored : SweepThresholdsFloored s)
    (ok : advanceSlot config checks s = .ok t) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset f v ≤ withdrawalMaxEffectiveBalance preset f w :=
  (CapStepR.slot ok).1.capRises (Nat.le_refl _) caps floored i v found

/-- A slot, with its epoch transition when it ends an epoch, is a cap step. -/
theorem CapStep.advanceSlot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) : CapStep config s t :=
  (CapStepR.slot ok).1.toCapStep

/-- The upgrades due at a slot are a cap step. -/
theorem CapStep.processUpgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (registered : .pq ≤ t.fork → ∀ (heze : .hegota ≤ s.fork) (before : s.fork < .pq),
      RegisteredValidatorsEligible s.state ⟨heze, before⟩)
    (ok : processUpgrades config checks s = .ok t) : CapStep config s.state t.state :=
  (CapStep.upgrades caps registered ok).1.toCapStep

/-- An unslashed validator that has exited and is withdrawable keeps both, up to the epochs. -/
private def RetiredClean {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w) ∧
  ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s → v.slashed = false →
    v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch ≤ getCurrentEpoch t ∧ w.withdrawableEpoch ≤ getCurrentEpoch t

private theorem RetiredClean.of {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t)
    (delay : .pq ≤ h → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredClean s t := by
  refine ⟨fun i v found => ?_, fun i v w before after exited clean withdrawn => ?_⟩
  · obtain ⟨w, read, -⟩ := step.monotone i v found
    exact ⟨w, read⟩
  · obtain ⟨flag, exit, withdrawal⟩ :=
      step.retired delay i v w before after exited clean withdrawn
    exact ⟨flag, exit ▸ UInt64.le_trans exited step.forward,
      withdrawal ▸ UInt64.le_trans withdrawn step.forward⟩

private theorem RetiredClean.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : RetiredClean s t) (two : RetiredClean t u) : RetiredClean s u := by
  refine ⟨fun i v found => ?_, fun i v z before after exited clean withdrawn => ?_⟩
  · obtain ⟨w, read⟩ := one.1 i v found
    exact two.1 i w read
  · obtain ⟨w, middle⟩ := one.1 i v before
    obtain ⟨flag, exit, withdrawal⟩ := one.2 i v w before middle exited clean withdrawn
    exact two.2 i w z middle after exit flag withdrawal

/-- The PQ upgrade keeps it with no premise.

The merge keeps the slashing flag.

A source's two epochs become the upgrade epoch, the current one. -/
private theorem RetiredClean.upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (slot : post.slot = pre.slot) : RetiredClean pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have keeps := mergeCap_merge (Q := False) False.elim mergedOk
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToPq_validators ok mergedOk)
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  have epochEq : getCurrentEpoch post = getCurrentEpoch pre := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
  refine ⟨fun i v found => ?_, fun i v w before after exited clean withdrawn => ?_⟩
  · obtain ⟨m, read, -⟩ := keeps.2 i v found
    have inside : i < post.validators.data.size := size ▸ (Array.getElem?_eq_some_iff.mp read).1
    exact ⟨_, Array.getElem?_eq_getElem inside⟩
  · obtain ⟨m, read, keep⟩ := keeps.2 i v before
    obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
    have inside : i < post.validators.data.size := size ▸ inMerged
    obtain ⟨u, stepped, keys⟩ := spec i inMerged inside
    rw [readEq, mergedEpoch] at stepped
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq, keys] at after
    subst after
    obtain ⟨slashed, _, _, _, _, _, retired⟩ := upgradePqValidator_epochs stepped
    -- Through the merge the two epochs stay, or become the current epoch.
    have bounds : m.exitEpoch ≤ getCurrentEpoch pre ∧
        m.withdrawableEpoch ≤ getCurrentEpoch pre := by
      rcases keep.2.2.1 with ⟨exit, withdrawal⟩ | ⟨-, exit, withdrawal⟩
      · exact ⟨exit ▸ exited, withdrawal ▸ withdrawn⟩
      · exact ⟨exit ▸ UInt64.le_refl _, withdrawal ▸ UInt64.le_refl _⟩
    obtain ⟨exit, withdrawal⟩ := retired bounds.1 bounds.2
    rw [epochEq]
    exact ⟨slashed.trans (keep.1.trans clean), exit ▸ bounds.1, withdrawal ▸ bounds.2⟩

private theorem RetiredClean.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset) (ok : upgradeNext config checks s = .ok t)
    (delay : .pq ≤ t.val.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredClean s.state t.val.state := by
  have frame := upgradeFrame_upgradeNext ok
  by_cases pq : t.val.fork = .pq
  · obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals obtain ⟨_, upgraded, rfl⟩ := ok
    all_goals try (simp at pq; done)
    exact RetiredClean.upgradeToPq upgraded frame.slot
  · exact .of (CapStep.upgrade caps (fun reached => absurd reached pq) ok
      (fun reached => absurd reached pq)).1 delay

private theorem RetiredClean.upgrades {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (delay : .pq ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processUpgrades config checks s = .ok t) : RetiredClean s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have reaches : next.val.fork ≤ t.fork := processUpgrades_fork_le (forked := next.val) rest
    exact (RetiredClean.upgrade caps nextOk fun pq => delay (Nat.le_trans pq reaches)).trans
      (ih next delay rest)
  | case2 s notDue =>
    cases ok
    exact .of (CapStep.refl (config := config) _) delay

private theorem RetiredClean.run {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset)
    (delay : .pq ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RetiredClean s.state t.state := by
  induction run with
  | nil => exact .of (CapStep.refl (config := config) _) delay
  | snoc pre step ih =>
    have later := step.chainStep.fork_le
    refine (ih fun pq => delay (Nat.le_trans pq later)).trans ?_
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact .of (CapStep.processBlock caps blockRun.processedOk) delay
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      have reaches := processUpgrades_fork_le (forked := ⟨_, advanced⟩) upgrades
      exact (RetiredClean.of (CapStep.advanceSlot slotOk) fun pq =>
          delay (Nat.le_trans pq reaches)).trans (RetiredClean.upgrades caps delay upgrades)

/-- Take an unslashed validator that has exited and is withdrawable.

Along any run from any start, it stays unslashed.

Along any run, its two epochs also stay at most the current epoch.

The PQ merge keeps the flag and sets a merged source's two epochs to the upgrade epoch.

So this needs no registration premise.

From PQ the withdrawal delay must be positive. -/
theorem CapStep.run_retired_unslashed {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (caps : CapOrder preset)
    (delay : .pq ≤ t.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (v w : Validator) (before : s.state.validators.data[i]? = some v)
    (after : t.state.validators.data[i]? = some w)
    (exited : v.exitEpoch ≤ getCurrentEpoch s.state) (clean : v.slashed = false)
    (withdrawn : v.withdrawableEpoch ≤ getCurrentEpoch s.state) :
    w.slashed = false ∧ w.exitEpoch ≤ getCurrentEpoch t.state ∧
      w.withdrawableEpoch ≤ getCurrentEpoch t.state :=
  (RetiredClean.run run caps delay).2 i v w before after exited clean withdrawn

end Internal

end EthLib.Consensus
