module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.EpochPending
import Batteries.Data.UInt

/-!
# Validators that the pending deposits of an epoch append

From PQ, a deposit to a key that no validator has appends a validator that is not withdrawn.

So the deposit pass reads each deposit to such a key as not withdrawn, and it takes churn.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, a validator that a pending deposit appends is not withdrawn at the next epoch.**

A new key gets a validator with no withdrawable epoch, `FAR_FUTURE_EPOCH`.

A legacy key's refund record withdraws the delay after the current epoch, which is later. -/
theorem applyPendingDeposit_appended_not_withdrawn {f : Fork} {s t : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks s deposit = .ok t) {i : Nat}
    (beyond : s.validators.data.size ≤ i) {v : Validator} (found : t.validators.data[i]? = some v) :
    ¬ v.withdrawableEpoch < getCurrentEpoch s + 1 := by
  have none_s : s.validators.data[i]? = none := Array.getElem?_eq_none_iff.mpr beyond
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  cases hf : depositTargetPosition s deposit.pubkey deposit.withdrawalCredentials with
  | some j =>
    rw [(applyPendingDeposit_known hf computed).2, none_s] at found
    cases found
  | none =>
    rcases applyPendingDeposit_new_cases hf computed with rfl | ⟨-, added, addedOk, outcome⟩
    · rw [none_s] at found; cases found
    have pushed := addValidatorToRegistry_validators_eq_push addedOk
    have slotA := addValidatorToRegistry_slot addedOk
    rcases outcome with rfl | ⟨index, validator, withdrawable, -, position, -, summed, written⟩
    · -- A new validator, at the end, with no withdrawable epoch.
      rw [pushed, Array.getElem?_push] at found
      split at found
      · rw [Option.some.injEq] at found
        subst found
        simp only [getValidatorFromDeposit]
        intro early
        have := UInt64.lt_iff_toNat_lt.mp early
        have bounded := (getCurrentEpoch s + 1).toNat_lt
        rw [farNat] at this
        change _ < 2 ^ 64 at bounded
        omega
      · rw [none_s] at found; cases found
    · -- A legacy refund record, withdrawing the delay after the current epoch.
      obtain ⟨room, rfl⟩ := setValidator_ok written
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at found
      rw [Array.getElem?_set] at found
      split at found
      · rw [Option.some.injEq] at found
        subst found
        have epochEq : getCurrentEpoch added = getCurrentEpoch s := by
          unfold getCurrentEpoch; rw [slotA]
        rw [epochEq] at summed
        obtain ⟨-, sumNat⟩ := addChecked_ok_iff.mp summed
        intro early
        have earlyNat := UInt64.lt_iff_toNat_lt.mp early
        rw [UInt64.toNat_add, UInt64.toNat_one] at earlyNat
        change withdrawable.toNat < ((getCurrentEpoch s).toNat + 1) % 2 ^ 64 at earlyNat
        have := Nat.mod_le ((getCurrentEpoch s).toNat + 1) (2 ^ 64)
        omega
      · rename_i other
        rw [pushed, Array.getElem?_push] at found
        split at found
        · rename_i atEnd
          exact absurd (by omega) other
        · rw [none_s] at found; cases found

/-- **From PQ, a validator that pending deposits applied in turn append is not withdrawn.**

Each deposit keeps the validators before it and leaves the slot.

So each validator it appends is not withdrawn at the epoch after the one of the start. -/
theorem appliedDeposits_appended_not_withdrawn {f : Fork} {s mid : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {applied : List PendingDeposit}
    (applies : applied.foldlM (applyPendingDeposit config checks) s = .ok mid) {i : Nat}
    (beyond : s.validators.data.size ≤ i) {v : Validator}
    (found : mid.validators.data[i]? = some v) :
    ¬ v.withdrawableEpoch < getCurrentEpoch s + 1 := by
  refine foldlM_ok_invariant_of_mem (fun now : BeaconState preset f => now.slot = s.slot ∧
      ∀ i, s.validators.data.size ≤ i → ∀ v : Validator, now.validators.data[i]? = some v →
        ¬ v.withdrawableEpoch < getCurrentEpoch s + 1)
    (fun now _ t _ held ok => ⟨(frame_applyPendingDeposit ok).slot.trans held.1, ?_⟩)
    ⟨rfl, fun i beyond v found => ?_⟩ applies |>.2 i beyond v found
  · intro j far w atT
    by_cases inside : j < now.validators.data.size
    · have before := Array.getElem?_eq_getElem inside
      rw [applyPendingDeposit_getElem? ok before, Option.some.injEq] at atT
      subst atT
      exact held.2 j far _ before
    · have epochEq : getCurrentEpoch now = getCurrentEpoch s := by
        unfold getCurrentEpoch; rw [held.1]
      rw [← epochEq]
      exact applyPendingDeposit_appended_not_withdrawn delay ok (Nat.le_of_not_lt inside) atT
  · rw [Array.getElem?_eq_none_iff.mpr beyond] at found
    cases found

/-- **A key that no validator had at the start reaches only a validator appended since.**

Pending deposits applied in turn keep each validator at its position, with its key. -/
theorem appliedDeposits_target_beyond {f : Fork} {s mid : BeaconState preset f}
    {applied : List PendingDeposit}
    (applies : applied.foldlM (applyPendingDeposit config checks) s = .ok mid)
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    (absent : depositTargetPosition s pubkey withdrawalCredentials = none) {j : Nat}
    (found : depositTargetPosition mid pubkey withdrawalCredentials = some j) :
    s.validators.data.size ≤ j := by
  have kept := foldlM_ok_invariant_of_mem (fun now : BeaconState preset f =>
      ∀ k (v : Validator), s.validators.data[k]? = some v → now.validators.data[k]? = some v)
    (fun _ _ _ _ held ok k v atS => applyPendingDeposit_getElem? ok (held k v atS))
    (fun _ _ atS => atS) applies
  refine Nat.le_of_not_lt fun inside => ?_
  obtain ⟨there, hit, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have atS := Array.getElem?_eq_getElem inside
  have atMid := kept j _ atS
  rw [Array.getElem?_eq_getElem there, Option.some.injEq] at atMid
  have miss := Array.findIdx?_eq_none_iff.mp absent _ (Array.getElem_mem inside)
  rw [atMid] at hit
  rw [hit] at miss
  cases miss

/-- **From PQ, the pass reads a deposit to a key that no validator had as not withdrawn.**

It reads the deposit after those applied before it.

No validator then has the key, or only one that they appended, which is not withdrawn. -/
theorem passStatus_not_withdrawn_of_absent {f : Fork} {s : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {stop : PendingDeposit → Bool} {available processed : Gwei} {count : Nat}
    {postponed : Array PendingDeposit} {deposits read applied moved : List PendingDeposit}
    {pass : PendingDepositsPass preset f} {statuses : List (Bool × Bool)}
    (facts : PassPendingDepositsFacts config checks stop (getCurrentEpoch s + 1) available s
      processed count postponed deposits pass read applied moved statuses)
    {i : Nat} (h : i < read.length) (hs : i < statuses.length)
    (absent : depositTargetPosition s read[i].pubkey read[i].withdrawalCredentials = none) :
    statuses[i].2 = false := by
  obtain ⟨mid, folded, status⟩ := facts.statusesAt i h hs
  have value := depositTargetStatus_of_ok status
  rw [Array.find?_eq_bind_findIdx?_getElem?] at value
  cases hp : depositTargetPosition mid read[i].pubkey read[i].withdrawalCredentials with
  | none =>
    unfold depositTargetPosition at hp
    rw [hp] at value
    rw [value]
    rfl
  | some j =>
    have far := appliedDeposits_target_beyond folded absent hp
    unfold depositTargetPosition at hp
    rw [hp, Option.bind_some] at value
    cases atJ : mid.validators.data[j]? with
    | none =>
      rw [atJ] at value
      rw [value]
    | some v =>
      rw [atJ] at value
      rw [value]
      have kept := appliedDeposits_appended_not_withdrawn delay folded far atJ
      simp only [decide_eq_false_iff_not]
      intro early
      exact kept (UInt64.lt_iff_toNat_lt.mpr early)

/-- **A pending deposit to a key that no validator has appends its amount, or changes nothing.**

The balances are those of the start, or those with the amount at the end.

A legacy refund record changes the validator appended, not its balance. -/
theorem applyPendingDeposit_new_balances {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit}
    (new : depositTargetPosition s deposit.pubkey deposit.withdrawalCredentials = none)
    (computed : applyPendingDeposit config checks s deposit = .ok t) (holds : BalancesMatch s) :
    t.balances.data = s.balances.data ∨
      t.balances.data = s.balances.data.push deposit.amount := by
  rcases applyPendingDeposit_new_cases new computed with rfl | ⟨-, added, addedOk, outcome⟩
  · exact .inl rfl
  have pushed := (addValidatorToRegistry_push addedOk holds).2
  rcases outcome with rfl | ⟨index, validator, withdrawable, -, position, read, -, written⟩
  · exact .inr pushed
  · rw [(exitAtOnce_spec addedOk position read written).2.1]
    exact .inr pushed

/-- A validator made from a deposit has an effective balance of at most the amount. -/
theorem getValidatorFromDeposit_effective_le {f : Fork} (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (xmssPubkey : XMSSPubkey)
    (vrfRoot : VRFRoot) :
    (getValidatorFromDeposit preset f pubkey withdrawalCredentials amount xmssPubkey
      vrfRoot).effectiveBalance.toNat ≤ amount.toNat := by
  simp only [getValidatorFromDeposit]
  rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
  have := Nat.mod_le amount.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  omega

/-- **A validator that a pending deposit appends has an effective balance of at most its balance.**

Its balance is the amount, and its effective balance is that amount rounded down, or less. -/
theorem applyPendingDeposit_appended_effective_le {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit} (computed : applyPendingDeposit config checks s deposit = .ok t)
    (holds : BalancesMatch s) {i : Nat} (beyond : s.validators.data.size ≤ i) {v : Validator}
    (found : t.validators.data[i]? = some v) :
    ∃ balance, t.balances.data[i]? = some balance ∧
      v.effectiveBalance.toNat ≤ balance.toNat := by
  have none_s : s.validators.data[i]? = none := Array.getElem?_eq_none_iff.mpr beyond
  have sizes : s.validators.data.size = s.balances.data.size := by
    have := holds; unfold BalancesMatch at this; omega
  cases hf : depositTargetPosition s deposit.pubkey deposit.withdrawalCredentials with
  | some j =>
    rw [(applyPendingDeposit_known hf computed).2, none_s] at found
    cases found
  | none =>
    rcases applyPendingDeposit_new_cases hf computed with rfl | ⟨-, added, addedOk, outcome⟩
    · rw [none_s] at found; cases found
    obtain ⟨pushedV, pushedB⟩ := addValidatorToRegistry_push addedOk holds
    have atEnd : i = s.validators.data.size := by
      have bound := (Array.getElem?_eq_some_iff.mp found).1
      rcases outcome with rfl | ⟨index, validator, withdrawable, -, position, read, -, written⟩
      · rw [pushedV, Array.size_push] at bound; omega
      · rw [(exitAtOnce_spec addedOk position read written).1, Array.size_push] at bound; omega
    subst atEnd
    rcases outcome with rfl | ⟨index, validator, withdrawable, -, position, read, -, written⟩
    · rw [pushedV, Array.getElem?_push_size, Option.some.injEq] at found
      subst found
      refine ⟨deposit.amount, ?_, getValidatorFromDeposit_effective_le _ _ _ _ _⟩
      rw [pushedB, sizes, Array.getElem?_push_size]
    · obtain ⟨spec, balances, -⟩ := exitAtOnce_spec addedOk position read written
      rw [spec, Array.getElem?_push_size, Option.some.injEq] at found
      subst found
      refine ⟨deposit.amount, ?_, getValidatorFromDeposit_effective_le _ _ _ _ _⟩
      rw [balances, pushedB, sizes, Array.getElem?_push_size]

/-- A pending deposit lowers no balance. -/
theorem applyPendingDeposit_balance_ge {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit} (computed : applyPendingDeposit config checks s deposit = .ok t)
    (holds : BalancesMatch s) {i : Nat} {balance : Gwei}
    (found : s.balances.data[i]? = some balance) :
    ∃ later, t.balances.data[i]? = some later ∧ balance.toNat ≤ later.toNat := by
  cases hf : depositTargetPosition s deposit.pubkey deposit.withdrawalCredentials with
  | some j =>
    obtain ⟨⟨old, raised, before, after, value⟩, others⟩ :=
      applyPendingDeposit_known_balances hf computed
    by_cases here : i = j
    · subst here
      rw [before, Option.some.injEq] at found
      subst found
      exact ⟨raised, after, by omega⟩
    · exact ⟨balance, by rw [others i here, found], Nat.le_refl _⟩
  | none =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    rcases applyPendingDeposit_new_balances hf computed holds with same | pushed
    · exact ⟨balance, by rw [same, found], Nat.le_refl _⟩
    · exact ⟨balance, by
      rw [pushed, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside, found],
      Nat.le_refl _⟩

/-- **The validators that pending deposits applied in turn append keep effective below balance.**

Each starts with an effective balance of at most its balance.

Later deposits raise only balances.
-/
theorem appliedDeposits_appended_effective_le {f : Fork} {s mid : BeaconState preset f}
    {applied : List PendingDeposit}
    (applies : applied.foldlM (applyPendingDeposit config checks) s = .ok mid)
    (holds : BalancesMatch s) {i : Nat} (beyond : s.validators.data.size ≤ i) {v : Validator}
    (found : mid.validators.data[i]? = some v) :
    ∃ balance, mid.balances.data[i]? = some balance ∧
      v.effectiveBalance.toNat ≤ balance.toNat := by
  refine foldlM_ok_invariant_of_mem (fun now : BeaconState preset f => BalancesMatch now ∧
      ∀ i, s.validators.data.size ≤ i → ∀ v : Validator, now.validators.data[i]? = some v →
        ∃ balance, now.balances.data[i]? = some balance ∧
          v.effectiveBalance.toNat ≤ balance.toNat)
    (fun now _ t _ held ok => ⟨(applyPendingDeposit_kept ok).1 held.1, ?_⟩)
    ⟨holds, fun i far v found => ?_⟩ applies |>.2 i beyond v found
  · intro j far w atT
    by_cases inside : j < now.validators.data.size
    · have before := Array.getElem?_eq_getElem inside
      rw [applyPendingDeposit_getElem? ok before, Option.some.injEq] at atT
      subst atT
      obtain ⟨balance, read, le⟩ := held.2 j far _ before
      obtain ⟨later, readT, ge⟩ := applyPendingDeposit_balance_ge ok held.1 read
      exact ⟨later, readT, Nat.le_trans le ge⟩
    · exact applyPendingDeposit_appended_effective_le ok held.1 (Nat.le_of_not_lt inside) atT
  · rw [Array.getElem?_eq_none_iff.mpr far] at found
    cases found

/-- **From Electra, the validators that the pending deposits append keep effective below balance.**

The deposits of the epoch are applied in turn; the new queue and churn change no validator. -/
theorem processPendingDeposits_appended_effective_le {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (computed : processPendingDeposits config checks s electra = .ok t)
    (holds : BalancesMatch s) {i : Nat} (beyond : s.validators.data.size ≤ i) {v : Validator}
    (found : t.validators.data[i]? = some v) :
    ∃ balance, t.balances.data[i]? = some balance ∧
      v.effectiveBalance.toNat ≤ balance.toNat := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  exact appliedDeposits_appended_effective_le run.applies holds beyond found

end EthLib.Consensus
