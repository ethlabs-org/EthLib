module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
import Batteries.Data.UInt

/-!
# The thresholds and credentials of `process_validator_pq_registrations`

The first loop resolves a threshold (fork.md :172–174 at 60f972c2b) as `Threshold.requested`.

The first loop floors it at the initial effective balance. The third loop leaves it fixed.

The three loops keep bytes 1 to 31 of every credential, and turn `0x01` into `0x02` at most.

Each statement assumes the calls it names succeed.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset}

/-- The resolved request of `r` in Gwei: its threshold in range, else the Heze maximum of `v`. -/
abbrev requestOf (preset : Preset) (r : ValidatorPQRegistration) (v : Validator) : Nat :=
  Threshold.requested r.sweepThreshold preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
    (getMaxEffectiveBalance preset v).toNat

/-! ## The cap -/

/-- The threshold of the first loop is the threshold in range, else the Heze maximum of `v`. -/
theorem registrationThreshold_toNat {r : ValidatorPQRegistration} {v : Validator} {base : Gwei}
    (ok : registrationThreshold preset r.sweepThreshold v = .ok base) :
    base.toNat = requestOf preset r v := by
  unfold registrationThreshold at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, thresholdOk, ok⟩ := ok
  have product := (Uint64.mulChecked_ok_iff.mp (mapError_ok_iff.mp thresholdOk)).2
  simp only [UInt16.toNat_toUInt64] at product
  simp only [requestOf, Threshold.requested]
  by_cases out : (decide (threshold < preset.MIN_ACTIVATION_BALANCE) ||
      decide (threshold > preset.MAX_EFFECTIVE_BALANCE_PQ)) = true
  · simp only [out, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at out
    -- A threshold out of range in Gwei is out of range as a natural number.
    have outNat : ¬ (preset.MIN_ACTIVATION_BALANCE.toNat ≤ threshold.toNat ∧
        threshold.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
      rcases out with below | above
      · have := UInt64.lt_iff_toNat_lt.mp below
        omega
      · have := UInt64.lt_iff_toNat_lt.mp above
        omega
    rw [product] at outNat
    simp only [outNat, ↓reduceIte]
  · simp only [out, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at ok
    subst ok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.not_lt] at out
    have inNat : preset.MIN_ACTIVATION_BALANCE.toNat ≤ threshold.toNat ∧
        threshold.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat :=
      ⟨UInt64.le_iff_toNat_le.mp out.1, UInt64.le_iff_toNat_le.mp out.2⟩
    rw [product] at inNat ⊢
    simp only [inNat, and_self, ↓reduceIte]

/-! ## The credentials -/

/-- Bytes 1 to 31 stay, and byte 0 stays or turns `0x01` into `0x02`. -/
private def CredentialsKept (v w : Validator) : Prop :=
  (∀ j (h : j < 32), 1 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
    (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
      (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
        w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0]))

private theorem CredentialsKept.refl (v : Validator) : CredentialsKept v v :=
  ⟨fun _ _ _ => rfl, .inl rfl⟩

private theorem CredentialsKept.trans {u v w : Validator} (one : CredentialsKept u v)
    (two : CredentialsKept v w) : CredentialsKept u w := by
  refine ⟨fun j h first => (two.1 j h first).trans (one.1 j h first), ?_⟩
  rcases one.2 with same | ⟨eth1, compounding⟩ <;> rcases two.2 with same' | ⟨eth1', compounding'⟩
  · exact .inl (same'.trans same)
  · exact .inr ⟨same.symm.trans eth1', compounding'⟩
  · exact .inr ⟨eth1, same'.trans compounding⟩
  · exact absurd (compounding.symm.trans eth1') (by decide)

/-- Each position of `s` relates by `CredentialsKept` to the same position of `t`. -/
private def PositionsKept (s t : BeaconState preset .hegota) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ CredentialsKept v w

private theorem PositionsKept.trans {a b c : BeaconState preset .hegota}
    (one : PositionsKept a b) (two : PositionsKept b c) : PositionsKept a c := by
  intro i v found
  obtain ⟨w, wFound, keep⟩ := one i v found
  obtain ⟨x, xFound, keep'⟩ := two i w wFound
  exact ⟨x, xFound, keep.trans keep'⟩

/-- A write of balances keeps every validator. -/
private theorem PositionsKept.of_validators {s t : BeaconState preset .hegota}
    (same : t.validators = s.validators) : PositionsKept s t :=
  fun _ v found => ⟨v, by rw [same]; exact found, .refl v⟩

/-- A write of one validator keeps every other position. -/
private theorem putValidator_getElem?_ne {s : BeaconState preset .hegota} {k : Nat}
    (inside : k < s.validators.data.size) (w : Validator) {i : Nat} (other : k ≠ i) :
    (s.putValidator k inside w).validators.data[i]? = s.validators.data[i]? := by
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  exact Array.getElem?_set_ne inside other

/-- A write of one validator holds it at its position. -/
private theorem putValidator_getElem?_self {s : BeaconState preset .hegota} {k : Nat}
    (inside : k < s.validators.data.size) (w : Validator) :
    (s.putValidator k inside w).validators.data[k]? = some w := by
  simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]

/-- A write of one validator holds it at the position it names. -/
private theorem putValidator_getElem?_of_eq {s : BeaconState preset .hegota} {k : Nat}
    (inside : k < s.validators.data.size) (w : Validator) {i : Nat} (same : k = i) :
    (s.putValidator k inside w).validators.data[i]? = some w := by
  subst same
  exact putValidator_getElem?_self inside w

/-- A write of one validator whose credentials `CredentialsKept` relates. -/
private theorem PositionsKept.write {s t : BeaconState preset .hegota} {i : ValidatorIndex}
    {v w : Validator} (found : getValidator s i = .ok v) (keep : CredentialsKept v w)
    (set : s.setValidator i w = .ok t) : PositionsKept s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro j u read
  by_cases same : i.toNat = j
  · subst same
    obtain rfl := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
    exact ⟨w, by simp [BeaconState.putValidator], keep⟩
  · exact ⟨u, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using read,
      .refl u⟩

/-- `process_validator_pq_registrations` keeps bytes 1 to 31 of every validator's credentials.

So no execution address changes.

Byte 0 stays, or turns `0x01` into `0x02`.

A `0x01` validator at `MIN_ACTIVATION_BALANCE` stays `0x01`. -/
theorem mergeConsolidationRegistrations_credentials {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v) :
    ∃ w, merged.validators.data[i]? = some w ∧
      (∀ j (h : j < 32), 1 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
      (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
        (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
          w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0])) := by
  have kept : PositionsKept pre merged := by
    refine (mergeConsolidationRegistrations_invariant (PositionsKept pre)
      (fun b j x w b' _ held xOk set ⟨⟨_, byte, bytes⟩, _⟩ =>
        held.trans (.write xOk ⟨bytes, byte⟩ set)) ?_
      (fun _ v found => ⟨v, found, .refl v⟩) ok).1
    intro b source target d b1 b2 sv bal b' _ _ held inc dec svOk _ _ set
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    unfold decreaseBalance at dec
    simp only [bind_ok_iff] at dec
    obtain ⟨_, -, zero⟩ := dec
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    have written : PositionsKept _ b' := PositionsKept.write svOk ?_ set
    · exact held.trans ((PositionsKept.of_validators rfl).trans written)
    · unfold sourceRecord
      exact ⟨fun _ _ _ => rfl, .inl rfl⟩
  obtain ⟨w, wFound, keep⟩ := kept i v found
  exact ⟨w, wFound, keep.1, keep.2⟩

/-! ## The thresholds of the registered validators -/

private theorem le_max_right' (a b : Gwei) : b ≤ max a b := by
  rw [UInt64.max_def]
  split
  · exact UInt64.le_refl _
  · rename_i h
    exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- `process_validator_pq_registrations` gives each registered compounding validator a threshold.

Each is at least that validator's effective balance in the state it leaves (fork.md :194–203).

The upgrade stores these thresholds in the validators.

So each such validator is within its own cap. -/
theorem processValidatorPqRegistrations_thresholds {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {i : Nat} {t : Gwei} (recorded : out[i]? = some t) :
    ∃ w, merged.validators.data[i]? = some w ∧ w.effectiveBalance ≤ t := by
  obtain ⟨creds, thresholds, first, credsOk, _, moves, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  rw [raiseThresholds_fixed fold] at recorded
  let within := fun (s : BeaconState preset .hegota) (u : Gwei) =>
    ∃ w, s.validators.data[i]? = some w ∧ w.effectiveBalance ≤ u
  have start : within creds t := by
    unfold upgradeCredentials at credsOk
    rw [← Array.foldlM_toList] at credsOk
    refine foldlM_ok_invariant (b := (pre, ∅))
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∀ u, st.2[i]? = some u → within st.1 u) ?_ (by
        intro u h; dsimp only at h
        rw [Std.TreeMap.getElem?_emptyc] at h; cases h) credsOk t recorded
    rintro ⟨b, th⟩ r ⟨b', th'⟩ held step u found
    obtain ⟨v, x, read, _, ⟨_, _, rfl, rfl⟩ | ⟨_, switched, kept, rfl⟩⟩ :=
      upgradeCredentialsStep_ok step
    · exact held u found
    have same : (b'.validators.data[i]?).map Validator.effectiveBalance =
        (b.validators.data[i]?).map Validator.effectiveBalance := by
      cases eth : hasEth1WithdrawalCredential v
      · rw [kept eth]
      · obtain ⟨inside, rfl⟩ := setValidator_ok (switched eth)
        by_cases hit : r.validatorIndex.toNat = i
        · subst i
          rw [putValidator_getElem?_self, getValidator_eq_ok_iff.mp read, Option.map_some,
            Option.map_some, (upgradeCompoundingCredentials_spec v).1]
        · rw [putValidator_getElem?_ne inside _ hit]
    have before : within b u := by
      dsimp only at found
      split at found
      · rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · rename_i eq
          have hit : r.validatorIndex.toNat = i := by simpa using eq
          exact ⟨v, by rw [← hit]; exact getValidator_eq_ok_iff.mp read,
            by rw [← Option.some.inj found]; exact le_max_right' _ _⟩
        · exact held u found
      · exact held u found
    obtain ⟨w, there, le⟩ := before
    rw [there, Option.map_some] at same
    obtain ⟨z, zRead, zEq⟩ := Option.map_eq_some_iff.mp same
    exact ⟨z, zRead, by rw [zEq]; exact le⟩
  have after : within first t := by
    refine (applyUpgradeConsolidations_invariant (fun b => within b t) ?_ start moves).1
    rintro b source target amount b1 b2 sv bal b' _ _ ⟨w, found, le⟩ inc dec read _ _ set
    rw [← increaseBalance_validators inc, ← decreaseBalance_validators dec] at found
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    by_cases hit : source.toNat = i
    · subst i
      rw [getValidator_eq_ok_iff.mp read, Option.some.injEq] at found
      subst w
      refine ⟨_, putValidator_getElem?_self inside _, ?_⟩
      unfold sourceRecord; exact UInt64.le_trans Std.min_le_left le
    · exact ⟨w, (putValidator_getElem?_ne inside _ hit).trans found, le⟩
  unfold raiseThresholds at fold
  refine foldlM_ok_invariant_of_mem (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
    within st.1 t) ?_ after fold
  rintro ⟨b, th⟩ ⟨j, x⟩ ⟨b', th'⟩ member held step
  obtain ⟨v, _, ⟨_, rfl, _⟩ | ⟨_, bal, _, set, _⟩⟩ := raiseThresholdStep_ok step
  · exact held
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  by_cases hit : j.toUInt64.toNat = i
  · have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have good := (upgradeCredentials_invariant (targets := []) (fun _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial credsOk).2.2
    obtain ⟨⟨r, _, named⟩, _⟩ := good j x entry
    have eq : j = i := by simpa [← named] using hit
    rw [eq, recorded, Option.some.injEq] at entry
    subst x
    exact ⟨_, putValidator_getElem?_of_eq inside _ hit, Std.min_le_right⟩
  · obtain ⟨w, found, le⟩ := held
    exact ⟨w, (putValidator_getElem?_ne inside _ hit).trans found, le⟩

end EthLib.Consensus.MassConsolidation.Ranked
