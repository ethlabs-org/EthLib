module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
import Batteries.Data.UInt

/-!
# The thresholds and credentials of `process_validator_pq_registrations`

The first loop resolves a threshold (fork.md :172–174 at 60f972c2b) as `Threshold.requested`.

The third loop (fork.md :194–203) raises it to the validator's effective balance.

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
      split <;> exact ⟨fun _ _ _ => rfl, .inl rfl⟩
  obtain ⟨w, wFound, keep⟩ := kept i v found
  exact ⟨w, wFound, keep.1, keep.2⟩

/-! ## The thresholds of the registered validators -/

private theorem le_max_right' (a b : Gwei) : b ≤ max a b := by
  rw [UInt64.max_def]
  split
  · exact UInt64.le_refl _
  · rename_i h
    exact UInt64.le_of_lt (UInt64.not_le.mp h)

/-- One pass of the third loop caps its position's effective balance by the threshold it records.

It keeps every other recorded position and its threshold. -/
private theorem raiseThresholdStep_within {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {th th' : Std.TreeMap Nat Gwei} {j : Nat} {t : Gwei}
    (small : j < 2 ^ 64) (step : raiseThresholdStep targets (b, th) (j, t) = .ok (b', th'))
    (i : Nat) (fits : i < 2 ^ 64)
    (held : j ≠ i → ∃ w u, b.validators.data[i]? = some w ∧ th[i]? = some u ∧
      w.effectiveBalance ≤ u) :
    ∃ w u, b'.validators.data[i]? = some w ∧ th'[i]? = some u ∧ w.effectiveBalance ≤ u := by
  have jSmall : j.toUInt64.toNat = j := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok step
  · by_cases same : j = i
    · subst same
      have read := getValidator_eq_ok_iff.mp vOk
      rw [jSmall] at read
      exact ⟨v, _, read, Std.TreeMap.getElem?_insert_self, le_max_right' _ _⟩
    · obtain ⟨w, u, wFound, uFound, le⟩ := held same
      refine ⟨w, u, wFound, ?_, le⟩
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i equal
        exact absurd (by simpa using equal) same
      · exact uFound
  · obtain ⟨inside, rfl⟩ := setValidator_ok set
    by_cases same : j = i
    · subst same
      refine ⟨{ v with effectiveBalance := (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ) }, _, ?_, Std.TreeMap.getElem?_insert_self,
        le_max_right' _ _⟩
      exact putValidator_getElem?_of_eq inside _ jSmall
    · obtain ⟨w, u, wFound, uFound, le⟩ := held same
      refine ⟨w, u, ?_, ?_, le⟩
      · rw [putValidator_getElem?_ne inside _ (by rw [jSmall]; exact same)]
        exact wFound
      · rw [Std.TreeMap.getElem?_insert]
        split
        · rename_i equal
          exact absurd (by simpa using equal) same
        · exact uFound

/-- `process_validator_pq_registrations` gives each registered compounding validator a threshold.

Each is at least that validator's effective balance in the state it leaves (fork.md :194–203).

The upgrade stores these thresholds in the validators.

So each such validator is within its own cap. -/
theorem processValidatorPqRegistrations_thresholds {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {i : Nat} {t : Gwei} (recorded : out[i]? = some t) :
    ∃ w, merged.validators.data[i]? = some w ∧ w.effectiveBalance ≤ t := by
  obtain ⟨creds, thresholds, first, credsOk, -, -, fold⟩ := processValidatorPqRegistrations_ok ok
  have good := (upgradeCredentials_invariant (targets := []) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial credsOk).2.2
  -- Every recorded position is the index of a registration, so it fits 64 bits.
  have small : ∀ j u, thresholds[j]? = some u → j < 2 ^ 64 := by
    intro j u found
    obtain ⟨⟨r, -, named⟩, -⟩ := good j u found
    exact named ▸ r.validatorIndex.toNat_lt
  unfold raiseThresholds at fold
  -- The third loop records only positions that the first loop recorded.
  have keys := foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∀ j u, st.2[j]? = some u → ∃ u', thresholds[j]? = some u')
    (fun st (e : Nat × Gwei) st' member held step => by
      obtain ⟨b, th⟩ := st
      obtain ⟨b', th'⟩ := st'
      obtain ⟨j0, t0⟩ := e
      have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      intro j u there
      obtain ⟨v, -, ⟨-, -, rfl⟩ | ⟨-, _, -, -, rfl⟩⟩ := raiseThresholdStep_ok step <;>
      · dsimp only at there
        rw [Std.TreeMap.getElem?_insert] at there
        split at there
        · rename_i equal
          have equal : j0 = j := by simpa using equal
          exact ⟨t0, equal ▸ found⟩
        · exact held j u there)
    (fun j u found => ⟨u, found⟩) fold
  obtain ⟨t0, t0Found⟩ := keys i t recorded
  have fits := small i t0 t0Found
  -- Split the loop at the pass for position `i`: it sets the bound, and the later passes keep it.
  obtain ⟨before, after, split⟩ :=
    List.append_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr t0Found)
  rw [split, List.foldlM_append, bind_ok_iff] at fold
  obtain ⟨st0, -, rest⟩ := fold
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨st1, written, afterFold⟩ := rest
  obtain ⟨b0, th0⟩ := st0
  obtain ⟨b1, th1⟩ := st1
  have one := raiseThresholdStep_within fits written i fits (fun same => absurd rfl same)
  have member : ∀ e ∈ after, e ∈ thresholds.toList := fun e mem => by
    rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  obtain ⟨w, u, wFound, uFound, le⟩ := foldlM_ok_invariant_of_mem (xs := after)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∃ w u, st.1.validators.data[i]? = some w ∧ st.2[i]? = some u ∧ w.effectiveBalance ≤ u)
    (fun st (e : Nat × Gwei) st' mem held step => by
      obtain ⟨b, th⟩ := st
      obtain ⟨b', th'⟩ := st'
      obtain ⟨j, u⟩ := e
      have jSmall := small j u
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (member _ mem))
      exact raiseThresholdStep_within (targets := (appliedConsolidations pre).map (·.2)) jSmall
        step i fits (fun _ => held))
    one afterFold
  rw [recorded, Option.some.injEq] at uFound
  exact ⟨w, wFound, uFound ▸ le⟩

end EthLib.Consensus.MassConsolidation.Ranked
