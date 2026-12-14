module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
import Batteries.Data.UInt

/-!
# The caps of `process_validator_pq_registrations` refine `Threshold.cap`

The first loop resolves a threshold (fork.md :184–197 at 89dee62f9) as `Threshold.requested`.

The third loop (fork.md :209–224) raises it as `Threshold.cap` and stores it in the credentials.

The three loops keep bytes 3 to 31 of every credential, and turn `0x01` into `0x02` at most.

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

/-- The cap of `r` for the validator `v` at `balance`, as `Threshold.cap` gives it. -/
abbrev capOf (preset : Preset) (r : ValidatorPQRegistration) (v : Validator) (balance : Gwei) :
    Nat :=
  Threshold.cap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
    (requestOf preset r v) balance.toNat

/-! ## The cap -/

/-- The threshold of the first loop is the threshold in range, else the Heze maximum of `v`. -/
theorem upgradeThresholdMax_toNat {r : ValidatorPQRegistration} {v : Validator} {base : Gwei}
    (ok : upgradeThresholdMax preset r.sweepThreshold v = .ok base) :
    base.toNat = requestOf preset r v := by
  unfold upgradeThresholdMax at ok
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

/-- The cap of the third loop is `Threshold.cap` of the resolved request.

It rises to the balance in whole increments only when the balance is more than one increment above.
-/
theorem raisedThreshold_toNat {r : ValidatorPQRegistration} {v : Validator} {base : Gwei}
    (ok : upgradeThresholdMax preset r.sweepThreshold v = .ok base) (balance : Gwei) :
    (raisedThreshold preset base balance).toNat = capOf preset r v balance := by
  have request := upgradeThresholdMax_toNat ok
  unfold raisedThreshold
  simp only [capOf, Threshold.cap, ← request]
  split
  · simp only [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
  · rfl

/-! ## The stored cap reads back -/

/-- Two bytes, low first, read back the number they store. -/
private theorem bytesToUint16_split (x : UInt16) :
    bytesToUint16 x.toUInt8 (x >>> 8).toUInt8 = x := by
  apply UInt16.toNat_inj.mp
  have lt := x.toNat_lt
  simp [bytesToUint16, Nat.shiftRight_eq_div_pow]
  omega

/-- At PQ, a compounding validator reads back an aligned cap stored in its credentials.

The cap is from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`, and fits two bytes. -/
private theorem withdrawalMaxEffectiveBalance_setMax' {u : Validator}
    (compounding : hasCompoundingWithdrawalCredential u = true) {m : Gwei}
    (low : preset.MIN_ACTIVATION_BALANCE ≤ m) (high : m ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (alignedEq : m % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (fits : m.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 16) :
    withdrawalMaxEffectiveBalance preset .pq (setMaxEffectiveBalance preset u m) = m := by
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have highNat := UInt64.le_iff_toNat_le.mp high
  have aligned : m.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    have := congrArg UInt64.toNat alignedEq
    simpa [UInt64.toNat_mod] using this
  generalize hc : (m / preset.EFFECTIVE_BALANCE_INCREMENT).toUInt16 = count
  have countNat : count.toNat = m.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [← hc, UInt64.toNat_toUInt16, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt fits
  have stored : count.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat = m.toNat := by
    rw [countNat]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)
  generalize hv : setMaxEffectiveBalance preset u m = raised
  have creds : raised.withdrawalCredentials =
      (u.withdrawalCredentials.set 1 count.toUInt8).set 2 (count >>> 8).toUInt8 := by
    rw [← hv, ← hc]
    rfl
  -- Byte 0 stays, so the credentials stay compounding.
  have still : hasCompoundingWithdrawalCredential raised = true := by
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential] at *
    rw [creds, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide)]
    exact compounding
  -- The stored count of increments reads back.
  have read : bytesToUint16 raised.withdrawalCredentials[1] raised.withdrawalCredentials[2] =
      count := by
    rw [creds, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_self,
      Vector.getElem_set_self]
    exact bytesToUint16_split count
  unfold withdrawalMaxEffectiveBalance
  simp only [still, decide_eq_true (show Fork.pq ≤ .pq by decide), Bool.and_self, ↓reduceIte,
    read, stored]
  split
  · exact UInt64.toNat_inj.mp (by simp)
  · rename_i outside
    exact absurd ⟨lowNat, highNat⟩ outside

/-! ## The credentials -/

/-- Bytes 3 to 31 stay, and byte 0 stays or turns `0x01` into `0x02`. -/
private def CredentialsKept (v w : Validator) : Prop :=
  (∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
    (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
      (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
        w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0]))

private theorem CredentialsKept.refl (v : Validator) : CredentialsKept v v :=
  ⟨fun _ _ _ => rfl, .inl rfl⟩

private theorem CredentialsKept.trans {u v w : Validator} (one : CredentialsKept u v)
    (two : CredentialsKept v w) : CredentialsKept u w := by
  refine ⟨fun j h three => (two.1 j h three).trans (one.1 j h three), ?_⟩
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

/-- `process_validator_pq_registrations` keeps bytes 3 to 31 of every validator's credentials.

So no execution address changes.

Byte 0 stays, or turns `0x01` into `0x02`; a `0x01` validator at `MIN_ACTIVATION_BALANCE` stays
`0x01`. -/
theorem mergeConsolidationRegistrations_credentials {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v) :
    ∃ w, merged.validators.data[i]? = some w ∧
      (∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
      (w.withdrawalCredentials[0] = v.withdrawalCredentials[0] ∨
        (v.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧
          w.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0])) := by
  have kept : PositionsKept pre merged := by
    refine (mergeConsolidationRegistrations_invariant (PositionsKept pre)
      (fun b j x w b' _ held xOk set ⟨⟨_, byte, bytes⟩, _⟩ =>
        held.trans (.write xOk ⟨bytes, byte⟩ set)) ?_
      (fun _ v found => ⟨v, found, .refl v⟩) ok).1
    intro b source target d b1 b2 sv b' _ _ held _ inc zero svOk set
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    obtain ⟨_, rfl⟩ := setBalance_ok zero
    have written : PositionsKept _ b' := PositionsKept.write svOk ?_ set
    · exact held.trans ((PositionsKept.of_validators rfl).trans written)
    · exact ⟨fun _ _ _ => rfl, .inl rfl⟩
  obtain ⟨w, wFound, keep⟩ := kept i v found
  exact ⟨w, wFound, keep.1, keep.2⟩

/-! ## The own cap of a registered validator -/

/-- The first loop recorded a threshold at position `i` for a compounding validator `w`. -/
private def Recorded (preset : Preset) (i : Nat) (thresholds : Std.TreeMap Nat Gwei)
    (w : Validator) : Prop :=
  hasCompoundingWithdrawalCredential w = true ∧
    ∃ t, thresholds[i]? = some t ∧ ∃ raw u, upgradeThresholdMax preset raw u = .ok t

/-- Compounding credentials are execution credentials. -/
private theorem execution_of_compounding {v : Validator}
    (compounding : hasCompoundingWithdrawalCredential v = true) :
    hasExecutionWithdrawalCredential v = true := by
  simp [hasExecutionWithdrawalCredential, compounding]

/-- `0x01` credentials are not compounding. -/
private theorem not_compounding_of_eth1 {v : Validator}
    (eth1 : hasEth1WithdrawalCredential v = true) : hasCompoundingWithdrawalCredential v = false := by
  simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
    beq_eq_false_iff_ne]
  decide

/-- The switch leaves execution credentials compounding. -/
private theorem compounding_upgradeCompoundingCredentials {v : Validator}
    (execution : hasExecutionWithdrawalCredential v = true) :
    hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true := by
  unfold upgradeCompoundingCredentials
  split
  · simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  · rename_i eth1
    simpa [hasExecutionWithdrawalCredential, eth1] using execution

/-- One pass of the first loop at position `i`, which held `v` with execution credentials.

The position still holds `v` and `E` holds, or a compounding validator with a recorded threshold.

A pass at `i` that keeps `v` keeps its `0x01` credentials. -/
private theorem upgradeCredentialsStep_at {i : Nat} {v : Validator} {E : Prop}
    (execution : hasExecutionWithdrawalCredential v = true)
    {st st' : BeaconState preset .hegota × Std.TreeMap Nat Gwei} {q : ValidatorPQRegistration}
    (step : upgradeCredentialsStep st q = .ok st')
    (held : ∃ w, st.1.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
      ((w = v ∧ E) ∨ Recorded preset i st.2 w)) :
    ∃ w, st'.1.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
      ((w = v ∧ E ∧ (q.validatorIndex.toNat = i → hasEth1WithdrawalCredential v = true)) ∨
        Recorded preset i st'.2 w) := by
  obtain ⟨s, th⟩ := st
  obtain ⟨s', th'⟩ := st'
  obtain ⟨w, wFound, eb, prior⟩ := held
  dsimp only at wFound prior ⊢
  obtain ⟨x, t, xOk, tOk, ⟨eth1, -, rfl, rfl⟩ | ⟨-, switched, unchanged, rfl⟩⟩ :=
    upgradeCredentialsStep_ok step
  · -- The pass keeps the state.
    refine ⟨w, wFound, eb, ?_⟩
    rcases prior with ⟨rfl, e⟩ | recorded
    · refine .inl ⟨rfl, e, fun atI => ?_⟩
      have read := getValidator_eq_ok_iff.mp xOk
      rw [atI, wFound, Option.some.injEq] at read
      rw [read]
      exact eth1
    · exact .inr recorded
  by_cases atI : q.validatorIndex.toNat = i
  · -- The pass at `i` reads `w` and leaves it compounding, with the threshold recorded.
    have read := getValidator_eq_ok_iff.mp xOk
    rw [atI, wFound, Option.some.injEq] at read
    subst read
    have execution' : hasExecutionWithdrawalCredential w = true := by
      rcases prior with ⟨rfl, -⟩ | ⟨compounding, -⟩
      · exact execution
      · exact execution_of_compounding compounding
    have compounding := compounding_upgradeCompoundingCredentials execution'
    have written : s'.validators.data[i]? = some (upgradeCompoundingCredentials w) := by
      cases eth1 : hasEth1WithdrawalCredential w
      · rw [unchanged eth1, wFound]
        simp [upgradeCompoundingCredentials, eth1]
      · obtain ⟨_, rfl⟩ := setValidator_ok (switched eth1)
        simp [BeaconState.putValidator, atI]
    refine ⟨_, written, ?_, .inr ⟨compounding, t, ?_, _, _, tOk⟩⟩
    · rw [(upgradeCompoundingCredentials_spec w).1]
      exact eb
    · simp only [compounding, ↓reduceIte]
      rw [atI]
      exact Std.TreeMap.getElem?_insert_self
  · -- A pass at another position keeps position `i` and its threshold.
    have kept : s'.validators.data[i]? = some w := by
      cases eth1 : hasEth1WithdrawalCredential x
      · rw [unchanged eth1, wFound]
      · obtain ⟨_, rfl⟩ := setValidator_ok (switched eth1)
        simpa [BeaconState.putValidator, Array.getElem?_set, atI] using wFound
    have same : (if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials x) then
        th.insert q.validatorIndex.toNat t else th)[i]? = th[i]? := by
      split
      · rw [Std.TreeMap.getElem?_insert]
        split
        · rename_i equal
          exact absurd (by simpa using equal) atI
        · rfl
      · rfl
    refine ⟨w, kept, eb, ?_⟩
    rcases prior with ⟨rfl, e⟩ | ⟨compounding, t', recorded, rest⟩
    · exact .inl ⟨rfl, e, fun h => absurd h atI⟩
    · exact .inr ⟨compounding, t', by rw [same]; exact recorded, rest⟩

/-- After the first loop, a self-registered validator with execution credentials kept `0x01`.

Or it is compounding, with a threshold recorded at its position. -/
private theorem upgradeCredentials_at {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds))
    {r : ValidatorPQRegistration} (member : r ∈ upgradeValidatorRegistrations pre) {v : Validator}
    (found : pre.validators.data[r.validatorIndex.toNat]? = some v)
    (execution : hasExecutionWithdrawalCredential v = true) :
    ∃ w, creds.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.effectiveBalance = v.effectiveBalance ∧
      ((w = v ∧ hasEth1WithdrawalCredential v = true) ∨
        Recorded preset r.validatorIndex.toNat thresholds w) := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  obtain ⟨before, after, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr member)
  rw [split, List.foldlM_append, bind_ok_iff] at ok
  obtain ⟨st0, beforeFold, rest⟩ := ok
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨st1, written, afterFold⟩ := rest
  have zero := foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∃ w, st.1.validators.data[r.validatorIndex.toNat]? = some w ∧
        w.effectiveBalance = v.effectiveBalance ∧
        ((w = v ∧ True) ∨ Recorded preset r.validatorIndex.toNat st.2 w))
    (fun _ _ _ held step => by
      obtain ⟨w, wFound, eb, next⟩ := upgradeCredentialsStep_at execution step held
      exact ⟨w, wFound, eb, next.imp_left fun h => ⟨h.1, h.2.1⟩⟩)
    ⟨v, found, rfl, .inl ⟨rfl, trivial⟩⟩ beforeFold
  have one : ∃ w, st1.1.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.effectiveBalance = v.effectiveBalance ∧
      ((w = v ∧ hasEth1WithdrawalCredential v = true) ∨
        Recorded preset r.validatorIndex.toNat st1.2 w) := by
    obtain ⟨w, wFound, eb, next⟩ := upgradeCredentialsStep_at execution written zero
    exact ⟨w, wFound, eb, next.imp_left fun h => ⟨h.1, h.2.2 rfl⟩⟩
  exact foldlM_ok_invariant (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∃ w, st.1.validators.data[r.validatorIndex.toNat]? = some w ∧
        w.effectiveBalance = v.effectiveBalance ∧
        ((w = v ∧ hasEth1WithdrawalCredential v = true) ∨
          Recorded preset r.validatorIndex.toNat st.2 w))
    (fun _ _ _ held step => by
      obtain ⟨w, wFound, eb, next⟩ := upgradeCredentialsStep_at execution step held
      exact ⟨w, wFound, eb, next.imp_left fun h => ⟨h.1, h.2.1⟩⟩)
    one afterFold

/-- The moves of the second loop keep the credentials at each position, and only lower its
effective balance. -/
private theorem moves_at {creds first : BeaconState preset .hegota}
    {targetOf : List (ValidatorIndex × ValidatorIndex)}
    (fold : targetOf.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) creds = .ok first)
    {i : Nat} {w : Validator} (found : creds.validators.data[i]? = some w) :
    ∃ x, first.validators.data[i]? = some x ∧
      x.effectiveBalance.toNat ≤ w.effectiveBalance.toNat ∧
      x.withdrawalCredentials = w.withdrawalCredentials := by
  refine (applyUpgradeConsolidations_invariant (fun b => ∃ x, b.validators.data[i]? = some x ∧
      x.effectiveBalance.toNat ≤ w.effectiveBalance.toNat ∧
      x.withdrawalCredentials = w.withdrawalCredentials) ?_ ⟨w, found, Nat.le_refl _, rfl⟩
    fold).1
  intro b source target d b1 b2 sv b' _ _ held _ inc zero svOk set
  obtain ⟨x, xFound, eb, creds⟩ := held
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  by_cases same : source.toNat = i
  · subst same
    have read : b.validators.data[source.toNat]? = some sv := getValidator_eq_ok_iff.mp svOk
    obtain rfl := Option.some.inj (read.symm.trans xFound)
    exact ⟨_, putValidator_getElem?_self inside _, Nat.zero_le _, creds⟩
  · exact ⟨x, by rw [putValidator_getElem?_ne inside _ same]; exact xFound, eb, creds⟩

/-- The third loop leaves a position that holds no compounding validator as it is. -/
private theorem registrationPass_plain {targets : List ValidatorIndex}
    {thresholds : Std.TreeMap Nat Gwei} {first merged : BeaconState preset .hegota}
    (fold : registrationPass targets thresholds first = .ok merged) {i : Nat} {w : Validator}
    (found : first.validators.data[i]? = some w)
    (plain : hasCompoundingWithdrawalCredential w = false) :
    merged.validators.data[i]? = some w := by
  unfold registrationPass at fold
  refine foldlM_ok_invariant (fun b => b.validators.data[i]? = some w) ?_ found fold
  intro b k b' held step
  -- A write reads a compounding validator, so it is at another position.
  have other {x y : Validator} (xOk : getValidator b k.toUInt64 = .ok x)
      (compounding : hasCompoundingWithdrawalCredential x = true)
      (set : b.setValidator k.toUInt64 y = .ok b') : b'.validators.data[i]? = some w := by
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have here : k.toUInt64.toNat ≠ i := by
      intro same
      have read := getValidator_eq_ok_iff.mp xOk
      rw [same, held, Option.some.injEq] at read
      subst read
      rw [plain] at compounding
      cases compounding
    rw [putValidator_getElem?_ne inside _ here]
    exact held
  obtain ⟨x, xOk, ⟨-, rfl⟩ | ⟨compounding, -, set⟩ | ⟨_, _, compounding, -, -, -, set⟩⟩ :=
    upgradeValidatorStep_ok step
  · exact held
  · exact other xOk compounding set
  · exact other xOk compounding set

/-- One pass of the third loop keeps a compounding validator at position `i`, with a threshold
recorded there.

A pass at `i` writes it within its own cap at PQ; a pass at another position leaves it. -/
private theorem upgradeValidatorStep_at (ordered : MergeCapsOrdered preset)
    (aligned : MaxEffectiveBalancesAligned preset) {targets : List ValidatorIndex}
    {thresholds : Std.TreeMap Nat Gwei} {i : Nat} {t : Gwei}
    (recorded : thresholds[i]? = some t) {raw : UInt16} {u : Validator}
    (tOk : upgradeThresholdMax preset raw u = .ok t) {b b' : BeaconState preset .hegota} {k : Nat}
    (step : upgradeValidatorStep targets thresholds b k = .ok b') {x : Validator}
    (found : b.validators.data[i]? = some x)
    (compounding : hasCompoundingWithdrawalCredential x = true) :
    ∃ y, b'.validators.data[i]? = some y ∧ hasCompoundingWithdrawalCredential y = true ∧
      ((k.toUInt64.toNat = i ∧ y.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .pq y) ∨
        (k.toUInt64.toNat ≠ i ∧ y = x)) := by
  obtain ⟨z, zOk, ⟨zPlain, rfl⟩ | ⟨zComp, none, set⟩ | ⟨t', bal, zComp, some', -, fits, set⟩⟩ :=
    upgradeValidatorStep_ok step
  · -- A pass that writes nothing read a validator that is not compounding, so not `x`.
    refine ⟨x, found, compounding, .inr ⟨fun here => ?_, rfl⟩⟩
    have read := getValidator_eq_ok_iff.mp zOk
    rw [here, found, Option.some.injEq] at read
    subst read
    rw [compounding] at zPlain
    cases zPlain
  · obtain ⟨inside, rfl⟩ := setValidator_ok set
    by_cases here : k.toUInt64.toNat = i
    · rw [here, recorded] at none
      cases none
    · exact ⟨x, by rw [putValidator_getElem?_ne inside _ here]; exact found,
        compounding, .inr ⟨here, rfl⟩⟩
  · obtain ⟨inside, rfl⟩ := setValidator_ok set
    by_cases here : k.toUInt64.toNat = i
    · rw [here, recorded, Option.some.injEq] at some'
      subst some'
      -- The stored cap is the raised threshold, which reads back at PQ.
      have high := upgradeThresholdMax_le ordered tOk
      have raisedHigh := raisedThreshold_le high bal
      have raisedLow : preset.MIN_ACTIVATION_BALANCE ≤ raisedThreshold preset t bal := by
        by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
        · have minZero : preset.MIN_ACTIVATION_BALANCE = 0 := by
            simpa [zero] using aligned.2.1
          rw [minZero]
          exact UInt64.zero_le
        · exact UInt64.le_trans (le_upgradeThresholdMax ordered.1 tOk)
            (le_raisedThreshold high zero bal)
      have raisedAligned := raisedThreshold_aligned (upgradeThresholdMax_aligned aligned tOk)
        aligned.2.2.2 bal
      have stored := withdrawalMaxEffectiveBalance_setMax' (u := z) zComp raisedLow raisedHigh
        raisedAligned (by rw [← UInt64.toNat_div]; exact fits)
      refine ⟨_, by rw [← here]; exact putValidator_getElem?_self inside _, ?_, .inl ⟨here, ?_⟩⟩
      · show hasCompoundingWithdrawalCredential (setMaxEffectiveBalance preset z _) = true
        rw [compounding_setMaxEffectiveBalance]
        exact zComp
      · show min _ (raisedThreshold preset t bal) ≤
          withdrawalMaxEffectiveBalance preset .pq
            (setMaxEffectiveBalance preset z (raisedThreshold preset t bal))
        rw [stored]
        exact Std.min_le_right
    · exact ⟨x, by rw [putValidator_getElem?_ne inside _ here]; exact found,
        compounding, .inr ⟨here, rfl⟩⟩

/-- The third loop writes a compounding validator with a recorded threshold within its own cap. -/
private theorem registrationPass_ownCap (ordered : MergeCapsOrdered preset)
    (aligned : MaxEffectiveBalancesAligned preset) {targets : List ValidatorIndex}
    {thresholds : Std.TreeMap Nat Gwei} {first merged : BeaconState preset .hegota}
    (fold : registrationPass targets thresholds first = .ok merged) {i : Nat} (fits : i < 2 ^ 64)
    {w : Validator} (found : first.validators.data[i]? = some w)
    (compounding : hasCompoundingWithdrawalCredential w = true) {t : Gwei}
    (recorded : thresholds[i]? = some t) {raw : UInt16} {u : Validator}
    (tOk : upgradeThresholdMax preset raw u = .ok t) :
    ∃ y, merged.validators.data[i]? = some y ∧
      y.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .pq y := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have small : i.toUInt64.toNat = i := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
  unfold registrationPass at fold
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_range.mpr inside)
  rw [split, List.foldlM_append, bind_ok_iff] at fold
  obtain ⟨b0, beforeFold, rest⟩ := fold
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨b1, written, afterFold⟩ := rest
  -- Before position `i`, it stays compounding.
  obtain ⟨x, xFound, xComp⟩ := foldlM_ok_invariant
    (fun b => ∃ x, b.validators.data[i]? = some x ∧ hasCompoundingWithdrawalCredential x = true)
    (fun _ _ _ ⟨x, xFound, xComp⟩ step => by
      obtain ⟨y, yFound, yComp, -⟩ := upgradeValidatorStep_at ordered aligned recorded tOk step xFound xComp
      exact ⟨y, yFound, yComp⟩)
    ⟨w, found, compounding⟩ beforeFold
  -- The pass at `i` writes it within its cap, and the later passes keep that.
  obtain ⟨y, yFound, yComp, ⟨-, within⟩ | ⟨other, -⟩⟩ :=
    upgradeValidatorStep_at ordered aligned recorded tOk written xFound xComp
  · obtain ⟨z, zFound, -, zWithin⟩ := foldlM_ok_invariant
      (fun b => ∃ z, b.validators.data[i]? = some z ∧ hasCompoundingWithdrawalCredential z = true ∧
        z.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .pq z)
      (fun _ _ _ ⟨z, zFound, zComp, zWithin⟩ step => by
        obtain ⟨y, yFound, yComp, ⟨-, within⟩ | ⟨-, rfl⟩⟩ :=
          upgradeValidatorStep_at ordered aligned recorded tOk step zFound zComp
        · exact ⟨y, yFound, yComp, within⟩
        · exact ⟨_, yFound, yComp, zWithin⟩)
      ⟨y, yFound, yComp, within⟩ afterFold
    exact ⟨z, zFound, zWithin⟩
  · exact absurd small other

/-- After `process_validator_pq_registrations`, a registered validator is within its own cap.

It must have execution credentials, and be within its Heze cap, before the pass.

A `0x01` validator at `MIN_ACTIVATION_BALANCE` keeps its credentials and its Heze cap.

Any other stores its maximum effective balance in compounding credentials, and is capped there.

The caps of the preset are ordered and whole numbers of increments.

Without the second, a stored maximum can read back rounded down. -/
theorem mergeConsolidationRegistrations_ownCap (ordered : MergeCapsOrdered preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v)
    (execution : hasExecutionWithdrawalCredential v = true)
    (capped : v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .hegota v)
    (registered : ∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) :
    ∃ w, merged.validators.data[i]? = some w ∧
      w.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset .pq w := by
  obtain ⟨r, member, rfl⟩ := registered
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨w, wFound, -, ⟨rfl, eth1⟩ | ⟨compounding, t, recorded, raw, u, tOk⟩⟩ :=
    upgradeCredentials_at credsOk member found execution
  · -- A kept `0x01` validator is never written in the third loop, and keeps its Heze cap.
    obtain ⟨x, xFound, eb, creds⟩ := moves_at firstFold wFound
    have plainV := not_compounding_of_eth1 eth1
    have plain : hasCompoundingWithdrawalCredential x = false := by
      unfold hasCompoundingWithdrawalCredential
      rw [creds]
      exact plainV
    refine ⟨x, registrationPass_plain secondFold xFound plain, ?_⟩
    have pectraPq : Fork.pectra ≤ Fork.pq := by decide
    have pectraHeze : Fork.pectra ≤ Fork.hegota := by decide
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    have cap : withdrawalMaxEffectiveBalance preset .pq x =
        withdrawalMaxEffectiveBalance preset .hegota w := by
      simp only [withdrawalMaxEffectiveBalance, plain, plainV, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, pectraPq, pectraHeze, notPq, decide_false, getMaxEffectiveBalance]
    rw [cap]
    exact UInt64.le_trans (UInt64.le_iff_toNat_le.mpr eb) capped
  · obtain ⟨x, xFound, -, creds⟩ := moves_at firstFold wFound
    have xComp : hasCompoundingWithdrawalCredential x = true := by
      unfold hasCompoundingWithdrawalCredential
      rw [creds]
      exact compounding
    exact registrationPass_ownCap ordered aligned secondFold r.validatorIndex.toNat_lt xFound xComp
      recorded tOk

end EthLib.Consensus.MassConsolidation.Ranked
