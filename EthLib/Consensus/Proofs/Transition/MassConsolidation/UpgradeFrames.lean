module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.AppliedPairs
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Withdrawals

/-!
# The credentials and thresholds that the upgrade to PQ writes

At 60f972c2b, `process_validator_pq_registrations` writes credentials only in its first loop.

There it turns `0x01` into `0x02`, and records the threshold of each validator then compounding.

A validator without a recorded threshold keeps its credentials whole.

`compute_validators` stores each recorded threshold in `sweep_threshold`.

Elsewhere it stores the Electra maximum.

Each statement assumes the calls it names succeed.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset}

/-! ## One write -/

/-- The switch to compounding credentials gives compounding credentials to a `0x01` validator. -/
theorem upgradeCompoundingCredentials_compounding {v : Validator}
    (eth1 : hasEth1WithdrawalCredential v = true) :
    hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true := by
  simp [upgradeCompoundingCredentials, eth1, hasCompoundingWithdrawalCredential,
    isCompoundingWithdrawalCredential]

/-- Without `0x01` credentials, the switch to compounding credentials keeps the validator. -/
theorem upgradeCompoundingCredentials_of_not_eth1 {v : Validator}
    (other : hasEth1WithdrawalCredential v = false) : upgradeCompoundingCredentials v = v := by
  simp [upgradeCompoundingCredentials, other]

/-- A write at one position keeps every other position. -/
private theorem setValidator_getElem?_ne {s t : BeaconState preset .hegota} {k : ValidatorIndex}
    {w : Validator} (set : s.setValidator k w = .ok t) {i : Nat} (other : k.toNat ≠ i) :
    t.validators.data[i]? = s.validators.data[i]? := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  exact Array.getElem?_set_ne inside other

/-- A write at one position holds the written validator there. -/
private theorem setValidator_getElem?_self {s t : BeaconState preset .hegota} {k : ValidatorIndex}
    {w : Validator} (set : s.setValidator k w = .ok t) :
    t.validators.data[k.toNat]? = some w := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]

/-! ## The first loop -/

/-- One pass of the first loop for the index `k` keeps every other position and its threshold. -/
private theorem upgradeCredentialsStep_other {s s' : BeaconState preset .hegota}
    {th th' : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (ok : upgradeCredentialsStep (s, th) r = .ok (s', th')) {i : Nat}
    (other : r.validatorIndex.toNat ≠ i) :
    s'.validators.data[i]? = s.validators.data[i]? ∧ th'[i]? = th[i]? := by
  obtain ⟨v, t, -, -, ⟨-, -, rfl, rfl⟩ | ⟨-, switched, kept, rfl⟩⟩ :=
    upgradeCredentialsStep_ok ok
  · exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · cases eth1 : hasEth1WithdrawalCredential v
    · rw [kept eth1]
    · exact setValidator_getElem?_ne (switched eth1) other
  · split
    · rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        exact absurd (by simpa using same) other
      · rfl
    · rfl

/-- One pass of the first loop at the index `k`, which reads the validator `v` and threshold `t`.

It leaves `upgradeCompoundingCredentials v` there, unless `v` keeps `0x01` at the minimum threshold.

It records `t` exactly when that validator is compounding. -/
private theorem upgradeCredentialsStep_self {s s' : BeaconState preset .hegota}
    {th th' : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (ok : upgradeCredentialsStep (s, th) r = .ok (s', th')) :
    ∃ v t, s.validators.data[r.validatorIndex.toNat]? = some v ∧
      registrationThreshold preset r.sweepThreshold v = .ok t ∧
      ((hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true ∧
          s'.validators.data[r.validatorIndex.toNat]? = some v ∧
          th'[r.validatorIndex.toNat]? = th[r.validatorIndex.toNat]?) ∨
        (¬ (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true) ∧
          s'.validators.data[r.validatorIndex.toNat]? = some (upgradeCompoundingCredentials v) ∧
          th'[r.validatorIndex.toNat]? =
            if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) then some t
            else th[r.validatorIndex.toNat]?)) := by
  obtain ⟨v, t, vOk, tOk, ⟨eth1, keeps, rfl, rfl⟩ | ⟨notKept, switched, kept, rfl⟩⟩ :=
    upgradeCredentialsStep_ok ok
  · have read := getValidator_eq_ok_iff.mp vOk
    exact ⟨v, t, read, tOk, .inl ⟨eth1, keeps, read, rfl⟩⟩
  have read := getValidator_eq_ok_iff.mp vOk
  refine ⟨v, t, read, tOk, .inr ⟨notKept, ?_, ?_⟩⟩
  · cases eth1 : hasEth1WithdrawalCredential v
    · rw [kept eth1, upgradeCompoundingCredentials_of_not_eth1 eth1]
      exact read
    · exact setValidator_getElem?_self (switched eth1)
  · split
    · exact Std.TreeMap.getElem?_insert_self
    · rfl

/-- After the first loop, a position without a recorded threshold holds its validator unchanged.

A position with one holds a compounding validator. -/
theorem upgradeCredentials_positions {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds))
    {i : Nat} {v : Validator} (found : pre.validators.data[i]? = some v) :
    ∃ w, creds.validators.data[i]? = some w ∧ (thresholds[i]? = none → w = v) ∧
      (thresholds[i]?.isSome = true → hasCompoundingWithdrawalCredential w = true) := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  refine foldlM_ok_invariant
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∃ w, st.1.validators.data[i]? = some w ∧ (st.2[i]? = none → w = v) ∧
        (st.2[i]?.isSome = true → hasCompoundingWithdrawalCredential w = true))
    ?step ?start ok
  case start =>
    refine ⟨v, found, fun _ => rfl, fun recorded => ?_⟩
    rw [Std.TreeMap.getElem?_emptyc] at recorded
    cases recorded
  intro st r st' held step
  obtain ⟨s, th⟩ := st
  obtain ⟨s', th'⟩ := st'
  obtain ⟨w, wFound, same, compounding⟩ := held
  by_cases at_i : r.validatorIndex.toNat = i
  · subst at_i
    obtain ⟨u, t, uFound, -, ⟨-, -, kept, keptTh⟩ | ⟨-, written, recorded⟩⟩ :=
      upgradeCredentialsStep_self step
    · rw [wFound, Option.some.injEq] at uFound
      subst uFound
      exact ⟨w, kept, fun none => same (keptTh ▸ none),
        fun some => compounding (keptTh ▸ some)⟩
    · rw [wFound, Option.some.injEq] at uFound
      subst uFound
      refine ⟨_, written, fun none => ?_, fun some => ?_⟩
      · split at recorded
        · rw [recorded] at none
          cases none
        · rename_i notCompounding
          -- Without a switch the validator is not `0x01`, so the switch keeps it.
          cases eth1 : hasEth1WithdrawalCredential w
          · rw [upgradeCompoundingCredentials_of_not_eth1 eth1]
            exact same (recorded ▸ none)
          · exact absurd (upgradeCompoundingCredentials_compounding eth1) notCompounding
      · split at recorded
        · rename_i isCompounding
          exact isCompounding
        · rename_i notCompounding
          cases eth1 : hasEth1WithdrawalCredential w
          · rw [upgradeCompoundingCredentials_of_not_eth1 eth1]
            exact compounding (recorded ▸ some)
          · exact absurd (upgradeCompoundingCredentials_compounding eth1) notCompounding
  · obtain ⟨keepPos, keepTh⟩ := upgradeCredentialsStep_other step at_i
    exact ⟨w, keepPos.trans wFound, fun none => same (keepTh ▸ none),
      fun some => compounding (keepTh ▸ some)⟩

/-- With distinct owners, the first loop reads a registered validator as it is in `pre`.

It leaves it as it is when it keeps `0x01` at the minimum threshold, and records nothing for it.

Otherwise it leaves `upgradeCompoundingCredentials v`, and records `t` when that is compounding. -/
theorem upgradeCredentials_registered {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds))
    (distinct : ((upgradeValidatorRegistrations pre).toList.map (·.validatorIndex)).Nodup)
    {r : ValidatorPQRegistration} (registered : r ∈ upgradeValidatorRegistrations pre)
    {v : Validator} (found : pre.validators.data[r.validatorIndex.toNat]? = some v) {t : Gwei}
    (resolved : registrationThreshold preset r.sweepThreshold v = .ok t) :
    (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true ∧
        creds.validators.data[r.validatorIndex.toNat]? = some v ∧
        thresholds[r.validatorIndex.toNat]? = none) ∨
      (¬ (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true) ∧
        creds.validators.data[r.validatorIndex.toNat]? = some (upgradeCompoundingCredentials v) ∧
        thresholds[r.validatorIndex.toNat]? =
          if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) then some t
          else none) := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  obtain ⟨before, after, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr registered)
  -- No other registration of the loop names the index of `r`.
  have others : ∀ x ∈ before ++ after, x.validatorIndex.toNat ≠ r.validatorIndex.toNat := by
    rw [split, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at distinct
    intro x member same
    have same : x.validatorIndex = r.validatorIndex := UInt64.toNat_inj.mp same
    rcases List.mem_append.mp member with early | late
    · exact distinct.2.2 _ (List.mem_map_of_mem early) _ List.mem_cons_self same
    · exact distinct.2.1.1 (same ▸ List.mem_map_of_mem late)
  -- Those registrations keep the position and its threshold.
  have keeps : ∀ (xs : List ValidatorPQRegistration), (∀ x ∈ xs, x ∈ before ++ after) →
      ∀ {a b : BeaconState preset .hegota × Std.TreeMap Nat Gwei},
      xs.foldlM upgradeCredentialsStep a = .ok b →
      b.1.validators.data[r.validatorIndex.toNat]? = a.1.validators.data[r.validatorIndex.toNat]? ∧
        b.2[r.validatorIndex.toNat]? = a.2[r.validatorIndex.toNat]? := by
    intro xs inside a b fold
    refine foldlM_ok_invariant_of_mem
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        st.1.validators.data[r.validatorIndex.toNat]? =
            a.1.validators.data[r.validatorIndex.toNat]? ∧
          st.2[r.validatorIndex.toNat]? = a.2[r.validatorIndex.toNat]?)
      (fun st x st' member held step => ?_) ⟨rfl, rfl⟩ fold
    obtain ⟨s, th⟩ := st
    obtain ⟨s', th'⟩ := st'
    obtain ⟨pos, rec⟩ := upgradeCredentialsStep_other step (others x (inside x member))
    exact ⟨pos.trans held.1, rec.trans held.2⟩
  rw [split, List.foldlM_append, bind_ok_iff] at ok
  obtain ⟨⟨s0, th0⟩, early, rest⟩ := ok
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨⟨s1, th1⟩, step, late⟩ := rest
  obtain ⟨pos0, rec0⟩ := keeps before (fun x m => List.mem_append_left _ m) early
  obtain ⟨pos2, rec2⟩ := keeps after (fun x m => List.mem_append_right _ m) late
  dsimp only at pos0 rec0 pos2 rec2
  rw [Std.TreeMap.getElem?_emptyc] at rec0
  obtain ⟨u, t', uFound, tOk, ⟨eth1, kept, pos1, rec1⟩ | ⟨notKept, pos1, rec1⟩⟩ :=
    upgradeCredentialsStep_self step
  · rw [pos0, found, Option.some.injEq] at uFound
    subst uFound
    rw [resolved, Except.ok.injEq] at tOk
    subst tOk
    exact .inl ⟨eth1, kept, pos2.trans pos1, rec2.trans (rec1.trans rec0)⟩
  · rw [pos0, found, Option.some.injEq] at uFound
    subst uFound
    rw [resolved, Except.ok.injEq] at tOk
    subst tOk
    refine .inr ⟨notKept, pos2.trans pos1, ?_⟩
    rw [rec2, rec1, rec0]

/-! ## The second and third loops -/

/-- The second loop keeps the credentials at every position.

A transfer writes only the source's record, and `sourceRecord` keeps its credentials. -/
private theorem applyUpgradeConsolidations_credentials {creds first : BeaconState preset .hegota}
    {transfers : List (ValidatorIndex × ValidatorIndex × Gwei)}
    (fold : transfers.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) creds =
      .ok first)
    {i : Nat} {w : Validator} (found : creds.validators.data[i]? = some w) :
    ∃ w', first.validators.data[i]? = some w' ∧
      w'.withdrawalCredentials = w.withdrawalCredentials := by
  refine (applyUpgradeConsolidations_invariant (pre := creds)
    (fun b => ∃ w', b.validators.data[i]? = some w' ∧
      w'.withdrawalCredentials = w.withdrawalCredentials)
    (fun b source target amount b1 b2 sv bal b' _ _ held inc dec svOk _ _ set => ?_)
    ⟨w, found, rfl⟩ fold).1
  -- The two balance writes keep the registry.
  obtain ⟨_, set1⟩ := increaseBalance_ok inc
  obtain ⟨_, rfl⟩ := setBalance_ok set1
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, set2⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok set2
  obtain ⟨u, uFound, uCreds⟩ := held
  by_cases same : source.toNat = i
  · subst same
    refine ⟨_, setValidator_getElem?_self set, ?_⟩
    have read := getValidator_eq_ok_iff.mp svOk
    simp only [BeaconState.putBalance] at read
    rw [uFound, Option.some.injEq] at read
    subst read
    unfold sourceRecord
    split <;> exact uCreds
  · refine ⟨u, ?_, uCreds⟩
    rw [setValidator_getElem?_ne set same]
    simpa [BeaconState.putBalance] using uFound

/-- One pass of the third loop at the position `j` keeps every other position and its threshold. -/
private theorem raiseThresholdStep_other {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {th th' : Std.TreeMap Nat Gwei} {j : Nat} {t : Gwei}
    (small : j < 2 ^ 64) (step : raiseThresholdStep targets (b, th) (j, t) = .ok (b', th'))
    {i : Nat} (other : j ≠ i) :
    b'.validators.data[i]? = b.validators.data[i]? ∧ th'[i]? = th[i]? := by
  have jSmall : j.toUInt64.toNat = j := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  have keep : ∀ x, th.insert j x = th' → th'[i]? = th[i]? := fun x inserted => by
    rw [← inserted, Std.TreeMap.getElem?_insert]
    split
    · rename_i equal
      exact absurd (by simpa using equal) other
    · rfl
  obtain ⟨v, -, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok step
  · exact ⟨rfl, keep _ rfl⟩
  · exact ⟨setValidator_getElem?_ne set (by rw [jSmall]; exact other), keep _ rfl⟩

/-- One pass of the third loop at the position `j` keeps its credentials.

It records there the threshold `t` raised to the effective balance it leaves. -/
private theorem raiseThresholdStep_self {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {th th' : Std.TreeMap Nat Gwei} {j : Nat} {t : Gwei}
    (small : j < 2 ^ 64) (step : raiseThresholdStep targets (b, th) (j, t) = .ok (b', th')) :
    ∃ v w, b.validators.data[j]? = some v ∧ b'.validators.data[j]? = some w ∧
      w.withdrawalCredentials = v.withdrawalCredentials ∧
      th'[j]? = some (max t w.effectiveBalance) := by
  have jSmall : j.toUInt64.toNat = j := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok step
  · have read := getValidator_eq_ok_iff.mp vOk
    rw [jSmall] at read
    exact ⟨v, v, read, read, rfl, Std.TreeMap.getElem?_insert_self⟩
  · have read := getValidator_eq_ok_iff.mp vOk
    have written := setValidator_getElem?_self set
    rw [jSmall] at read written
    exact ⟨v, _, read, written, rfl, Std.TreeMap.getElem?_insert_self⟩

/-- The third loop keeps the credentials at every position, and records only recorded positions.

At a recorded position it records the threshold raised to the effective balance it leaves. -/
private theorem raiseThresholds_position {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei} {first merged : BeaconState preset .hegota}
    (fold : raiseThresholds targets thresholds first = .ok (merged, out))
    (small : ∀ j u, thresholds[j]? = some u → j < 2 ^ 64)
    {i : Nat} {w : Validator} (found : first.validators.data[i]? = some w) :
    ∃ w', merged.validators.data[i]? = some w' ∧
      w'.withdrawalCredentials = w.withdrawalCredentials ∧
      (thresholds[i]? = none → out[i]? = none) ∧
      ∀ t, thresholds[i]? = some t → out[i]? = some (max t w'.effectiveBalance) := by
  unfold raiseThresholds at fold
  -- Every pass keeps the credentials at `i`.
  have creds : ∀ (xs : List (Nat × Gwei)), (∀ e ∈ xs, e ∈ thresholds.toList) →
      ∀ {a b : BeaconState preset .hegota × Std.TreeMap Nat Gwei} {u : Validator},
      a.1.validators.data[i]? = some u → xs.foldlM (raiseThresholdStep targets) a = .ok b →
      ∃ u', b.1.validators.data[i]? = some u' ∧
        u'.withdrawalCredentials = u.withdrawalCredentials := by
    intro xs inside a b u uFound fold
    refine foldlM_ok_invariant_of_mem
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => ∃ u',
        st.1.validators.data[i]? = some u' ∧ u'.withdrawalCredentials = u.withdrawalCredentials)
      (fun st e st' member held step => ?_) ⟨u, uFound, rfl⟩ fold
    obtain ⟨s, th⟩ := st
    obtain ⟨s', th'⟩ := st'
    obtain ⟨j, t⟩ := e
    have jSmall := small j t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (inside _ member))
    obtain ⟨u', u'Found, u'Creds⟩ := held
    by_cases same : j = i
    · subst same
      obtain ⟨x, y, xFound, yFound, yCreds, -⟩ := raiseThresholdStep_self jSmall step
      rw [u'Found, Option.some.injEq] at xFound
      subst xFound
      exact ⟨y, yFound, yCreds.trans u'Creds⟩
    · exact ⟨u', (raiseThresholdStep_other jSmall step same).1.trans u'Found, u'Creds⟩
  cases recorded : thresholds[i]? with
  | none =>
    -- No pass writes the threshold at `i`.
    obtain ⟨⟨w', w'Found, w'Creds⟩, absent⟩ := foldlM_ok_invariant_of_mem
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        (∃ u', st.1.validators.data[i]? = some u' ∧
          u'.withdrawalCredentials = w.withdrawalCredentials) ∧ st.2[i]? = none)
      (fun st e st' member ⟨held, absent⟩ step => by
        obtain ⟨s, th⟩ := st
        obtain ⟨s', th'⟩ := st'
        obtain ⟨j, t⟩ := e
        have there := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
        have other : j ≠ i := fun same => by rw [same, recorded] at there; cases there
        obtain ⟨pos, rec⟩ := raiseThresholdStep_other (small j t there) step other
        obtain ⟨u', u'Found, u'Creds⟩ := held
        exact ⟨⟨u', pos.trans u'Found, u'Creds⟩, rec.trans absent⟩)
      ⟨⟨w, found, rfl⟩, recorded⟩ fold
    exact ⟨w', w'Found, w'Creds, fun _ => absent, fun _ present => nomatch present⟩
  | some t0 =>
    -- Split the loop at the pass for `i`; the passes before and after it name other positions.
    have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr recorded
    obtain ⟨before, after, split⟩ := List.append_of_mem member
    have distinct := Std.TreeMap.distinct_keys_toList (t := thresholds)
    rw [split, List.pairwise_append, List.pairwise_cons] at distinct
    have later : ∀ e ∈ after, e.1 ≠ i := fun e mem same =>
      distinct.2.1.1 e mem (by rw [same]; exact Nat.compare_eq_eq.mpr rfl)
    have inside : ∀ e ∈ before ++ (i, t0) :: after, e ∈ thresholds.toList := fun e mem => by
      rw [split]; exact mem
    rw [split, List.foldlM_append, bind_ok_iff] at fold
    obtain ⟨⟨s0, th0⟩, early, rest⟩ := fold
    rw [List.foldlM_cons, bind_ok_iff] at rest
    obtain ⟨⟨s1, th1⟩, step, rest⟩ := rest
    obtain ⟨u, uFound, uCreds⟩ := creds before (fun e m => inside e (List.mem_append_left _ m))
      found early
    obtain ⟨x, y, xFound, yFound, yCreds, yRec⟩ := raiseThresholdStep_self (small i t0 recorded)
      step
    dsimp only at uFound xFound
    rw [uFound, Option.some.injEq] at xFound
    subst xFound
    -- The later passes keep the validator and the threshold at `i`.
    obtain ⟨pos, rec⟩ := foldlM_ok_invariant_of_mem
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        st.1.validators.data[i]? = some y ∧ st.2[i]? = some (max t0 y.effectiveBalance))
      (fun st e st' mem ⟨pos, rec⟩ step => by
        obtain ⟨s, th⟩ := st
        obtain ⟨s', th'⟩ := st'
        obtain ⟨j, t⟩ := e
        have there := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
          (inside _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
        obtain ⟨pos', rec'⟩ := raiseThresholdStep_other (small j t there) step (later _ mem)
        exact ⟨pos'.trans pos, rec'.trans rec⟩)
      ⟨yFound, yRec⟩ rest
    refine ⟨y, pos, yCreds.trans uCreds, fun absent => (nomatch absent), fun t present => ?_⟩
    rw [← Option.some.inj present]
    exact rec

/-- At an applied target, the third loop records the threshold raised to the capped balance.

The balance is the target's balance in whole increments, at most `MAX_EFFECTIVE_BALANCE_PQ`.

The loop writes no balance, so it is the balance before the loop. -/
private theorem raiseThresholds_target {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei} {first merged : BeaconState preset .hegota}
    (fold : raiseThresholds targets thresholds first = .ok (merged, out))
    (small : ∀ j u, thresholds[j]? = some u → j < 2 ^ 64)
    {i : Nat} {t0 : Gwei} (recorded : thresholds[i]? = some t0) (target : i.toUInt64 ∈ targets) :
    ∃ bal, first.balances.data[i]? = some bal ∧
      out[i]? = some (max t0 (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ)) := by
  unfold raiseThresholds at fold
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr recorded
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  have distinct := Std.TreeMap.distinct_keys_toList (t := thresholds)
  rw [split, List.pairwise_append, List.pairwise_cons] at distinct
  have later : ∀ e ∈ after, e.1 ≠ i := fun e mem same =>
    distinct.2.1.1 e mem (by rw [same]; exact Nat.compare_eq_eq.mpr rfl)
  have inside : ∀ e ∈ before ++ (i, t0) :: after, e ∈ thresholds.toList := fun e mem => by
    rw [split]; exact mem
  rw [split, List.foldlM_append, bind_ok_iff] at fold
  obtain ⟨⟨s0, th0⟩, early, rest⟩ := fold
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨⟨s1, th1⟩, step, rest⟩ := rest
  -- The passes before it write no balance.
  have balances : s0.balances = first.balances := by
    refine foldlM_ok_invariant
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        st.1.balances = first.balances)
      (fun st e st' held step => ?_) rfl early
    obtain ⟨s, th⟩ := st
    obtain ⟨s', th'⟩ := st'
    obtain ⟨j, t⟩ := e
    obtain ⟨v, -, ⟨-, same, -⟩ | ⟨-, _, -, set, -⟩⟩ := raiseThresholdStep_ok step
    · subst same; exact held
    · obtain ⟨_, rfl⟩ := setValidator_ok set
      exact held
  have iSmall : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small i t0 recorded)]
  obtain ⟨v, -, ⟨absent, -, -⟩ | ⟨-, bal, balOk, -, rfl⟩⟩ := raiseThresholdStep_ok step
  · exact absurd target absent
  rw [getBalance_eq_getBalanceAt, getBalanceAt_eq_ok_iff, iSmall] at balOk
  refine ⟨bal, ?_, ?_⟩
  · rw [← balances]
    exact balOk
  -- The later passes keep the threshold at `i`.
  refine foldlM_ok_invariant_of_mem
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      st.2[i]? = some (max t0
        (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ)))
    (fun st e st' mem held step => ?_) Std.TreeMap.getElem?_insert_self rest
  obtain ⟨s, th⟩ := st
  obtain ⟨s', th'⟩ := st'
  obtain ⟨j, t⟩ := e
  have there := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
    (inside _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
  exact (raiseThresholdStep_other (small j t there) step (later _ mem)).2.trans held

/-! ## The whole pass -/

/-- The positions that the first loop records fit 64 bits, since each is a registration's index. -/
private theorem recorded_small {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    ∀ j u, thresholds[j]? = some u → j < 2 ^ 64 := by
  have good := (upgradeCredentials_invariant (targets := []) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial ok).2.2
  intro j u found
  obtain ⟨⟨r, -, named⟩, -⟩ := good j u found
  exact named ▸ r.validatorIndex.toNat_lt

/-- **What `process_validator_pq_registrations` leaves at one position** (fork.md :168–203).

A position without a returned threshold keeps its credentials whole.

A position with one holds compounding credentials.

Its threshold is the first loop's, raised to the effective balance that the pass leaves there. -/
theorem processValidatorPqRegistrations_position {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {i : Nat} {v : Validator} (found : pre.validators.data[i]? = some v) :
    ∃ w, merged.validators.data[i]? = some w ∧
      (out[i]? = none → w.withdrawalCredentials = v.withdrawalCredentials) ∧
      ∀ t, out[i]? = some t → hasCompoundingWithdrawalCredential w = true ∧
        ∃ base, t = max base w.effectiveBalance := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨u, uFound, unrecorded, compounding⟩ := upgradeCredentials_positions credsOk found
  obtain ⟨x, xFound, xCreds⟩ := applyUpgradeConsolidations_credentials firstFold uFound
  obtain ⟨w, wFound, wCreds, stays, raised⟩ :=
    raiseThresholds_position fold (recorded_small credsOk) xFound
  refine ⟨w, wFound, fun absent => ?_, fun t present => ?_⟩
  · cases recorded : thresholds[i]? with
    | none => rw [wCreds, xCreds, unrecorded recorded]
    | some base => rw [raised base recorded] at absent; cases absent
  · cases recorded : thresholds[i]? with
    | none => rw [stays recorded] at present; cases present
    | some base =>
      have isCompounding := compounding (by rw [recorded]; rfl)
      refine ⟨?_, base, ?_⟩
      · simpa [hasCompoundingWithdrawalCredential, wCreds, xCreds] using isCompounding
      · rw [raised base recorded, Option.some.injEq] at present
        exact present.symm

/-- **What `process_validator_pq_registrations` leaves for a registered validator.**

The owners of the registrations are distinct.

The first loop resolves the threshold `t` from `pre` (`registrationThreshold_toNat`).

It is the threshold in range, else the Heze maximum of `v`.

A `0x01` validator at `MIN_ACTIVATION_BALANCE` keeps its credentials whole, and gets no threshold.

Otherwise its credentials are `upgradeCompoundingCredentials v`'s.

Compounding ones also get `t`, raised to the effective balance that the pass leaves. -/
theorem processValidatorPqRegistrations_registered {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    (distinct : ((upgradeValidatorRegistrations pre).toList.map (·.validatorIndex)).Nodup)
    {r : ValidatorPQRegistration} (registered : r ∈ upgradeValidatorRegistrations pre)
    {v : Validator} (found : pre.validators.data[r.validatorIndex.toNat]? = some v) {t : Gwei}
    (resolved : registrationThreshold preset r.sweepThreshold v = .ok t) :
    ∃ w, merged.validators.data[r.validatorIndex.toNat]? = some w ∧
      ((hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true ∧
          w.withdrawalCredentials = v.withdrawalCredentials ∧
          out[r.validatorIndex.toNat]? = none) ∨
        (¬ (hasEth1WithdrawalCredential v = true ∧ keepsEth1Credentials preset t = true) ∧
          w.withdrawalCredentials = (upgradeCompoundingCredentials v).withdrawalCredentials ∧
          out[r.validatorIndex.toNat]? =
            if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) then
              some (max t w.effectiveBalance)
            else none)) := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  rcases upgradeCredentials_registered credsOk distinct registered found resolved with
    ⟨eth1, kept, uFound, recorded⟩ | ⟨notKept, uFound, recorded⟩
  · obtain ⟨x, xFound, xCreds⟩ := applyUpgradeConsolidations_credentials firstFold uFound
    obtain ⟨w, wFound, wCreds, stays, -⟩ :=
      raiseThresholds_position fold (recorded_small credsOk) xFound
    exact ⟨w, wFound, .inl ⟨eth1, kept, wCreds.trans xCreds, stays recorded⟩⟩
  · obtain ⟨x, xFound, xCreds⟩ := applyUpgradeConsolidations_credentials firstFold uFound
    obtain ⟨w, wFound, wCreds, stays, raised⟩ :=
      raiseThresholds_position fold (recorded_small credsOk) xFound
    refine ⟨w, wFound, .inr ⟨notKept, wCreds.trans xCreds, ?_⟩⟩
    split at recorded
    · rename_i isCompounding
      simp only [isCompounding, ↓reduceIte]
      exact raised t recorded
    · rename_i notCompounding
      simp only [notCompounding]
      exact stays recorded

/-- **The pass returns a threshold for each applied target.**

An applied target recorded a threshold in the first loop, and the third loop keeps it, raised. -/
theorem processValidatorPqRegistrations_target {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {e : ValidatorIndex × ValidatorIndex} (applied : e ∈ appliedConsolidations pre)
    {v : Validator} (found : pre.validators.data[e.2.toNat]? = some v) :
    ∃ t, out[e.2.toNat]? = some t := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  -- The applied target holds a threshold of the first loop.
  have contains : thresholds.contains e.2.toNat = true := by
    unfold appliedConsolidations appliedTransfers at applied
    rw [credsOk] at applied
    dsimp only at applied
    split at applied
    · rename_i st fold'
      obtain ⟨list, -, rfl, recorded, -⟩ := foldlM_applyCappedConsolidation_ok fold'
      obtain ⟨t, member, rfl⟩ := List.mem_map.mp applied
      exact recorded t member
    · cases applied
  obtain ⟨u, uFound, -, -⟩ := upgradeCredentials_positions credsOk found
  obtain ⟨x, xFound, -⟩ := applyUpgradeConsolidations_credentials firstFold uFound
  obtain ⟨w, -, -, -, raised⟩ := raiseThresholds_position fold (recorded_small credsOk) xFound
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at contains
  obtain ⟨base, recorded⟩ := Option.isSome_iff_exists.mp contains
  exact ⟨_, raised base recorded⟩

/-- A `0x01` validator whose registered threshold is out of range keeps `0x01`.

Its threshold falls back to its Heze maximum, `MIN_ACTIVATION_BALANCE`. -/
theorem keepsEth1Credentials_of_outOfRange {r : ValidatorPQRegistration} {v : Validator}
    {t : Gwei} (resolved : registrationThreshold preset r.sweepThreshold v = .ok t)
    (eth1 : hasEth1WithdrawalCredential v = true)
    (outside : ¬ (preset.MIN_ACTIVATION_BALANCE.toNat ≤
        r.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      r.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat)) :
    keepsEth1Credentials preset t = true := by
  have value := registrationThreshold_toNat resolved
  have notCompounding : hasCompoundingWithdrawalCredential v = false := by
    simp only [hasEth1WithdrawalCredential, beq_iff_eq] at eth1
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, eth1,
      beq_eq_false_iff_ne, ne_eq]
    decide
  simp only [requestOf, Threshold.requested, outside, ↓reduceIte, getMaxEffectiveBalance,
    notCompounding, Bool.false_eq_true] at value
  simp only [keepsEth1Credentials, beq_iff_eq]
  exact UInt64.toNat_inj.mp value

/-! ## The upgrade -/

/-- **What the upgrade to PQ writes at one position** (fork.md :504–506).

The credentials are those that `process_validator_pq_registrations` leaves.

The sweep threshold is the one that the pass returns there, else `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem upgradeToPq_position {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {merged : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {i : Nat} {u : Validator} (found : merged.validators.data[i]? = some u) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.withdrawalCredentials = u.withdrawalCredentials ∧
      w.sweepThreshold = (registrationThresholds (removeUnfinalizedRegistrations pre)).getD i
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  have computed := upgradeToPq_validators ok merge
  have hi : i < merged.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨outSize, each⟩ := computeValidators_spec computed
  have ho : i < post.validators.data.size := outSize ▸ hi
  obtain ⟨x, step, out⟩ := each i hi ho
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
  refine ⟨_, Array.getElem?_eq_getElem ho, ?_, ?_⟩
  · rw [out, upgradeSweepThreshold_withdrawalCredentials, upgradePqKeys_withdrawalCredentials,
      upgradePqValidator_credentials step, found]
  · rw [out, upgradeSweepThreshold_sweepThreshold]

/-- **An unkeyed validator after the upgrade** (fork.md :303–305 at 60f972c2b).

A validator to which the registration pass returns no threshold keeps its credentials whole.

So bytes 1 and 2 stay as they were, and no cap is read from them.

Its sweep threshold is the default, `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem upgradeToPq_unkeyed {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {v : Validator} (found : pre.validators.data[i]? = some v)
    (unkeyed : (registrationThresholds (removeUnfinalizedRegistrations pre))[i]? = none) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.sweepThreshold = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp merge
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  -- The removal of unfinalized registrations keeps the validators.
  obtain ⟨u, uFound, kept, -⟩ := processValidatorPqRegistrations_position pass
    (i := i) (v := v) found
  rw [named] at unkeyed
  obtain ⟨w, wFound, wCreds, wThreshold⟩ := upgradeToPq_position ok merge uFound
  refine ⟨w, wFound, wCreds.trans (kept unkeyed), ?_⟩
  rw [wThreshold, named, Std.TreeMap.getD_eq_getD_getElem?, unkeyed, Option.getD_none]

/-! ## Balances -/

/-- **The upgrade keeps the balance of a validator in no applied pair.**

The applied pairs are those of the state after the finality filter.

The upgrade carries the merged balances, and only applied transfers move a balance. -/
theorem upgradeToPq_balance_of_unrelated {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {x : ValidatorIndex}
    (outside : ∀ e ∈ appliedConsolidations (removeUnfinalizedRegistrations pre),
      x ≠ e.1 ∧ x ≠ e.2) :
    ((post.balances.data[x.toNat]?).getD 0).toNat = balanceOf pre x := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  rw [upgradeToPq_balances ok merge]
  change balanceOf merged x = _
  rw [balanceOf_mergeConsolidationRegistrations merge, foldl_transfer_unrelated (fun e member =>
      outside (e.1, e.2.1) (by
        rw [← map_fst_transferEvents]; exact List.mem_map_of_mem member)),
    balanceOf_removeUnfinalizedRegistrations]

/-- **An applied source ends the upgrade with its balance less its amount** (b2ac52cef).

The owners of the registrations are distinct, so no applied target is an applied source.

A drained source ends with nothing; a partial one keeps the remainder. -/
theorem upgradeToPq_balance_of_source {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) {e : ValidatorIndex × ValidatorIndex × Nat}
    (applied : e ∈ (appliedTransfers (removeUnfinalizedRegistrations pre)).map transferEvent) :
    ((post.balances.data[e.1.toNat]?).getD 0).toNat = balanceOf pre e.1 - e.2.2 := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  rw [upgradeToPq_balances ok merge]
  change balanceOf merged e.1 = _
  obtain ⟨sources, terminal⟩ :=
    appliedTransfers_sources_terminal (ownersDistinct_removeUnfinalizedRegistrations owners)
  rw [balanceOf_mergeConsolidationRegistrations merge, foldl_transfer_apply _ sources terminal,
    balanceOf_removeUnfinalizedRegistrations]
  generalize (appliedTransfers (removeUnfinalizedRegistrations pre)).map transferEvent = events
    at applied sources terminal ⊢
  -- The source receives nothing, and sends only its own transfer.
  have noIn : inflowOf events e.1 = 0 := by
    unfold inflowOf
    rw [List.filter_eq_nil_iff.mpr fun f member same =>
      terminal f member (by rw [of_decide_eq_true same]; exact List.mem_map_of_mem applied)]
    rfl
  have out : outflowOf events e.1 = e.2.2 := by
    have perm := List.perm_cons_erase applied
    have nd := (perm.map Prod.fst).nodup_iff.mp sources
    simp only [List.map_cons] at nd
    have fresh : e.1 ∉ (events.erase e).map Prod.fst := (List.nodup_cons.mp nd).1
    unfold outflowOf
    rw [((perm.filter _).map _).sum_nat, List.filter_cons_of_pos (by simp),
      List.filter_eq_nil_iff.mpr fun f member same =>
        fresh (by rw [← of_decide_eq_true same]; exact List.mem_map_of_mem member)]
    simp
  rw [noIn, out, Nat.add_zero]

/-- **Each applied target of the merge loop ends at most at the cap.**

A pair applies only when its target is below the cap, counting what it has received.

Its amount is at most the room left below the cap.

The proof reads only the cap check, so it holds for any eligibility predicate. -/
theorem cappedSelect_target_le (b : ValidatorIndex → Nat)
    (eligible : ValidatorIndex × ValidatorIndex → Bool) (cap : Nat) :
    ∀ (acc : List Transfer) (l : List (ValidatorIndex × ValidatorIndex)),
      (∀ q ∈ acc, b q.2.1 + inflowOf acc q.2.1 ≤ cap) →
      ∀ q ∈ cappedSelect b eligible cap acc l,
        b q.2.1 + inflowOf (cappedSelect b eligible cap acc l) q.2.1 ≤ cap
  | acc, [], within => by simpa [cappedSelect] using within
  | acc, p :: l, within => by
    unfold cappedSelect
    split
    · rename_i holds
      have lt := holds.2
      refine cappedSelect_target_le b eligible cap _ l fun q member => ?_
      have flow : ∀ x, inflowOf (acc ++
          [(p.1, p.2, min (b p.1) (cap - (b p.2 + inflowOf acc p.2)))]) x =
          inflowOf acc x +
            if p.2 = x then min (b p.1) (cap - (b p.2 + inflowOf acc p.2)) else 0 := by
        intro x
        unfold inflowOf
        by_cases same : p.2 = x <;> simp [List.filter_append, same]
      rw [flow]
      have fill := Nat.min_le_right (b p.1) (cap - (b p.2 + inflowOf acc p.2))
      rcases List.mem_append.mp member with old | new
      · by_cases same : p.2 = q.2.1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true same), ← same]
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false same)]
          simpa using within q old
      · rw [List.mem_singleton.mp new, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        dsimp only
        omega
    · exact cappedSelect_target_le b eligible cap acc l within

/-- **A validator in no applied pair keeps its effective balance through the pass.**

The first loop writes only credentials.

A transfer rewrites only its source, and the third loop writes only applied targets. -/
theorem processValidatorPqRegistrations_effectiveBalance {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (ok : processValidatorPqRegistrations pre = .ok (merged, out))
    {i : ValidatorIndex}
    (outside : ∀ e ∈ appliedConsolidations pre, i ≠ e.1 ∧ i ≠ e.2) :
    (merged.validators.data[i.toNat]?).map (·.effectiveBalance) =
      (pre.validators.data[i.toNat]?).map (·.effectiveBalance) := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  -- The first loop keeps every effective balance.
  have one : (creds.validators.data[i.toNat]?).map (·.effectiveBalance) =
      (pre.validators.data[i.toNat]?).map (·.effectiveBalance) := by
    unfold upgradeCredentials at credsOk
    rw [← Array.foldlM_toList] at credsOk
    refine foldlM_ok_invariant
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        (st.1.validators.data[i.toNat]?).map (·.effectiveBalance) =
          (pre.validators.data[i.toNat]?).map (·.effectiveBalance))
      (fun st r st' held step => ?_) rfl credsOk
    obtain ⟨b, th⟩ := st
    obtain ⟨b', th'⟩ := st'
    obtain ⟨v, -, vOk, -, ⟨-, -, rfl, -⟩ | ⟨-, switched, kept, -⟩⟩ := upgradeCredentialsStep_ok step
    · exact held
    cases eth1 : hasEth1WithdrawalCredential v
    · rw [kept eth1]; exact held
    · have set := switched eth1
      by_cases same : r.validatorIndex.toNat = i.toNat
      · dsimp only at held ⊢
        rw [← same] at held ⊢
        rw [setValidator_getElem?_self set, ← held, getValidator_eq_ok_iff.mp vOk]
        simp [upgradeCompoundingCredentials, eth1]
      · dsimp only at held ⊢
        rw [setValidator_getElem?_ne set same]
        exact held
  -- A transfer rewrites only its source.
  have two : first.validators.data[i.toNat]? = creds.validators.data[i.toNat]? := by
    refine foldlM_ok_invariant_of_mem
      (fun b : BeaconState preset .hegota =>
        b.validators.data[i.toNat]? = creds.validators.data[i.toNat]?)
      (fun b e b' member held step => ?_) rfl firstFold
    obtain ⟨_, _, _, _, inc, dec, -, -, -, set⟩ := applyUpgradeConsolidation_ok step
    obtain ⟨_, set'⟩ := increaseBalance_ok inc
    obtain ⟨_, rfl⟩ := setBalance_ok set'
    unfold decreaseBalance at dec
    simp only [bind_ok_iff] at dec
    obtain ⟨_, -, set2⟩ := dec
    obtain ⟨_, rfl⟩ := setBalance_ok set2
    have apart : e.1.toNat ≠ i.toNat := fun same =>
      (outside (e.1, e.2.1) (mem_appliedConsolidations_of_transfer member)).1
        (UInt64.toNat_inj.mp same).symm
    rw [setValidator_getElem?_ne set apart]
    simpa [BeaconState.putBalance] using held
  -- The third loop writes only applied targets.
  have three : merged.validators.data[i.toNat]? = first.validators.data[i.toNat]? := by
    unfold raiseThresholds at fold
    refine foldlM_ok_invariant
      (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
        st.1.validators.data[i.toNat]? = first.validators.data[i.toNat]?)
      (fun st e st' held step => ?_) rfl fold
    obtain ⟨b, th⟩ := st
    obtain ⟨b', th'⟩ := st'
    obtain ⟨j, t⟩ := e
    obtain ⟨v, -, ⟨-, same, -⟩ | ⟨isTarget, bal, -, written, -⟩⟩ := raiseThresholdStep_ok step
    · subst same; exact held
    have apart : j.toUInt64.toNat ≠ i.toNat := fun same => by
      obtain ⟨e, member, named⟩ := List.mem_map.mp isTarget
      exact (outside e member).2 (named.trans (UInt64.toNat_inj.mp same)).symm
    dsimp only at held ⊢
    rw [setValidator_getElem?_ne written apart]
    exact held
  rw [three, two, one]

/-! ## Excess -/

/-- The excess of a validator with balance `balance` at `fork`: what lies above its cap.

The cap is `withdrawalMaxEffectiveBalance`, the most that the sweep leaves in place. -/
def excess (preset : Preset) (fork : Base.Fork) (v : Validator) (balance : Nat) : Nat :=
  balance - (withdrawalMaxEffectiveBalance preset fork v).toNat

/-- With the default threshold, the PQ cap is the Heze cap of the same credentials. -/
theorem withdrawalMaxEffectiveBalance_pq_default {v w : Validator}
    (credentials : w.withdrawalCredentials = v.withdrawalCredentials)
    (threshold : w.sweepThreshold = preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
    withdrawalMaxEffectiveBalance preset .pq w =
      withdrawalMaxEffectiveBalance preset .hegota v := by
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
  rw [credentials, threshold]
  cases isCompoundingWithdrawalCredential v.withdrawalCredentials <;> simp +decide

/-- **A transfer's source record keeps its effective balance or rounds the remainder down.**

`sourceRecord` takes the smaller of the old effective balance and the rounded remainder.

The rounded remainder is the remainder in whole increments.

On the old-balance arm the old effective balance is at most that rounded remainder.

That arm gives no bound on the remainder above the effective balance.

Only the rounded arm gives the strict bound: the remainder exceeds it by less than one increment.

The increment is positive, as `applyUpgradeConsolidation_ok` gives. -/
theorem sourceRecord_effectiveBalance (epoch : Epoch) (bal : Gwei) (v : Validator)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) :
    ((sourceRecord preset epoch bal v).effectiveBalance = v.effectiveBalance ∧
        v.effectiveBalance.toNat ≤
          bal.toNat - bal.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∨
      ((sourceRecord preset epoch bal v).effectiveBalance.toNat =
          bal.toNat - bal.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
        bal.toNat - (sourceRecord preset epoch bal v).effectiveBalance.toNat <
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≠ 0 := fun zero =>
      increment (UInt64.toNat_inj.mp (by simpa using zero))
    omega
  have rem : (bal % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
      bal.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := UInt64.toNat_mod _ _
  have rounded : (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
      bal.toNat - bal.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, rem]; exact Nat.mod_le _ _), rem]
  have small := Nat.mod_lt bal.toNat positive
  have record : (sourceRecord preset epoch bal v).effectiveBalance =
      min v.effectiveBalance (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) := by
    unfold sourceRecord
    split <;> rfl
  rw [record, UInt64.min_def]
  split
  · rename_i le
    rw [UInt64.le_iff_toNat_le, rounded] at le
    exact .inl ⟨rfl, le⟩
  · rename_i gt
    refine .inr ⟨rounded, ?_⟩
    rw [rounded]
    have := Nat.mod_le bal.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    omega

/-- **The old-balance arm can leave a remainder an increment or more above the effective balance.**

On mainnet the increment is 1 ETH.

A source at effective balance 32 ETH and balance 35 ETH that moves 1 ETH keeps 34 ETH.

Its record keeps the effective balance 32 ETH, so the remainder exceeds it by 2 ETH. -/
theorem sourceRecord_kept_witness (epoch : Epoch) (v : Validator)
    (eb : v.effectiveBalance = 32 * 10 ^ 9) :
    (sourceRecord Preset.mainnet epoch (34 * 10 ^ 9) v).effectiveBalance = 32 * 10 ^ 9 ∧
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ 34 * 10 ^ 9 - 32 * 10 ^ 9 := by
  have record : (sourceRecord Preset.mainnet epoch (34 * 10 ^ 9) v).effectiveBalance =
      min v.effectiveBalance
        (34 * 10 ^ 9 - 34 * 10 ^ 9 % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT) := by
    unfold sourceRecord
    split <;> rfl
  rw [record, eb]
  decide

/-- **An unkeyed validator keeps its excess, unless it is an applied source** (option (a)).

The pass returns no threshold for it, so it keeps its credentials and gets the Electra maximum.

So its cap stays; it is no applied target, so its balance stays as well.

An applied source ends with its balance less its amount (`upgradeToPq_balance_of_source`). -/
theorem upgradeToPq_excess_unkeyed {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : ValidatorIndex}
    {v : Validator} (found : pre.validators.data[i.toNat]? = some v)
    (unkeyed : (registrationThresholds (removeUnfinalizedRegistrations pre))[i.toNat]? = none)
    (notSource : ∀ e ∈ appliedConsolidations (removeUnfinalizedRegistrations pre), i ≠ e.1) :
    ∃ w, post.validators.data[i.toNat]? = some w ∧
      excess preset .pq w ((post.balances.data[i.toNat]?).getD 0).toNat =
        excess preset .hegota v (balanceOf pre i) := by
  obtain ⟨w, wFound, credentials, threshold⟩ := upgradeToPq_unkeyed ok found unkeyed
  refine ⟨w, wFound, ?_⟩
  -- An applied target gets a threshold from the pass, and `i` gets none.
  have outside : ∀ e ∈ appliedConsolidations (removeUnfinalizedRegistrations pre),
      i ≠ e.1 ∧ i ≠ e.2 := by
    intro e applied
    refine ⟨notSource e applied, fun same => ?_⟩
    obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
    obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp merge
    have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
      unfold registrationThresholds
      rw [pass]
    subst same
    obtain ⟨t, recorded⟩ := processValidatorPqRegistrations_target pass applied found
    rw [named, recorded] at unkeyed
    cases unkeyed
  rw [excess, excess, upgradeToPq_balance_of_unrelated ok outside,
    withdrawalMaxEffectiveBalance_pq_default credentials threshold]

/-- The arithmetic of the target bound.

A balance of at most `M + I` exceeds its raised threshold by at most `I`. -/
private theorem excess_le_increment {bal t M I : UInt64} (hI : I ≠ 0)
    (fits : bal.toNat ≤ M.toNat + I.toNat) :
    bal.toNat - (max t (min (bal - bal % I) M)).toNat ≤ I.toNat := by
  have pos : 0 < I.toNat := by
    rcases Nat.eq_zero_or_pos I.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hI
    · exact h
  have modN : (bal % I).toNat = bal.toNat % I.toNat := UInt64.toNat_mod bal I
  have modLe : bal % I ≤ bal := by
    rw [UInt64.le_iff_toNat_le, modN]; exact Nat.mod_le _ _
  have subN : (bal - bal % I).toNat = bal.toNat - bal.toNat % I.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ modLe, modN]
  have lt := Nat.mod_lt bal.toNat pos
  have minLe : min (bal - bal % I) M ≤ max t (min (bal - bal % I) M) := by
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.max_def]
    split
    · exact Nat.le_refl _
    · rename_i h; rw [UInt64.le_iff_toNat_le] at h; omega
  rw [UInt64.le_iff_toNat_le] at minLe
  have minN : (min (bal - bal % I) M).toNat = min (bal.toNat - bal.toNat % I.toNat) M.toNat := by
    simp only [UInt64.min_def, UInt64.le_iff_toNat_le, subN]
    split <;> omega
  omega

/-- **An applied target ends within one increment of its cap** (option (a) of item 1).

Its balance is at most `MAX_EFFECTIVE_BALANCE_PQ` (b2ac52cef).

The proof reads only the weaker bound `MAX_EFFECTIVE_BALANCE_PQ + EFFECTIVE_BALANCE_INCREMENT`.

Its threshold is at least that balance in whole increments, capped at `MAX_EFFECTIVE_BALANCE_PQ`.

It is compounding, so the threshold is its cap. -/
theorem upgradeToPq_excess_target {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide))
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    {e : ValidatorIndex × ValidatorIndex}
    (applied : e ∈ appliedConsolidations (removeUnfinalizedRegistrations pre))
    {v : Validator} (found : pre.validators.data[e.2.toNat]? = some v) :
    ∃ w, post.validators.data[e.2.toNat]? = some w ∧
      excess preset .pq w ((post.balances.data[e.2.toNat]?).getD 0).toNat ≤
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp merge
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok pass
  -- The applied target recorded a threshold in the first loop.
  have contains : thresholds.contains e.2.toNat = true := by
    have applied' := applied
    unfold appliedConsolidations appliedTransfers at applied'
    rw [credsOk] at applied'
    dsimp only at applied'
    split at applied'
    · rename_i st fold'
      obtain ⟨list, -, rfl, recorded, -⟩ := foldlM_applyCappedConsolidation_ok fold'
      obtain ⟨t, member, rfl⟩ := List.mem_map.mp applied'
      exact recorded t member
    · cases applied'
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at contains
  obtain ⟨t0, recorded⟩ := Option.isSome_iff_exists.mp contains
  have target : e.2.toNat.toUInt64 ∈
      (appliedConsolidations (removeUnfinalizedRegistrations pre)).map (·.2) := by
    simpa using List.mem_map_of_mem (f := Prod.snd) applied
  obtain ⟨bal, firstBal, outRec⟩ :=
    raiseThresholds_target fold (recorded_small credsOk) recorded target
  -- The third loop writes no balance, and the upgrade carries the merged balances.
  have kept : merged.balances = first.balances := raiseThresholds_writes
    (fun b => b.balances = first.balances)
    (fun b i w b' held set => by obtain ⟨_, rfl⟩ := setValidator_ok set; exact held) rfl fold
  have postBal : ((post.balances.data[e.2.toNat]?).getD 0).toNat = bal.toNat := by
    rw [upgradeToPq_balances ok merge, kept, firstBal]
    rfl
  -- That balance is at most the cap of the merge loop (b2ac52cef).
  --
  -- `excess_le_increment` reads the weaker bound, the cap plus one increment.
  have fits : bal.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have owners' := ownersDistinct_removeUnfinalizedRegistrations owners
    obtain ⟨sources, terminal⟩ := appliedTransfers_sources_terminal owners'
    have read : balanceOf merged e.2 = bal.toNat := by
      simp [balanceOf, kept, firstBal]
    -- The applied pair is the pair of one applied transfer.
    have applied' := applied
    rw [← map_fst_transferEvents] at applied'
    obtain ⟨t, tMem, tPair⟩ := List.mem_map.mp applied'
    have into : t.2.1 = e.2 := by rw [← tPair]
    -- The target sends nothing.
    have noOut : outflowOf ((appliedTransfers (removeUnfinalizedRegistrations pre)).map
        transferEvent) e.2 = 0 := by
      unfold outflowOf
      rw [List.filter_eq_nil_iff.mpr fun f member same => terminal t tMem (by
        rw [into, ← of_decide_eq_true same]; exact List.mem_map_of_mem member)]
      rfl
    rw [← read, balanceOf_mergeConsolidationRegistrations merge,
      foldl_transfer_apply _ sources terminal, noOut, Nat.sub_zero]
    have eq := appliedTransfers_eq_cappedSelect owners' credsOk merge
    have bound := cappedSelect_target_le (balanceOf (removeUnfinalizedRegistrations pre))
      (fun q => thresholds.contains q.2.toNat &&
        activeAt (removeUnfinalizedRegistrations pre) q.1 &&
        activeAt (removeUnfinalizedRegistrations pre) q.2) (mergeCap preset) []
      (getConsolidationTargets (removeUnfinalizedRegistrations pre)) (by simp) t (eq ▸ tMem)
    rw [← eq, into] at bound
    unfold mergeCap at bound
    omega
  -- The validator after the upgrade: compounding, with the recorded threshold.
  obtain ⟨u, uFound, -, compounding⟩ := processValidatorPqRegistrations_position pass
    (i := e.2.toNat) (v := v) found
  obtain ⟨w, wFound, wCreds, wThreshold⟩ := upgradeToPq_position ok merge uFound
  rw [named, Std.TreeMap.getD_eq_getD_getElem?, outRec, Option.getD_some] at wThreshold
  have isCompounding := (compounding _ outRec).1
  refine ⟨w, wFound, ?_⟩
  have cap : withdrawalMaxEffectiveBalance preset .pq w = w.sweepThreshold := by
    unfold withdrawalMaxEffectiveBalance
    have : hasCompoundingWithdrawalCredential w = true := by
      simpa [hasCompoundingWithdrawalCredential, wCreds] using isCompounding
    simp [this]
  rw [excess, postBal, cap, wThreshold]
  exact excess_le_increment increment fits

/-- **A keyed validator in no applied pair: its excess is at most balance − effective balance.**

Both are the Heze ones: no applied pair moves its balance, and the pass keeps its effective balance.

Its threshold is raised to at least that effective balance.

It is compounding, so the threshold is its cap.

So its excess is at most `max(excess before, balance − effective balance)`, the plan's form. -/
theorem upgradeToPq_excess_keyed {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : ValidatorIndex}
    {v : Validator} (found : pre.validators.data[i.toNat]? = some v) {t : Gwei}
    (keyed : (registrationThresholds (removeUnfinalizedRegistrations pre))[i.toNat]? = some t)
    (outside : ∀ e ∈ appliedConsolidations (removeUnfinalizedRegistrations pre),
      i ≠ e.1 ∧ i ≠ e.2) :
    ∃ w, post.validators.data[i.toNat]? = some w ∧
      ((post.balances.data[i.toNat]?).getD 0).toNat = balanceOf pre i ∧
      w.effectiveBalance = v.effectiveBalance ∧
      excess preset .pq w (balanceOf pre i) ≤ balanceOf pre i - v.effectiveBalance.toNat := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp merge
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at keyed
  obtain ⟨u, uFound, -, compounding⟩ := processValidatorPqRegistrations_position pass
    (i := i.toNat) (v := v) found
  obtain ⟨isCompounding, base, raised⟩ := compounding t keyed
  obtain ⟨w, wFound, wCreds, wThreshold⟩ := upgradeToPq_position ok merge uFound
  rw [named, Std.TreeMap.getD_eq_getD_getElem?, keyed, Option.getD_some, raised] at wThreshold
  -- The upgrade keeps the merged effective balance.
  have computed := upgradeToPq_validators ok merge
  have sizes := (computeValidators_spec computed).1
  have inMerged : i.toNat < merged.validators.data.size := (Array.getElem?_eq_some_iff.mp uFound).1
  have effective := (computeValidators_kept computed i.toNat inMerged (sizes ▸ inMerged)).2.1
  have mergedRead : merged.validators.data[i.toNat] = u := by
    simpa [Array.getElem?_eq_getElem inMerged] using uFound
  have postRead : post.validators.data[i.toNat]'(sizes ▸ inMerged) = w := by
    simpa [Array.getElem?_eq_getElem (sizes ▸ inMerged : i.toNat < post.validators.data.size)]
      using wFound
  rw [mergedRead, postRead] at effective
  have kept := processValidatorPqRegistrations_effectiveBalance pass outside
  rw [uFound] at kept
  change some u.effectiveBalance = (pre.validators.data[i.toNat]?).map (·.effectiveBalance) at kept
  rw [found, Option.map_some, Option.some.injEq] at kept
  refine ⟨w, wFound, upgradeToPq_balance_of_unrelated ok outside, effective.trans kept, ?_⟩
  have cap : withdrawalMaxEffectiveBalance preset .pq w = w.sweepThreshold := by
    unfold withdrawalMaxEffectiveBalance
    have : hasCompoundingWithdrawalCredential w = true := by
      simpa [hasCompoundingWithdrawalCredential, wCreds] using isCompounding
    simp [this]
  have above : w.effectiveBalance.toNat ≤ w.sweepThreshold.toNat := by
    rw [wThreshold, effective, ← UInt64.le_iff_toNat_le]
    simp only [UInt64.max_def]
    split
    · exact UInt64.le_refl _
    · rename_i h
      rw [UInt64.le_iff_toNat_le] at h ⊢
      omega
  rw [excess, cap, ← kept, ← effective]
  omega

/-! ## The exact exit of a source that keeps a remainder -/

/-- **A source that keeps a remainder exits at the upgrade epoch `F`** (b2ac52cef).

It has no surviving self-registration, so `compute_validators` exits it at `min(old, F)`.

The merge applied its transfer, so it was active at `F` (`appliedTransfers_active`).

So its old exit is after `F`, and the minimum is `F`; the caller adds no activity premise.

A slashed one keeps its withdrawable epoch, and an unslashed one gets `min(old, F + delay)`. -/
theorem upgradeToPq_epochs_of_partial {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {t : ValidatorIndex × ValidatorIndex × Gwei}
    (applied : t ∈ appliedTransfers (removeUnfinalizedRegistrations pre))
    (unregistered : registeredAt pre t.1.toNat = false)
    (kept : movedAt pre t.1.toNat = false) :
    ∃ v w, pre.validators.data[t.1.toNat]? = some v ∧
      post.validators.data[t.1.toNat]? = some w ∧ w.exitEpoch = getCurrentEpoch pre ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.slashed = false → w.withdrawableEpoch.toNat = min v.withdrawableEpoch.toNat
        ((getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) := by
  have inRange : t.1.toNat < pre.validators.data.size :=
    appliedTransfers_source_lt (pre := removeUnfinalizedRegistrations pre) applied
  obtain ⟨w, found, exit, withdrawable⟩ :=
    upgradeToPq_epochs_of_unregistered ok inRange unregistered kept
  -- The merge checked the source active at `F`, so its old exit is after `F`.
  have active := appliedTransfers_active applied
  have after : (getCurrentEpoch pre).toNat < pre.validators.data[t.1.toNat].exitEpoch.toNat := by
    simp only [activeAt, Array.getElem?_eq_getElem inRange, Option.any_some] at active
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact UInt64.lt_iff_toNat_lt.mp active.2
  refine ⟨_, w, Array.getElem?_eq_getElem inRange, found, ?_, fun slashed => ?_, fun slashed => ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [exit]
    omega
  · simp only [slashed, ↓reduceIte] at withdrawable
    exact UInt64.toNat_inj.mp withdrawable
  · simpa [slashed] using withdrawable

end EthLib.Consensus.MassConsolidation.Ranked
