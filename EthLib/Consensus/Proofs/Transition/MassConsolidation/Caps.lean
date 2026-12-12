module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal

/-!
# The caps of the threshold pass refine `Threshold.cap`

`get_upgrade_max_effective_balance` (fork.md:143–163 at d6491af02) is `Threshold.cap`.

The threshold pass (fork.md:218–232) then writes the weights of `Threshold.weight`.

It turns `0x01` into `0x02`, stores the cap, and keeps bytes 3 to 31 of the credentials.

Each statement assumes successful calls, and reads the validator and the balance at the index.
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

/-- The smaller of two words, read as a natural number. -/
private theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split
  · rename_i le
    exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
  · rename_i gt
    exact (Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp gt)))).symm

/-- The first maximum is the threshold in range, else the Heze maximum of the validator. -/
theorem upgradeThresholdMax_toNat {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} {v : Validator} {base : Gwei}
    (found : getValidator pre r.validatorIndex = .ok v)
    (ok : upgradeThresholdMax pre r = .ok base) : base.toNat = requestOf preset r v := by
  unfold upgradeThresholdMax at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, thresholdOk, ok⟩ := ok
  have product := (Uint64.mulChecked_ok_iff.mp (mapError_ok_iff.mp thresholdOk)).2
  simp only [UInt16.toNat_toUInt64] at product
  simp only [requestOf, Threshold.requested]
  by_cases out : (decide (threshold < preset.MIN_ACTIVATION_BALANCE) ||
      decide (threshold > preset.MAX_EFFECTIVE_BALANCE_PQ)) = true
  · simp only [out, ↓reduceIte, bind_ok_iff, pure, Except.pure] at ok
    obtain ⟨w, wOk, eq⟩ := ok
    rw [found, Except.ok.injEq] at wOk
    subst wOk
    simp only [Except.ok.injEq] at eq
    subst eq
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

/-- `get_upgrade_max_effective_balance` is `Threshold.cap` of the resolved request.

It falls back to the Heze maximum, and rises only when the balance is more than one increment above.
-/
theorem getUpgradeMaxEffectiveBalance_toNat {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} {v : Validator} {balance m : Gwei}
    (found : getValidator pre r.validatorIndex = .ok v)
    (read : getBalance pre r.validatorIndex = .ok balance)
    (ok : getUpgradeMaxEffectiveBalance pre r = .ok m) : m.toNat = capOf preset r v balance := by
  unfold getUpgradeMaxEffectiveBalance at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨first, firstOk, bal, balOk, raised, raisedOk, ok⟩ := ok
  rw [read, Except.ok.injEq] at balOk
  subst balOk
  have base := upgradeThresholdMax_toNat found firstOk
  have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp raisedOk)).2
  simp only [capOf, Threshold.cap, ← base]
  -- The checked sum `first + increment` is exact, so the strict test reads on natural numbers.
  have test : raised < balance ↔
      first.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < balance.toNat := by
    rw [UInt64.lt_iff_toNat_lt, sum]
  by_cases lt : raised < balance
  · by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [lt, zero, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ok
    simp only [lt, zero, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [test.mp lt, ↓reduceIte, toNat_min, Base.Uint64.toNat_sub_mod]
  · simp only [lt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [mt test.mpr lt, ↓reduceIte]

/-- At most one increment above the request, the cap is the request: equality does not raise it. -/
theorem getUpgradeMaxEffectiveBalance_toNat_of_le {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} {v : Validator} {balance m : Gwei}
    (found : getValidator pre r.validatorIndex = .ok v)
    (read : getBalance pre r.validatorIndex = .ok balance)
    (ok : getUpgradeMaxEffectiveBalance pre r = .ok m)
    (within : balance.toNat ≤ requestOf preset r v + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    m.toNat = requestOf preset r v := by
  rw [getUpgradeMaxEffectiveBalance_toNat found read ok]
  simp only [capOf, Threshold.cap, show ¬ (requestOf preset r v +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat < balance.toNat) by omega, ↓reduceIte]

/-- More than one increment above the request, the cap is the balance in whole increments.

It is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem getUpgradeMaxEffectiveBalance_toNat_of_lt {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} {v : Validator} {balance m : Gwei}
    (found : getValidator pre r.validatorIndex = .ok v)
    (read : getBalance pre r.validatorIndex = .ok balance)
    (ok : getUpgradeMaxEffectiveBalance pre r = .ok m)
    (above : requestOf preset r v + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < balance.toNat) :
    m.toNat = min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  rw [getUpgradeMaxEffectiveBalance_toNat found read ok]
  simp only [capOf, Threshold.cap, above, ↓reduceIte]

/-! ## One write of the threshold pass -/

/-- Storing the cap writes it into compounding credentials and keeps any other validator. -/
private theorem storeUpgradeMaxEffectiveBalance_eq' {u c : Validator} {m : Gwei}
    (ok : storeUpgradeMaxEffectiveBalance preset u m = .ok c) :
    c = (if hasCompoundingWithdrawalCredential u then setMaxEffectiveBalance preset u m else u) ∧
      (hasCompoundingWithdrawalCredential u = true → preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) := by
  unfold storeUpgradeMaxEffectiveBalance at ok
  split at ok
  · rename_i compounding
    by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
    repeat' first
      | (split at ok)
      | (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok; done)
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨by simp [compounding], fun _ => zero⟩
  · rename_i compounding
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨by simp [compounding], fun h => absurd h compounding⟩

/-- The credentials that one write of the threshold pass leaves at its index. -/
private theorem upgradeRegistrationStep_credentials_eq {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration} {v : Validator}
    (found : getValidator b r.validatorIndex = .ok v)
    (step : upgradeRegistrationStep targets b r = .ok b') :
    ∃ m w, getUpgradeMaxEffectiveBalance b r = .ok m ∧
      b'.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.withdrawalCredentials = (if hasCompoundingWithdrawalCredential
          (upgradeCompoundingCredentials v) then
        setMaxEffectiveBalance preset (upgradeCompoundingCredentials v) m
        else upgradeCompoundingCredentials v).withdrawalCredentials ∧
      (hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true →
        preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) := by
  unfold upgradeRegistrationStep at step
  -- Both branches write the stored credentials `c`; only the effective balance differs.
  have finish {m : Gwei} {c : Validator} {e : Gwei}
      (mOk : getUpgradeMaxEffectiveBalance b r = .ok m)
      (cOk : storeUpgradeMaxEffectiveBalance preset (upgradeCompoundingCredentials v) m = .ok c)
      (set : b.setValidator r.validatorIndex { c with effectiveBalance := e } = .ok b') :
      ∃ m w, getUpgradeMaxEffectiveBalance b r = .ok m ∧
        b'.validators.data[r.validatorIndex.toNat]? = some w ∧
        w.withdrawalCredentials = (if hasCompoundingWithdrawalCredential
            (upgradeCompoundingCredentials v) then
          setMaxEffectiveBalance preset (upgradeCompoundingCredentials v) m
          else upgradeCompoundingCredentials v).withdrawalCredentials ∧
        (hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true →
          preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) := by
    obtain ⟨cEq, nonzero⟩ := storeUpgradeMaxEffectiveBalance_eq' cOk
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    refine ⟨m, { c with effectiveBalance := e }, mOk, by simp [BeaconState.putValidator], ?_,
      nonzero⟩
    show c.withdrawalCredentials = _
    rw [cEq]
  by_cases inTargets : targets.contains r.validatorIndex = true
  all_goals simp only [inTargets, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at step
  · by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    all_goals simp only [zero, ↓reduceIte, bind_ok_iff] at step
    · simp [throw, throwThe, MonadExceptOf.throw] at step
    obtain ⟨v', vOk, m, mOk, c, cOk, -, -, e, -, set⟩ := step
    rw [found, Except.ok.injEq] at vOk
    subst vOk
    exact finish mOk cOk set
  · obtain ⟨v', vOk, m, mOk, c, cOk, e, -, set⟩ := step
    rw [found, Except.ok.injEq] at vOk
    subst vOk
    exact finish mOk cOk set

/-- Execution credentials switch to compounding ones: `0x01` becomes `0x02`, and `0x02` stays. -/
private theorem compounding_upgradeCompoundingCredentials {v : Validator}
    (execution : hasExecutionWithdrawalCredential v = true) :
    hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials v) = true := by
  unfold upgradeCompoundingCredentials
  split
  · simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]
  · rename_i eth1
    simpa [hasExecutionWithdrawalCredential, eth1] using execution

/-- One write of the threshold pass gives the weight of `Threshold.weight`.

A transfer target takes its balance in whole increments, and any other validator its old weight.

Both are capped. -/
theorem upgradeRegistrationStep_effectiveBalance {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration} {v : Validator}
    {balance : Gwei} (found : getValidator b r.validatorIndex = .ok v)
    (read : getBalance b r.validatorIndex = .ok balance)
    (step : upgradeRegistrationStep targets b r = .ok b') :
    ∃ w, b'.validators.data[r.validatorIndex.toNat]? = some w ∧
      w.effectiveBalance.toNat = Threshold.weight (targets.contains r.validatorIndex)
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
        (requestOf preset r v) balance.toNat v.effectiveBalance.toNat := by
  obtain ⟨v', m, w, vOk, mOk, set, -, eb, -⟩ := upgradeRegistrationStep_written step
  rw [found, Except.ok.injEq] at vOk
  subst vOk
  have cap := getUpgradeMaxEffectiveBalance_toNat found read mOk
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨w, by simp [BeaconState.putValidator], ?_⟩
  simp only [capOf] at cap
  rcases eb with ⟨outside, eq⟩ | ⟨member, bal, balOk, eq⟩
  · have no : targets.contains r.validatorIndex = false := by simpa using outside
    simp only [Threshold.weight, no, Bool.false_eq_true, ↓reduceIte, eq, toNat_min, cap]
  · rw [read, Except.ok.injEq] at balOk
    subst balOk
    have yes : targets.contains r.validatorIndex = true := by simpa using member
    simp only [Threshold.weight, yes, ↓reduceIte, eq, toNat_min, cap, Base.Uint64.toNat_sub_mod]

/-- Storing a cap writes bytes 1 and 2 only. -/
private theorem setMaxEffectiveBalance_credentials (u : Validator) (m : Gwei) {j : Nat}
    (h : j < 32) (outside : j ≠ 1 ∧ j ≠ 2) :
    (setMaxEffectiveBalance preset u m).withdrawalCredentials[j] = u.withdrawalCredentials[j] := by
  simp only [setMaxEffectiveBalance]
  rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]

/-- One write of the threshold pass keeps bytes 3 to 31 of the credentials.

These hold the execution address of `0x01` and `0x02` credentials.

Execution credentials become compounding, and any other credentials stay. -/
theorem upgradeRegistrationStep_credentials {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration} {v : Validator}
    (found : getValidator b r.validatorIndex = .ok v)
    (step : upgradeRegistrationStep targets b r = .ok b') :
    ∃ w, b'.validators.data[r.validatorIndex.toNat]? = some w ∧
      (∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
      (hasExecutionWithdrawalCredential v = true → hasCompoundingWithdrawalCredential w = true) ∧
      (hasExecutionWithdrawalCredential v = false →
        w.withdrawalCredentials = v.withdrawalCredentials) := by
  obtain ⟨m, w, -, written, wEq, -⟩ := upgradeRegistrationStep_credentials_eq found step
  -- The switch writes byte 0 only.
  have switch (j : Nat) (h : j < 32) (nonzero : j ≠ 0) :
      (upgradeCompoundingCredentials v).withdrawalCredentials[j] = v.withdrawalCredentials[j] := by
    unfold upgradeCompoundingCredentials
    split
    · exact Vector.getElem_set_ne (by decide) h (by omega)
    · rfl
  refine ⟨w, written, fun j h three => ?_, fun execution => ?_, fun plain => ?_⟩
  · rw [wEq]
    split
    · rw [setMaxEffectiveBalance_credentials _ _ h (by omega), switch j h (by omega)]
    · exact switch j h (by omega)
  · have compounding := compounding_upgradeCompoundingCredentials execution
    simp only [compounding, ↓reduceIte] at wEq
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential] at *
    rw [wEq, setMaxEffectiveBalance_credentials _ _ (by decide) (by decide)]
    exact compounding
  · have notEth1 : hasEth1WithdrawalCredential v = false := by
      cases h : hasEth1WithdrawalCredential v <;> simp_all [hasExecutionWithdrawalCredential]
    have notComp : hasCompoundingWithdrawalCredential v = false := by
      cases h : hasCompoundingWithdrawalCredential v <;> simp_all [hasExecutionWithdrawalCredential]
    have same : upgradeCompoundingCredentials v = v := by
      simp [upgradeCompoundingCredentials, notEth1]
    simp only [same, notComp, Bool.false_eq_true, ↓reduceIte] at wEq
    exact wEq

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

/-- With execution credentials, the cap stored by the threshold pass reads back at PQ.

It is the cap of `Threshold.cap`, with the preset's caps in order, aligned, and fitting two bytes.
-/
theorem upgradeRegistrationStep_storedCap (ordered : MergeCapsOrdered preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (fits :
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 16)
    {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration} {v : Validator}
    {balance : Gwei} (found : getValidator b r.validatorIndex = .ok v)
    (read : getBalance b r.validatorIndex = .ok balance)
    (step : upgradeRegistrationStep targets b r = .ok b')
    (execution : hasExecutionWithdrawalCredential v = true) :
    ∃ w, b'.validators.data[r.validatorIndex.toNat]? = some w ∧
      hasCompoundingWithdrawalCredential w = true ∧
      (withdrawalMaxEffectiveBalance preset .pq w).toNat = capOf preset r v balance := by
  obtain ⟨m, w, mOk, written, wEq, nonzero⟩ := upgradeRegistrationStep_credentials_eq found step
  have compounding := compounding_upgradeCompoundingCredentials execution
  simp only [compounding, ↓reduceIte] at wEq
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := nonzero compounding
    have : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≠ 0 := fun h =>
      this (UInt64.toNat_inj.mp (by simpa using h))
    omega
  have cap := getUpgradeMaxEffectiveBalance_toNat found read mOk
  -- The Heze maximum is from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`.
  have fallback : preset.MIN_ACTIVATION_BALANCE.toNat ≤ (getMaxEffectiveBalance preset v).toNat ∧
      (getMaxEffectiveBalance preset v).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    have := UInt64.le_iff_toNat_le.mp ordered.1
    have := UInt64.le_iff_toNat_le.mp ordered.2
    unfold getMaxEffectiveBalance
    split <;> omega
  -- So is the request, and the cap is at least the request.
  have request : preset.MIN_ACTIVATION_BALANCE.toNat ≤ requestOf preset r v ∧
      requestOf preset r v ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    simp only [requestOf, Threshold.requested]
    split <;> omega
  have raised : requestOf preset r v ≤ capOf preset r v balance :=
    (Threshold.bounds positive request.2 balance.toNat).1
  have low : preset.MIN_ACTIVATION_BALANCE ≤ m := by
    rw [UInt64.le_iff_toNat_le, cap]
    omega
  have high := getUpgradeMaxEffectiveBalance_le ordered mOk
  have stored := withdrawalMaxEffectiveBalance_setMax' compounding low high
    (getUpgradeMaxEffectiveBalance_cap mOk aligned)
    (Nat.lt_of_le_of_lt (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp high)) fits)
  -- The cap at PQ reads the credentials only.
  have same : withdrawalMaxEffectiveBalance preset .pq w =
      withdrawalMaxEffectiveBalance preset .pq
        (setMaxEffectiveBalance preset (upgradeCompoundingCredentials v) m) := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [wEq]
  refine ⟨w, written, ?_, by rw [same, stored, cap]⟩
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential] at *
  rw [wEq, setMaxEffectiveBalance_credentials _ _ (by decide) (by decide)]
  exact compounding

/-! ## The hysteresis exception -/

/-- The next update of effective balances catches up with a cap that the pass raised.

The pass keeps a non-target's old weight under a raised cap, so its balance can exceed the band.

Then the update at PQ, at the same balance, gives the weight a transfer target gets at the pass. -/
theorem updatedEffectiveBalance_of_upgradeRegistrationStep
    (ordered : MergeCapsOrdered preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (fits :
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 16)
    {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration} {v w : Validator}
    {balance e : Gwei} (found : getValidator b r.validatorIndex = .ok v)
    (read : getBalance b r.validatorIndex = .ok balance)
    (step : upgradeRegistrationStep targets b r = .ok b')
    (execution : hasExecutionWithdrawalCredential v = true)
    (written : b'.validators.data[r.validatorIndex.toNat]? = some w)
    (gap : w.effectiveBalance.toNat + preset.upwardBand < balance.toNat)
    (update : updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset .pq w) balance
      w.effectiveBalance = .ok e) :
    e.toNat = Threshold.weight true preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat (requestOf preset r v) balance.toNat 0 := by
  obtain ⟨w', found', -, stored⟩ :=
    upgradeRegistrationStep_storedCap ordered aligned fits found read step execution
  rw [written, Option.some.injEq] at found'
  subst found'
  rcases updatedEffectiveBalance_split update with ⟨-, inside, -⟩ | ⟨rfl, -⟩
  · omega
  · simp only [Threshold.weight, ↓reduceIte, toNat_min, Base.Uint64.toNat_sub_mod, stored, capOf]

/-! ## The whole pass -/

/-- What the pass keeps of credentials: bytes 3 to 31, execution ones and compounding ones. -/
private def CredentialsKept (v w : Validator) : Prop :=
  (∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
    (hasExecutionWithdrawalCredential v = true → hasExecutionWithdrawalCredential w = true) ∧
    (hasCompoundingWithdrawalCredential v = true → hasCompoundingWithdrawalCredential w = true)

private theorem CredentialsKept.of_eq {v w : Validator}
    (same : w.withdrawalCredentials = v.withdrawalCredentials) : CredentialsKept v w := by
  refine ⟨fun j h _ => by rw [same], fun e => ?_, fun c => ?_⟩
  · simpa [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
      hasCompoundingWithdrawalCredential, same] using e
  · simpa [hasCompoundingWithdrawalCredential, same] using c

private theorem CredentialsKept.trans {u v w : Validator} (one : CredentialsKept u v)
    (two : CredentialsKept v w) : CredentialsKept u w :=
  ⟨fun j h three => (two.1 j h three).trans (one.1 j h three), fun e => two.2.1 (one.2.1 e),
    fun c => two.2.2 (one.2.2 c)⟩

/-- Every validator of `s` has one at its position in `t` that keeps its credentials. -/
private def PositionsKept (s t : BeaconState preset .hegota) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ CredentialsKept v w

private theorem PositionsKept.refl (s : BeaconState preset .hegota) : PositionsKept s s :=
  fun _ v found => ⟨v, found, .of_eq rfl⟩

private theorem PositionsKept.trans {a b c : BeaconState preset .hegota}
    (one : PositionsKept a b) (two : PositionsKept b c) : PositionsKept a c := by
  intro i v found
  obtain ⟨w, wFound, keep⟩ := one i v found
  obtain ⟨x, xFound, keep'⟩ := two i w wFound
  exact ⟨x, xFound, keep.trans keep'⟩

/-- A write of one validator that keeps the credentials of the one it replaces. -/
private theorem PositionsKept.put {s : BeaconState preset .hegota} {i : Nat}
    (inside : i < s.validators.data.size) {w : Validator}
    (keep : ∀ v, s.validators.data[i]? = some v → CredentialsKept v w) :
    PositionsKept s (s.putValidator i inside w) := by
  intro j v found
  by_cases same : i = j
  · subst same
    exact ⟨w, by simp [BeaconState.putValidator], keep v found⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Array.getElem?_set, same] using found,
      .of_eq rfl⟩

/-- A transfer writes the source's exit and effective balance, and no credentials. -/
private theorem PositionsKept.transfers {pre first : BeaconState preset .hegota}
    {targetOf : List (ValidatorIndex × ValidatorIndex)}
    (fold : targetOf.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok first) :
    PositionsKept pre first := by
  refine (applyUpgradeConsolidations_invariant (PositionsKept pre) ?_ (.refl pre) fold).1
  intro b source target d b1 b2 sv b' _ _ held _ inc zero svOk set
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine held.trans (PositionsKept.put inside fun v found => ?_)
  rw [getValidator_eq_ok_iff] at svOk
  simp only [BeaconState.putBalance] at svOk found
  rw [svOk, Option.some.injEq] at found
  subst found
  exact .of_eq rfl

/-- One write of the threshold pass keeps the credentials at every position. -/
private theorem PositionsKept.step {targets : List ValidatorIndex}
    {b b' : BeaconState preset .hegota} {r : ValidatorPQRegistration}
    (step : upgradeRegistrationStep targets b r = .ok b') : PositionsKept b b' := by
  obtain ⟨v, -, w, vOk, -, set, -⟩ := upgradeRegistrationStep_ok step
  obtain ⟨w', written, suffix, execution, plain⟩ := upgradeRegistrationStep_credentials vOk step
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine PositionsKept.put inside fun u found => ?_
  rw [getValidator_eq_ok_iff, found, Option.some.injEq] at vOk
  subst vOk
  have same : some w = some w' := by
    rw [← written]
    simp [BeaconState.putValidator]
  rw [Option.some.injEq] at same
  subst same
  refine ⟨suffix, fun e => ?_, fun c => ?_⟩
  · simp [hasExecutionWithdrawalCredential, execution e]
  · exact execution (by simp [hasExecutionWithdrawalCredential, c])

/-- `process_validator_pq_registrations` keeps bytes 3 to 31 of every validator's credentials.

So no execution address changes.

Every self-registered validator with `0x01` or `0x02` credentials leaves with `0x02` ones. -/
theorem mergeConsolidationRegistrations_credentials {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v) :
    ∃ w, merged.validators.data[i]? = some w ∧
      (∀ j (h : j < 32), 3 ≤ j → w.withdrawalCredentials[j] = v.withdrawalCredentials[j]) ∧
      (hasExecutionWithdrawalCredential v = true →
        (∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) →
        hasCompoundingWithdrawalCredential w = true) := by
  obtain ⟨targetOf, first, -, firstFold, secondFold⟩ := mergeConsolidationRegistrations_ok ok
  have one := PositionsKept.transfers firstFold
  have two : PositionsKept first merged :=
    foldlM_ok_invariant (PositionsKept first) (fun _ _ _ held step => held.trans (.step step))
      (.refl first) secondFold
  obtain ⟨w, wFound, keep⟩ := (one.trans two) i v found
  refine ⟨w, wFound, keep.1, fun execution ⟨r, member, index⟩ => ?_⟩
  -- Split the second loop at the registration `r`.
  rw [upgradeValidatorRegistrations_moves firstFold] at secondFold
  obtain ⟨before, after, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr member)
  rw [split, List.foldlM_append, bind_ok_iff] at secondFold
  obtain ⟨b0, beforeFold, rest⟩ := secondFold
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨b1, written, afterFold⟩ := rest
  have toB0 : PositionsKept pre b0 := one.trans (foldlM_ok_invariant (PositionsKept first)
    (fun _ _ _ held step => held.trans (.step step)) (.refl first) beforeFold)
  have fromB1 : PositionsKept b1 merged := foldlM_ok_invariant (PositionsKept b1)
    (fun _ _ _ held step => held.trans (.step step)) (.refl b1) afterFold
  obtain ⟨u, uFound, uKeep⟩ := toB0 i v found
  rw [← index] at uFound
  obtain ⟨x, xFound, -, compounding, -⟩ :=
    upgradeRegistrationStep_credentials (getValidator_eq_ok_iff.mpr uFound) written
  obtain ⟨y, yFound, yKeep⟩ := fromB1 _ x xFound
  rw [index, wFound, Option.some.injEq] at yFound
  subst yFound
  exact yKeep.2.2 (compounding (uKeep.2.1 execution))

/-! ## Controls

Each case runs the executable on the minimal preset, where an increment is 1 ETH.

Each expected value is what the spec's own functions give at d6491af02, not a value of this file.

The comment above each case names a wrong reading of the spec that gives another value.
-/

/-- Credentials with first byte `prefix0`, two zero bytes, then `0x22` in bytes 3 to 31. -/
private abbrev controlCredentials (prefix0 : UInt8) : Bytes32 :=
  (Vector.replicate 32 (0x22 : UInt8)).set 0 prefix0 |>.set 1 0 |>.set 2 0

/-- An active validator with the given credentials and effective balance. -/
private abbrev controlValidator (prefix0 : UInt8) (effective : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 0⟩, controlCredentials prefix0, effective, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- Validator 0's self-registration with the given threshold. -/
private abbrev controlRegistration (threshold : UInt16) : ValidatorPQRegistration :=
  ⟨0, 0, Vector.replicate 72 7, threshold, 0⟩

/-- Any Heze state whose registry holds only validator 0, at the given balance. -/
private abbrev controlState (s : BeaconState Preset.minimal .hegota) (prefix0 : UInt8)
    (effective balance : Gwei) : BeaconState Preset.minimal .hegota :=
  { s with
    validators := Serialization.Ssz.RootedForkList.ofData #[controlValidator prefix0 effective]
      (fun _ => by rw [Array.size_singleton]; decide)
    balances := ⟨#[balance], fun _ => by rw [Array.size_singleton]; decide⟩ }

/-- The first three credential bytes after the switch and the store of `cap`. -/
private abbrev controlStored (prefix0 : UInt8) (cap : Gwei) : Option (UInt8 × UInt8 × UInt8) :=
  (storeUpgradeMaxEffectiveBalance Preset.minimal
    (upgradeCompoundingCredentials (controlValidator prefix0 32000000000)) cap).toOption.map
      fun w => (w.withdrawalCredentials[0], w.withdrawalCredentials[1], w.withdrawalCredentials[2])

-- Equality does not raise: a balance of exactly one increment over 32 ETH keeps 32 ETH.
--
-- Raising at equality (`≥` for `>`) gives 33 ETH.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 33000000000)
      (controlRegistration 32)).toOption = some 32000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- The same at the `0x01` fallback of 32 ETH, which the threshold 0 selects.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 1 32000000000 33000000000)
      (controlRegistration 0)).toOption = some 32000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- Strictly more than one increment raises: 33.5 ETH gives 33 ETH, and 34 ETH gives 34 ETH.
--
-- Raising only at two increments over, or to the unrounded balance, gives other values.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 33500000000)
      (controlRegistration 32)).toOption = some 33000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 34000000000)
      (controlRegistration 32)).toOption = some 34000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- Threshold 0 is out of range, so a `0x02` validator falls back to the Heze maximum of 2,048 ETH.
--
-- Without the fallback the zero request is raised to the balance, 40 ETH.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 40000000000)
      (controlRegistration 0)).toOption = some 2048000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- Thresholds 31 and 65,535 ETH are out of range too, and fall back to 2,048 ETH.
--
-- Without the fallback, 31 rises to 40 ETH, and 65,535 ETH stays above `MAX_EFFECTIVE_BALANCE_PQ`.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 40000000000)
      (controlRegistration 31)).toOption = some 2048000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 40000000000)
      (controlRegistration 65535)).toOption = some 2048000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- The fallback is the Heze maximum of the validator: 32 ETH for `0x01`, which 40 ETH raises.
--
-- A fallback to `MAX_EFFECTIVE_BALANCE_ELECTRA` for every validator gives 2,048 ETH.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 1 32000000000 40000000000)
      (controlRegistration 0)).toOption = some 40000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- An in-range threshold of 64 ETH is the cap, and a balance of 9,000 ETH raises it to 8,192 ETH.
--
-- A raise without the protocol maximum gives 9,000 ETH.
example (s : BeaconState Preset.minimal .hegota) :
    (getUpgradeMaxEffectiveBalance (controlState s 2 32000000000 9000000000000)
      (controlRegistration 64)).toOption = some 8192000000000 := by
  dsimp only [Except.toOption, getUpgradeMaxEffectiveBalance, upgradeThresholdMax, getValidator,
    getBalance, controlState]
  decide +kernel

-- A registered `0x01` validator with 34 ETH and threshold 0 has a 34 ETH cap (above).
--
-- It becomes `0x02` and stores 34 increments.
--
-- Leaving it `0x01` stores no cap: `(1, 0, 0)`.
example : controlStored 1 34000000000 = some (2, 34, 0) := by
  decide +kernel

-- `0x00` credentials stay as they are.
--
-- Making every registered validator `0x02` gives `(2, 34, 0)`.
example : controlStored 0 34000000000 = some (0, 0, 0) := by
  decide +kernel

-- The weights that `upgradeRegistrationStep_effectiveBalance` equates with the write.
--
-- A non-target with 32 ETH weight, a 32 ETH request and 34 ETH keeps 32 ETH under the 34 ETH cap.
example : Threshold.weight false 1000000000 8192000000000 32000000000 34000000000 32000000000 =
    32000000000 := by
  decide

-- A target with the same balance takes 34 ETH. Recomputing no target weight keeps 32 ETH.
example : Threshold.weight true 1000000000 8192000000000 32000000000 34000000000 32000000000 =
    34000000000 := by
  decide

-- A target at exactly one increment over its 32 ETH request keeps 32 ETH.
--
-- Raising at equality, or an uncapped target weight, gives 33 ETH.
example : Threshold.weight true 1000000000 8192000000000 32000000000 33000000000 32000000000 =
    32000000000 := by
  decide

-- The switch and the stored cap keep bytes 3 to 31, so the execution address.
--
-- Rebuilding the credentials from the prefix and the cap loses the address.
example :
    ((setMaxEffectiveBalance Preset.minimal
      (upgradeCompoundingCredentials (controlValidator 1 32000000000)) 34000000000)
        |>.withdrawalCredentials.toList.drop 3) = (controlCredentials 1).toList.drop 3 := by
  decide

-- At PQ the stored 34 increments read back as a 34 ETH cap.
--
-- The next update at 34 ETH lifts the kept 32 ETH weight to 34 ETH.
--
-- Reading the cap of the old `0x01` credentials leaves 32 ETH.
example :
    (updatedEffectiveBalance Preset.minimal
      (withdrawalMaxEffectiveBalance Preset.minimal .pq (setMaxEffectiveBalance Preset.minimal
        (upgradeCompoundingCredentials (controlValidator 1 32000000000)) 34000000000))
      34000000000 32000000000).toOption = some 34000000000 := by
  decide +kernel

end EthLib.Consensus.MassConsolidation.Ranked
