module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt

/-!
# Proofs: weak subjectivity

The period at each fork has a closed form, and it is at least the withdrawal delay.

A checkpoint within its period at some slot is within it at every earlier slot.

On mainnet, the period is at most 3558 epochs in Electra and Fulu.

From Gloas, it is at most 1658 epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- Two errors with one code come from one constructor. -/
theorem WeakSubjectivityError.code_injective (e₁ e₂ : WeakSubjectivityError)
    (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code is one more than the index of its constructor.
  have back : ∀ e : WeakSubjectivityError, e.code.toNat - 1 = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

/-! ## The closed forms -/

/-- From Electra: the period of a balance and a churn succeeds exactly when nothing overflows.

The churn must also be nonzero, and the period is then the delay plus `10 t / (200 c)`.

Here `t` is the total active balance and `c` the churn. -/
theorem balanceChurnPeriod_eq_ok_iff {minDelay total churn period : UInt64} :
    balanceChurnPeriod minDelay total churn = .ok period ↔
      10 * total.toNat < 2 ^ 64 ∧ 200 * churn.toNat < 2 ^ 64 ∧ 0 < churn.toNat ∧
        minDelay.toNat + 10 * total.toNat / (200 * churn.toNat) < 2 ^ 64 ∧
        period.toNat = minDelay.toNat + 10 * total.toNat / (200 * churn.toNat) := by
  have hD : SAFETY_DECAY.toNat = 10 := rfl
  unfold balanceChurnPeriod
  simp only [bind_ok_iff, mulChecked_ok_iff, divChecked_ok_iff, addChecked_ok_iff, hD,
    UInt64.toNat_ofNat, ne_eq, ← UInt64.toNat_inj]
  constructor
  · rintro ⟨a, ⟨h₁, ha⟩, b, ⟨h₂, hb⟩, c, ⟨h₃, hc⟩, d, ⟨h₄, hd⟩, h₅, h₆⟩
    rw [hb] at hc h₃
    rw [ha, hc] at hd
    rw [hc] at h₄
    rw [hd] at h₅ h₆
    -- The divisor is `2 * churn * 100`, which is `200 * churn`.
    have hdivisor : 2 * churn.toNat * 100 = 200 * churn.toNat := by omega
    rw [hdivisor] at h₅ h₆
    exact ⟨h₁, by omega, by omega, h₅, h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨a, ha⟩ := exists_toNat_eq h₁
    obtain ⟨b, hb⟩ := exists_toNat_eq (n := 2 * churn.toNat) (by omega)
    obtain ⟨c, hc⟩ := exists_toNat_eq h₂
    obtain ⟨d, hd⟩ := exists_toNat_eq (n := 10 * total.toNat / (200 * churn.toNat)) (by omega)
    refine ⟨a, ⟨h₁, ha⟩, b, ⟨by omega, hb⟩, c, ⟨by omega, by omega⟩, d, ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [hd, ha, hc]
    · rwa [hd]
    · rwa [hd]

/-- From Electra: the period of a balance and a churn is at least the delay. -/
theorem le_of_balanceChurnPeriod_eq_ok {minDelay total churn period : UInt64}
    (h : balanceChurnPeriod minDelay total churn = .ok period) : minDelay ≤ period := by
  obtain ⟨-, -, -, -, hperiod⟩ := balanceChurnPeriod_eq_ok_iff.mp h
  exact UInt64.le_iff_toNat_le.mpr (hperiod ▸ Nat.le_add_right _ _)

/-- From Electra: the epochs of churn of a period, the period less the delay, are few enough.

That many epochs, at `churn` each, total at most `SAFETY_DECAY / 200` of the total balance. -/
theorem churn_le_of_balanceChurnPeriod_eq_ok {minDelay total churn period : UInt64}
    (h : balanceChurnPeriod minDelay total churn = .ok period) :
    200 * ((period.toNat - minDelay.toNat) * churn.toNat) ≤ SAFETY_DECAY.toNat * total.toNat := by
  obtain ⟨-, -, -, -, hperiod⟩ := balanceChurnPeriod_eq_ok_iff.mp h
  have hD : SAFETY_DECAY.toNat = 10 := rfl
  rw [hperiod, Nat.add_sub_cancel_left, hD, ← Nat.mul_assoc, Nat.mul_comm 200, Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _

/-- From Electra: the period keeps a safety margin of `1/3 - SAFETY_DECAY/100` of the balance.

Take a stake `x` and the epochs `n` of churn of the period, the period less the delay.

Assume the total balance is at most `3 x + 2 n k`, with `k` three times the churn.

Then `x` is at least `1/3 - SAFETY_DECAY/100` of the total balance. -/
theorem safetyMargin_of_balanceChurnPeriod_eq_ok {minDelay total churn period : UInt64} {x : Nat}
    (h : balanceChurnPeriod minDelay total churn = .ok period)
    -- Accountable safety gives this bound.
    --
    -- It holds when each set changes by at most `n k` since the checkpoint.
    (bound : total.toNat ≤
      3 * x + 2 * ((period.toNat - minDelay.toNat) * (3 * churn.toNat))) :
    (100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤ 300 * x := by
  have hchurn := churn_le_of_balanceChurnPeriod_eq_ok h
  -- With `SAFETY_DECAY` at 10 the margin is `7/30`, about 23.3%.
  have hD : SAFETY_DECAY.toNat = 10 := rfl
  rw [hD] at hchurn ⊢
  rw [Nat.mul_left_comm (period.toNat - minDelay.toNat)] at bound
  omega

/-- Electra and Fulu: the period is the closed form, for the total active balance and its churn.

It succeeds exactly when both have values and the closed form does. -/
theorem computeWeakSubjectivityPeriodElectra_eq_ok_iff {config : Config}
    {state : BeaconState preset fork} {period : Epoch} :
    computeWeakSubjectivityPeriodElectra config state = .ok period ↔
      ∃ total churn, getTotalActiveBalance state = .ok total ∧
        getBalanceChurnLimit config state = .ok churn ∧
        balanceChurnPeriod config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY total churn = .ok period := by
  unfold computeWeakSubjectivityPeriodElectra
  simp only [bind_ok_iff, mapError_ok_iff]
  exact ⟨fun ⟨a, ha, b, hb, hc⟩ => ⟨a, b, ha, hb, hc⟩, fun ⟨a, b, ha, hb, hc⟩ => ⟨a, ha, b, hb, hc⟩⟩

/-- From PQ, the core entry churn that the weighted churn adds: half the consolidation churn.

That is `get_core_entry_churn_limit` at spec 0ea9ee01d.

Before PQ it is 0. -/
def coreEntryTerm (fork : Base.Fork) (consolidation : Gwei) : Nat :=
  if .pq ≤ fork then consolidation.toNat / 2 else 0

/-- The tail of the weighted churn: from PQ it adds the core entry churn, before PQ nothing. -/
private theorem coreEntryTail_eq_ok_iff {config : Config} {state : BeaconState preset fork}
    {consolidation sum churn : Gwei}
    (hco : getConsolidationChurnLimit config state = .ok consolidation) :
    (if .pq ≤ fork then do
        let coreEntry ←
          (getCoreEntryChurnLimit config state).mapError WeakSubjectivityError.accessor
        (addChecked sum coreEntry).mapError WeakSubjectivityError.arith
      else (pure sum : Except WeakSubjectivityError Gwei)) = .ok churn ↔
      sum.toNat + coreEntryTerm fork consolidation < 2 ^ 64 ∧
        churn.toNat = sum.toNat + coreEntryTerm fork consolidation := by
  have h2 : (2 : UInt64).toNat = 2 := rfl
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte, coreEntryTerm, getCoreEntryChurnLimit, hco, pure, Except.pure,
      bind, Except.bind]
    show (addChecked sum (consolidation / 2)).mapError WeakSubjectivityError.arith = .ok churn ↔ _
    rw [mapError_ok_iff, addChecked_ok_iff, UInt64.toNat_div, h2]
  · simp only [pq, ↓reduceIte, coreEntryTerm, Nat.add_zero, pure, Except.pure, Except.ok.injEq]
    exact ⟨fun same => ⟨same ▸ sum.toNat_lt, by rw [same]⟩,
      fun ⟨_, same⟩ => (UInt64.toNat_inj.mp same).symm⟩

/-- The exit churn that the weighted churn counts.

Before PQ it counts two thirds of it, as EIP-8061 says.

From PQ it counts all of it, as `compute_weak_subjectivity_period` at spec 7d9ddc33e says. -/
def exitTerm (fork : Base.Fork) (exit : Gwei) : Nat :=
  if .pq ≤ fork then exit.toNat else (2 * exit.toNat) / 3

/-- From Gloas: the weighted churn succeeds when its churns do and nothing overflows.

It equals the sum of these terms:

- the exit term (`exitTerm`): two thirds of the exit churn before PQ, all of it from PQ;
- one third of the activation churn;
- the consolidation churn;
- from PQ, the core entry churn, half the consolidation churn (`coreEntryTerm`). -/
theorem gloasWeightedChurn_eq_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    gloasWeightedChurn config state = .ok churn ↔
      ∃ exit activation consolidation,
        getExitChurnLimit config state = .ok exit ∧
        getActivationChurnLimit config state = .ok activation ∧
        getConsolidationChurnLimit config state = .ok consolidation ∧
        (¬ Fork.pq ≤ fork → 2 * exit.toNat < 2 ^ 64) ∧
        exitTerm fork exit + activation.toNat / 3 + consolidation.toNat < 2 ^ 64 ∧
        exitTerm fork exit + activation.toNat / 3 + consolidation.toNat +
          coreEntryTerm fork consolidation < 2 ^ 64 ∧
        churn.toNat = exitTerm fork exit + activation.toNat / 3 + consolidation.toNat +
          coreEntryTerm fork consolidation := by
  unfold gloasWeightedChurn
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  by_cases pq : Fork.pq ≤ fork
  · -- From PQ the exit churn counts in full, and the tail adds `get_core_entry_churn_limit`.
    have hcoreOf : ∀ {cons : Gwei}, getConsolidationChurnLimit config state = .ok cons →
        getCoreEntryChurnLimit config state = .ok (cons / 2) := by
      intro cons hco
      simp [getCoreEntryChurnLimit, hco, bind, Except.bind, pure, Except.pure]
    have hexit : ∀ exit : Gwei, exitTerm fork exit = exit.toNat := by simp [exitTerm, pq]
    have hcore : ∀ cons : Gwei, coreEntryTerm fork cons = cons.toNat / 2 := by
      simp [coreEntryTerm, pq]
    constructor
    · intro h
      simp only [pq, ↓reduceIte, bind_ok_iff, mapError_ok_iff, addChecked_ok_iff,
        UInt64.toNat_div, h3, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨exit, hex, act, hac, cons, hco, _, rfl, sum, ⟨-, hs⟩, total, ⟨hfin, htotal⟩, k, hk,
        hkfin, hch⟩ := h
      obtain rfl := Except.ok.inj ((hcoreOf hco).symm.trans hk)
      rw [UInt64.toNat_div, h2] at hkfin hch
      refine ⟨exit, act, cons, hex, hac, hco, fun notPq => absurd pq notPq, ?_, ?_, ?_⟩ <;>
        simp only [hexit, hcore] <;> omega
    · rintro ⟨exit, act, cons, hex, hac, hco, -, hfin, hcoreFin, hch⟩
      simp only [hexit, hcore] at hfin hcoreFin hch
      simp only [pq, ↓reduceIte, bind_ok_iff, mapError_ok_iff, addChecked_ok_iff,
        UInt64.toNat_div, h3, pure, Except.pure, Except.ok.injEq]
      obtain ⟨sum, hs⟩ := exists_toNat_eq (n := exit.toNat + act.toNat / 3) (by omega)
      obtain ⟨total, htotal⟩ := exists_toNat_eq hfin
      refine ⟨exit, hex, act, hac, cons, hco, exit, rfl, sum, ⟨by omega, hs⟩, total,
        ⟨by omega, by omega⟩, cons / 2, hcoreOf hco, ?_, ?_⟩ <;> rw [UInt64.toNat_div, h2] <;>
        omega
  · -- Before PQ the exit churn counts two thirds, and the tail adds nothing.
    have hexit : ∀ exit : Gwei, exitTerm fork exit = (2 * exit.toNat) / 3 := by
      simp [exitTerm, pq]
    have hcore : ∀ cons : Gwei, coreEntryTerm fork cons = 0 := by simp [coreEntryTerm, pq]
    constructor
    · intro h
      simp only [pq, ↓reduceIte, bind_ok_iff, mapError_ok_iff, mulChecked_ok_iff,
        addChecked_ok_iff, h2, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨exit, hex, act, hac, cons, hco, twoExit, ⟨h₂, hte⟩, _, rfl, sum, ⟨-, hs⟩, total,
        ⟨hfin, htotal⟩, rfl⟩ := h
      simp only [UInt64.toNat_div, hte, h3] at hs
      refine ⟨exit, act, cons, hex, hac, hco, fun _ => h₂, ?_, ?_, ?_⟩ <;>
        simp only [hexit, hcore] <;> omega
    · rintro ⟨exit, act, cons, hex, hac, hco, h₂, hfin, -, hch⟩
      have h₂ := h₂ pq
      simp only [hexit, hcore] at hfin hch
      simp only [pq, ↓reduceIte, bind_ok_iff, mapError_ok_iff, mulChecked_ok_iff,
        addChecked_ok_iff, h2, pure, Except.pure, Except.ok.injEq]
      obtain ⟨twoExit, hte⟩ := exists_toNat_eq h₂
      obtain ⟨sum, hs⟩ := exists_toNat_eq (n := (2 * exit.toNat) / 3 + act.toNat / 3) (by omega)
      obtain ⟨total, htotal⟩ := exists_toNat_eq hfin
      refine ⟨exit, hex, act, hac, cons, hco, twoExit, ⟨h₂, hte⟩, twoExit / 3, rfl, sum,
        ⟨?_, ?_⟩, total, ⟨?_, ?_⟩, UInt64.toNat_inj.mp (by omega)⟩
      all_goals simp only [UInt64.toNat_div, hte, h3, hs, htotal]
      all_goals omega

/-- Ring spec `613c2731b`, `compute_weak_subjectivity_period`: PQ uses the core balance.
Earlier forks use the total active balance. -/
def wsBalance (state : BeaconState preset fork) :=
  if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state

/-- From Gloas: the period is the closed form, for the fork's balance and weighted churn.

It succeeds exactly when both have values and the closed form does. -/
theorem computeWeakSubjectivityPeriodGloas_eq_ok_iff {config : Config}
    {state : BeaconState preset fork} {period : Epoch} :
    computeWeakSubjectivityPeriodGloas config state = .ok period ↔
      ∃ total churn, wsBalance state = .ok total ∧
        gloasWeightedChurn config state = .ok churn ∧
        balanceChurnPeriod config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY total churn = .ok period := by
  unfold computeWeakSubjectivityPeriodGloas wsBalance
  simp only [bind_ok_iff, mapError_ok_iff]
  exact ⟨fun ⟨a, ha, b, hb, hc⟩ => ⟨a, b, ha, hb, hc⟩, fun ⟨a, b, ha, hb, hc⟩ => ⟨a, ha, b, hb, hc⟩⟩

/-- From Electra: the period is the balance churn period of the total active balance.

Its churn is the weighted churn from Gloas, and the balance churn in Electra and Fulu. -/
theorem balanceChurnPeriod_of_computeWeakSubjectivityPeriod_eq_ok {config : Config}
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {period churn : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config state = .ok period)
    (churnOk : if .glamsterdam ≤ fork then gloasWeightedChurn config state = .ok churn
      else getBalanceChurnLimit config state = .ok churn) :
    ∃ total, wsBalance state = .ok total ∧
      balanceChurnPeriod config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY total churn = .ok period := by
  unfold computeWeakSubjectivityPeriod at periodOk
  -- The split also discharges the Phase 0 branch with `electra`.
  split at periodOk <;> rename_i gloas <;> simp only [gloas, ↓reduceIte] at churnOk
  · obtain ⟨total, churn', totalOk, churnOk', periodOk⟩ :=
      computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp periodOk
    rw [churnOk, Except.ok.injEq] at churnOk'
    exact ⟨total, totalOk, churnOk' ▸ periodOk⟩
  · obtain ⟨total, churn', totalOk, churnOk', periodOk⟩ :=
      computeWeakSubjectivityPeriodElectra_eq_ok_iff.mp periodOk
    rw [churnOk, Except.ok.injEq] at churnOk'
    have noPq : ¬ .pq ≤ fork := fun h => gloas (Nat.le_trans (by decide) h)
    exact ⟨total, by simpa [wsBalance, noPq] using totalOk, churnOk' ▸ periodOk⟩

/-- Phase 0: computed epochs are one of the two expressions of the rule, on natural numbers.

With large average balances, they are the churn bound.

With small ones, they are the top-up bound for small balances. -/
theorem phase0PeriodEpochs_eq_ok {N t T delta Delta epochs : UInt64}
    (h : phase0PeriodEpochs N t T delta Delta = .ok epochs) :
    if 230 * T.toNat < 320 * t.toNat then
      epochs.toNat = N.toNat * (320 * t.toNat - 230 * T.toNat) /
        (600 * delta.toNat * (2 * t.toNat + T.toNat))
    else epochs.toNat = 30 * N.toNat * t.toNat / (200 * Delta.toNat * (T.toNat - t.toNat)) := by
  have hD : SAFETY_DECAY = 10 := rfl
  unfold phase0PeriodEpochs at h
  simp only [hD, bind_ok_iff, mulChecked_ok_iff] at h
  have h230 : (200 + 3 * 10 : UInt64).toNat = 230 := rfl
  have h320 : (200 + 12 * 10 : UInt64).toNat = 320 := rfl
  obtain ⟨low, ⟨-, hlow⟩, high, ⟨-, hhigh⟩, h⟩ := h
  rw [h230] at hlow
  rw [h320] at hhigh
  split at h
  · -- The churn branch for large balances.
    rename_i hgt
    have hlt : 230 * T.toNat < 320 * t.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp hgt
      omega
    simp only [hlt, ↓reduceIte]
    simp only [bind_ok_iff, mulChecked_ok_iff, addChecked_ok_iff,
      divChecked_ok_iff, UInt64.toNat_ofNat] at h
    obtain ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, c, ⟨-, hc⟩, d, ⟨-, hd⟩, e, ⟨-, he⟩, -, hf⟩ := h
    have hsub : (high - low).toNat = high.toNat - low.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hgt)
    rw [hsub, hhigh, hlow] at he
    rw [hf, he, hd, ha, hc, hb]
    -- The two forms differ only in the order of their factors.
    have hchurn : t.toNat * 320 - T.toNat * 230 = 320 * t.toNat - 230 * T.toNat := by omega
    rw [hchurn]
  · -- The top-up branch for small balances.
    rename_i hle
    have hnot : ¬ 230 * T.toNat < 320 * t.toNat := by
      have := UInt64.not_lt.mp hle
      have := UInt64.le_iff_toNat_le.mp this
      omega
    simp only [hnot, ↓reduceIte]
    simp only [bind_ok_iff, mulChecked_ok_iff, subChecked_ok_iff, divChecked_ok_iff,
      UInt64.toNat_ofNat] at h
    obtain ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, c, ⟨-, hc⟩, d, ⟨-, hd⟩, e, ⟨-, he⟩, f, ⟨-, hf⟩, -, hg⟩ := h
    rw [hg, hc, hb, ha, hf, hd, he]
    have hfactor : 3 % 2 ^ 64 * N.toNat * (10 % 2 ^ 64) = 30 * N.toNat := by
      simp only [Nat.reducePow, Nat.reduceMod]
      omega
    rw [hfactor]

/-- Phase 0: the epochs are at most the longer of two bounds that grow with the validators.

The first is `160 N / (600 delta)`, the churn of validators with the balance term dropped.

The second is `230 N / (600 Delta)`, which bounds the top-ups for small balances.

There is no condition beyond success of the computation. -/
theorem phase0PeriodEpochs_le {N t T delta Delta epochs : UInt64}
    (h : phase0PeriodEpochs N t T delta Delta = .ok epochs) :
    epochs.toNat ≤ max (160 * N.toNat / (600 * delta.toNat))
      (230 * N.toNat / (600 * Delta.toNat)) := by
  have closed := phase0PeriodEpochs_eq_ok h
  generalize N.toNat = n at *
  generalize t.toNat = t' at *
  generalize T.toNat = T' at *
  generalize delta.toNat = d at *
  generalize Delta.toNat = D at *
  split at closed
  · -- Large balances: the churn term is at most `160 n / (600 d)`.
    rename_i hlt
    rw [closed]
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    by_cases hz : 600 * d * (2 * t' + T') = 0
    · rw [hz, Nat.div_zero]
      exact Nat.zero_le _
    · have hd : 0 < 600 * d := Nat.pos_of_ne_zero fun zero => hz (by rw [zero, Nat.zero_mul])
      have hw : 0 < 2 * t' + T' := Nat.pos_of_ne_zero fun zero => hz (by rw [zero, Nat.mul_zero])
      apply (Nat.le_div_iff_mul_le hd).mpr
      have hq := Nat.div_mul_le_self (n * (320 * t' - 230 * T')) (600 * d * (2 * t' + T'))
      generalize n * (320 * t' - 230 * T') / (600 * d * (2 * t' + T')) = x at hq ⊢
      refine Nat.le_of_mul_le_mul_right (c := 2 * t' + T') ?_ hw
      calc x * (600 * d) * (2 * t' + T') = x * (600 * d * (2 * t' + T')) := by ac_rfl
        _ ≤ n * (320 * t' - 230 * T') := hq
        _ ≤ n * (160 * (2 * t' + T')) := Nat.mul_le_mul_left n (by omega)
        _ = 160 * n * (2 * t' + T') := by ac_rfl
  · -- Small balances: the top-up term for small balances.
    rename_i hle
    rw [closed]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    by_cases hz : 200 * D * (T' - t') = 0
    · rw [hz, Nat.div_zero]
      exact Nat.zero_le _
    · have hD : 0 < 600 * D := by
        refine Nat.pos_of_ne_zero fun zero => hz ?_
        have : D = 0 := by omega
        rw [this]
        simp
      have hs : 0 < T' - t' := Nat.pos_of_ne_zero fun zero => hz (by rw [zero, Nat.mul_zero])
      apply (Nat.le_div_iff_mul_le hD).mpr
      have hq := Nat.div_mul_le_self (30 * n * t') (200 * D * (T' - t'))
      generalize 30 * n * t' / (200 * D * (T' - t')) = x at hq ⊢
      refine Nat.le_of_mul_le_mul_right (c := T' - t') ?_ hs
      have hbal : 90 * t' ≤ 230 * (T' - t') := by omega
      have hthree : x * (600 * D) * (T' - t') = 3 * (x * (200 * D * (T' - t'))) := by
        rw [show 600 * D = 3 * (200 * D) by omega]
        ac_rfl
      calc x * (600 * D) * (T' - t') = 3 * (x * (200 * D * (T' - t'))) := hthree
        _ ≤ 3 * (30 * n * t') := Nat.mul_le_mul_left 3 hq
        _ = n * (90 * t') := by ac_rfl
        _ ≤ n * (230 * (T' - t')) := Nat.mul_le_mul_left n hbal
        _ = 230 * n * (T' - t') := by ac_rfl

/-- Phase 0: the steps of a period that succeeds.

The count `N` of active validators comes from the checked read.

It is the length of the active indices, which fits 64 bits. -/
theorem computeWeakSubjectivityPeriodPhase0_steps {config : Config}
    {state : BeaconState preset fork} {period : Epoch}
    (h : computeWeakSubjectivityPeriodPhase0 config state = .ok period) :
    ∃ N total average delta Delta epochs,
      N.toNat = (getActiveValidatorIndices state (getCurrentEpoch state)).length ∧
      (getActiveValidatorIndices state (getCurrentEpoch state)).length.toUInt64 = N ∧
      getTotalActiveBalance state = .ok total ∧ divChecked total N = .ok average ∧
      getValidatorChurnLimit config state = .ok delta ∧
      mulChecked preset.MAX_DEPOSITS preset.SLOTS_PER_EPOCH = .ok Delta ∧
      phase0PeriodEpochs N (average / ETH_TO_GWEI) (preset.MAX_EFFECTIVE_BALANCE / ETH_TO_GWEI)
        delta Delta = .ok epochs ∧
      addChecked config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY epochs = .ok period := by
  unfold computeWeakSubjectivityPeriodPhase0 at h
  simp only [bind_ok_iff, mapError_ok_iff] at h
  obtain ⟨indices, indicesOk, N, NOk, total, totalOk, average, averageOk, delta, deltaOk, Delta,
    DeltaOk, epochs, epochsOk, periodOk⟩ := h
  obtain rfl := getActiveValidatorIndicesChecked_ok indicesOk
  obtain ⟨fits, value⟩ := ofNatChecked_ok_iff.mp NOk
  refine ⟨N, total, average, delta, Delta, epochs, value, ?_, totalOk, averageOk, deltaOk,
    DeltaOk, epochsOk, periodOk⟩
  apply UInt64.toNat_inj.mp
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits, value]

/-- Phase 0: a period that succeeds reads a churn limit of validators that succeeds. -/
theorem getValidatorChurnLimit_of_computeWeakSubjectivityPeriodPhase0 {config : Config}
    {state : BeaconState preset fork} {period : Epoch}
    (h : computeWeakSubjectivityPeriodPhase0 config state = .ok period) :
    ∃ delta, getValidatorChurnLimit config state = .ok delta := by
  obtain ⟨_, _, _, delta, _, _, -, -, -, -, deltaOk, -⟩ :=
    computeWeakSubjectivityPeriodPhase0_steps h
  exact ⟨delta, deltaOk⟩

/-- Phase 0: the period is at most the withdrawal delay plus the longer of two bounds.

The first is `160 N / (600 delta)` and the second is `230 N / (600 Delta)`.

Here `N` is the number of active validators.

The churn of validators in one epoch is `delta`, and `Delta` is the deposits that fit in one epoch.

The bound needs no condition beyond success of the computation, which computes `delta`. -/
theorem computeWeakSubjectivityPeriodPhase0_le {config : Config}
    {state : BeaconState preset fork} {period : Epoch} {delta : UInt64}
    (h : computeWeakSubjectivityPeriodPhase0 config state = .ok period)
    (deltaOk : getValidatorChurnLimit config state = .ok delta) :
    period.toNat ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
      max (160 * (getActiveValidatorIndices state (getCurrentEpoch state)).length.toUInt64.toNat /
          (600 * delta.toNat))
        (230 * (getActiveValidatorIndices state (getCurrentEpoch state)).length.toUInt64.toNat /
          (600 * (preset.MAX_DEPOSITS.toNat * preset.SLOTS_PER_EPOCH.toNat))) := by
  obtain ⟨N, _, _, delta', Delta, epochs, -, hN, -, -, deltaOk', hDelta, hepochs, hadd⟩ :=
    computeWeakSubjectivityPeriodPhase0_steps h
  rw [deltaOk, Except.ok.injEq] at deltaOk'
  subst deltaOk' hN
  have hsum := (addChecked_ok_iff.mp hadd).2
  have hbound := phase0PeriodEpochs_le hepochs
  rw [hsum, (mulChecked_ok_iff.mp hDelta).2] at *
  exact Nat.add_le_add_left hbound _

/-- Phase 0: with large balances, the rule's epochs for the churn of validators are few enough.

Take `N` validators of average balance `t` and largest balance `T`, in ether, with `t ≤ T`.

Take the rule's epochs for a churn of `delta` validators, with large balances: `230 T < 320 t`.

That many epochs, at `delta` validators of `T` ether each, move at most `N t / 20` ether. -/
private theorem churnEpochs_le {N t T delta : Nat} (largeBalances : 230 * T < 320 * t)
    (averageLe : t ≤ T) :
    20 * (N * (320 * t - 230 * T) / (600 * delta * (2 * t + T)) * delta * T) ≤ N * t := by
  -- With `t ≤ T`, `T (320 t - 230 T) ≤ 30 t (2 t + T)`: write `T = t + s`.
  have key : T * (320 * t - 230 * T) ≤ 30 * t * (2 * t + T) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le averageLe
    have expand :
        (t + s) * (320 * t) ≤ 30 * t * (2 * t + (t + s)) + (t + s) * (230 * (t + s)) := by
      grind
    rw [Nat.mul_sub]
    omega
  have quotient := Nat.div_mul_le_self (N * (320 * t - 230 * T)) (600 * delta * (2 * t + T))
  generalize N * (320 * t - 230 * T) / (600 * delta * (2 * t + T)) = q at quotient ⊢
  -- Both sides times `30 (2 t + T)`, which is positive since `t` is.
  refine Nat.le_of_mul_le_mul_right (c := 30 * (2 * t + T)) ?_ (by omega)
  calc 20 * (q * delta * T) * (30 * (2 * t + T))
      = T * (q * (20 * 30 * delta * (2 * t + T))) := by ac_rfl
    _ = T * (q * (600 * delta * (2 * t + T))) := rfl
    _ ≤ T * (N * (320 * t - 230 * T)) := Nat.mul_le_mul_left T quotient
    _ = N * (T * (320 * t - 230 * T)) := by ac_rfl
    _ ≤ N * (30 * t * (2 * t + T)) := Nat.mul_le_mul_left N key
    _ = N * t * (30 * (2 * t + T)) := by ac_rfl

/-- Phase 0: with large balances, the epochs of the rule are few enough.

Take `N` validators of average balance `t` and largest balance `T`, in ether, with `t ≤ T`.

The ether moved counts `delta` validators of `T` ether in each epoch.

Then the epochs of the rule move at most `N t / 20` ether.

That is `SAFETY_DECAY / 200` of the balance, with `SAFETY_DECAY` at 10. -/
theorem churn_le_of_phase0PeriodEpochs_eq_ok {N t T delta Delta epochs : UInt64}
    (h : phase0PeriodEpochs N t T delta Delta = .ok epochs)
    (largeBalances : 230 * T.toNat < 320 * t.toNat) (averageLe : t.toNat ≤ T.toNat) :
    20 * (epochs.toNat * delta.toNat * T.toNat) ≤ N.toNat * t.toNat := by
  -- With large balances the rule takes its epochs for churn.
  have closed := phase0PeriodEpochs_eq_ok h
  simp only [largeBalances, ↓reduceIte] at closed
  rw [closed]
  exact churnEpochs_le largeBalances averageLe

/-- Before Electra, with large balances, the epochs of churn move at most a twentieth of the total.

Each epoch of churn moves `delta` validators of the largest effective balance.

That balance is a whole number of ether, and no average balance exceeds it. -/
theorem churn_le_of_computeWeakSubjectivityPeriod_lt_electra {config : Config}
    {state : BeaconState preset fork} (before : fork < .pectra) {period total delta : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config state = .ok period)
    (totalOk : getTotalActiveBalance state = .ok total)
    (deltaOk : getValidatorChurnLimit config state = .ok delta)
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The total is at most the largest effective balance for each active validator.
    (totalLe : total.toNat ≤
      (getActiveValidatorIndices state (getCurrentEpoch state)).length *
        preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- Large balances, where the rule takes its epochs for churn: `230 T < 320 t`, in ether.
    (largeBalances : 230 * (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat) <
      320 * (total.toNat / (getActiveValidatorIndices state (getCurrentEpoch state)).length /
        ETH_TO_GWEI.toNat)) :
    20 * ((period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * delta.toNat *
      preset.MAX_EFFECTIVE_BALANCE.toNat) ≤ total.toNat := by
  -- Before Electra the period is the Phase 0 rule.
  have notElectra : ¬ Base.Fork.pectra ≤ fork := Nat.not_le_of_lt before
  have notGloas : ¬ Base.Fork.glamsterdam ≤ fork :=
    Nat.not_le_of_lt (Nat.lt_trans before (by decide))
  have within : state.RegistryWithinLimit :=
    state.validators.bound (Nat.lt_trans before (by decide))
  simp only [computeWeakSubjectivityPeriod, notGloas, notElectra, ↓reduceIte] at periodOk
  obtain ⟨count, total', average, delta', _, epochs, countNat, -, totalOk', averageOk, deltaOk',
    -, epochsOk, periodOk⟩ := computeWeakSubjectivityPeriodPhase0_steps periodOk
  rw [totalOk, Except.ok.injEq] at totalOk'
  rw [deltaOk, Except.ok.injEq] at deltaOk'
  subst totalOk' deltaOk'
  -- The arguments of the rule, read as natural numbers.
  generalize countEq : (getActiveValidatorIndices state (getCurrentEpoch state)).length = N
    at totalLe largeBalances countNat
  have hNat : count.toNat = N := countNat
  obtain ⟨-, hAverage⟩ := divChecked_ok_iff.mp averageOk
  have ht : (average / ETH_TO_GWEI).toNat = total.toNat / N / ETH_TO_GWEI.toNat := by
    rw [UInt64.toNat_div, hAverage, hNat]
  have hT : (preset.MAX_EFFECTIVE_BALANCE / ETH_TO_GWEI).toNat =
      preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat := UInt64.toNat_div _ _
  have hEpochs :
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = epochs.toNat := by
    rw [(addChecked_ok_iff.mp periodOk).2]
    omega
  -- The average balance is at most the largest one.
  have average : total.toNat / N / ETH_TO_GWEI.toNat ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat :=
    Nat.div_le_div_right (Nat.div_le_of_le_mul totalLe)
  have fit := churn_le_of_phase0PeriodEpochs_eq_ok epochsOk
  rw [hNat, ht, hT] at fit
  have fit := fit largeBalances average
  -- The rule's average gives `N t` ether of stake at most.
  have averageStake : N * (total.toNat / N / ETH_TO_GWEI.toNat) * ETH_TO_GWEI.toNat ≤
      total.toNat := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left N (Nat.div_mul_le_self _ _)) (Nat.mul_div_le _ _)
  have whole : preset.MAX_EFFECTIVE_BALANCE.toNat =
      preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat * ETH_TO_GWEI.toNat :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero wholeEther)).symm
  rw [hEpochs, whole]
  calc 20 * (epochs.toNat * delta.toNat *
        (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat * ETH_TO_GWEI.toNat))
      = 20 * (epochs.toNat * delta.toNat *
          (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat)) *
        ETH_TO_GWEI.toNat := by ac_rfl
    _ ≤ N * (total.toNat / N / ETH_TO_GWEI.toNat) * ETH_TO_GWEI.toNat :=
      Nat.mul_le_mul_right _ fit
    _ ≤ total.toNat := averageStake

/-! ## The withdrawal delay is a lower bound -/

/-- At every fork, a period is at least the delay before a validator can withdraw. -/
theorem min_le_computeWeakSubjectivityPeriod {config : Config}
    {state : BeaconState preset fork} {period : Epoch}
    (h : computeWeakSubjectivityPeriod config state = .ok period) :
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ period := by
  unfold computeWeakSubjectivityPeriod at h
  split at h
  · obtain ⟨_, _, -, -, hperiod⟩ := computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp h
    exact le_of_balanceChurnPeriod_eq_ok hperiod
  split at h
  · obtain ⟨_, _, -, -, hperiod⟩ := computeWeakSubjectivityPeriodElectra_eq_ok_iff.mp h
    exact le_of_balanceChurnPeriod_eq_ok hperiod
  -- Phase 0 adds its epochs to the delay last.
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hadd⟩ :=
    computeWeakSubjectivityPeriodPhase0_steps h
  have hsum := (addChecked_ok_iff.mp hadd).2
  exact UInt64.le_iff_toNat_le.mpr (hsum ▸ Nat.le_add_right _ _)

/-! ## An upper bound from Electra -/

/-- An amount rounded down to whole increments is more than the amount less one increment.

It is at least any whole number of increments up to the amount. -/
theorem roundToIncrement_bounds {amount floor increment : Nat} (hincrement : 0 < increment)
    (hfloor : floor % increment = 0) (hle : floor ≤ amount) :
    floor ≤ amount - amount % increment ∧ amount < amount - amount % increment + increment := by
  have hmod := Nat.mod_lt amount hincrement
  have hsplit := Nat.div_add_mod amount increment
  have hfloorSplit := Nat.div_add_mod floor increment
  rw [hfloor, Nat.add_zero] at hfloorSplit
  -- Whole increments up to the amount are at most the whole increments of the amount.
  have hcount : floor / increment ≤ amount / increment := Nat.div_le_div_right hle
  have hwhole : increment * (floor / increment) ≤ increment * (amount / increment) :=
    Nat.mul_le_mul_left _ hcount
  omega

/-- In Electra and Fulu: the period is at most a bound that depends only on the parameters.

The epochs that the churn needs are at most `10 Q (m + i) / (200 m)`.

Here `Q` is the churn quotient, `m` the minimum churn and `i` the increment.

The minimum must be a positive whole number of increments, and the quotient positive. -/
theorem computeWeakSubjectivityPeriodElectra_le {config : Config}
    {state : BeaconState preset fork} {period : Epoch}
    (hminimum : 0 < config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat)
    (hwhole : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (hquotient : 0 < config.CHURN_LIMIT_QUOTIENT.toNat)
    (h : computeWeakSubjectivityPeriodElectra config state = .ok period) :
    period.toNat ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
      10 * config.CHURN_LIMIT_QUOTIENT.toNat *
          (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
        (200 * config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat) := by
  obtain ⟨total, churn, htotal, hchurn, hperiod⟩ :=
    computeWeakSubjectivityPeriodElectra_eq_ok_iff.mp h
  obtain ⟨-, -, hpos, -, hvalue⟩ := balanceChurnPeriod_eq_ok_iff.mp hperiod
  -- The churn is the rounded maximum of the minimum and the share of the total.
  obtain ⟨_, htotal', -, hchurn⟩ := getBalanceChurnLimit_ok_iff.mp hchurn
  cases htotal.symm.trans htotal'
  subst hchurn
  generalize hQ : config.CHURN_LIMIT_QUOTIENT.toNat = Q at *
  generalize hm : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = m at *
  generalize hi : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = i at *
  generalize ht : total.toNat = t at *
  -- A zero increment would make the minimum churn zero, since `m % 0 = m`.
  have hincrement : 0 < i := Nat.pos_of_ne_zero fun zero => by
    rw [zero, Nat.mod_zero] at hwhole
    omega
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div, hQ, hm, hi, ht] at hvalue hpos
  rw [hvalue]
  refine Nat.add_le_add_left ?_ _
  generalize hx : max m (t / Q) = x at hvalue hpos
  -- The churn is at least its minimum.
  --
  -- It is also at least the total over the quotient, less one increment.
  obtain ⟨hlow, hhigh⟩ := roundToIncrement_bounds hincrement hwhole (hx ▸ Nat.le_max_left m (t / Q))
  generalize hc : x - x % i = c at hlow hhigh hpos
  -- The total is less than the quotient times one more than its share, so less than `Q (c + i)`.
  have hshare : t / Q < c + i := Nat.lt_of_le_of_lt (hx ▸ Nat.le_max_right m (t / Q)) hhigh
  have htotalLt : t < Q * (c + i) := by
    have := Nat.lt_mul_div_succ t hquotient
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left Q hshare)
  -- Write `q` for the epochs; then `q (200 c) ≤ 10 t < 10 Q (c + i)`.
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  generalize hq : 10 * t / (200 * c) = q
  have hqc : q * (200 * c) ≤ 10 * t := hq ▸ Nat.div_mul_le_self _ _
  -- Since `m ≤ c`, the ratio `(c + i) / c` is at most `(m + i) / m`.
  have hcross : (c + i) * m ≤ (m + i) * c := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm c m]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left i hlow) _
  have hstep : q * (200 * m) * c ≤ 10 * Q * (m + i) * c := by
    calc q * (200 * m) * c = q * (200 * c) * m := by ac_rfl
      _ ≤ 10 * t * m := Nat.mul_le_mul_right m hqc
      _ ≤ 10 * (Q * (c + i)) * m :=
        Nat.mul_le_mul_right m (Nat.mul_le_mul_left 10 (Nat.le_of_lt htotalLt))
      _ = 10 * Q * ((c + i) * m) := by ac_rfl
      _ ≤ 10 * Q * ((m + i) * c) := Nat.mul_le_mul_left _ hcross
      _ = 10 * Q * (m + i) * c := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hstep hpos

/-- In Electra and Fulu, at the mainnet parameters, the period is at most 3558 epochs. -/
theorem computeWeakSubjectivityPeriodElectra_le_mainnet
    {state : BeaconState Preset.mainnet fork} {period : Epoch}
    (h : computeWeakSubjectivityPeriodElectra Config.mainnet state = .ok period) :
    period.toNat ≤ 3558 :=
  Nat.le_trans (computeWeakSubjectivityPeriodElectra_le (by decide) (by decide) (by decide) h)
    (by decide)

/-- The PQ core is a subset of the core and orbit that set the churn limits. -/
theorem wsBalance_le_active {state : BeaconState preset fork} {total active : Gwei}
    (read : wsBalance state = .ok total) (allOk : getTotalActiveBalance state = .ok active) :
    total.toNat ≤ active.toNat := by
  by_cases pq : .pq ≤ fork
  · simp only [wsBalance, pq, ↓reduceDIte, getTotalCoreBalance, bind_ok_iff] at read
    obtain ⟨attesters, held, coreOk⟩ := read
    have membersOk := getTotalActiveBalance_ok allOk
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, held] at membersOk
    rw [(getTotalBalance_ok_iff_stake.mp coreOk).2.2, (getTotalBalance_ok_iff_stake.mp membersOk).2.2]
    apply max_le_max_left _ (Models.stake_mono ?_)
    intro index member
    simpa [AttestingSet.members, List.mem_mergeSort] using
      (Or.inl (List.mem_toFinset.mp member) : index ∈ attesters.core.data.toList ∨ index ∈ attesters.orbit.data.toList)
  · have same : getTotalActiveBalance state = .ok total := by simpa [wsBalance, pq] using read
    obtain rfl := Except.ok.inj (same.symm.trans allOk)
    exact Nat.le_refl _

/-- From Gloas: the three churns follow from the total active balance, and bound it above.

Let `Qe` and `Qc` be the quotients, `m` the minimum, `M` the cap and `i` the increment.

When `m` is a multiple of `i`, the exit churn `e` is at least `m` and activations take `min M e`.

Rounding loses less than `i` in each share, so `(2 Qc + 3 Qe) t < Qe Qc (2 e + 3 c + 5 i)`.

The churn is at least the three shares; from PQ it also counts the core entry churn. -/
private theorem gloasWeightedChurn_bounds {config : Config} {state : BeaconState preset fork}
    {total churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (hincrement : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (hwhole : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (hexitQ : 0 < config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)
    (hconsQ : 0 < config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)
    (htotal : wsBalance state = .ok total)
    (hchurn : gloasWeightedChurn config state = .ok churn) :
    ∃ e c : Nat,
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ e ∧
      total.toNat < config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat *
        (e + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      (2 * config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat +
          3 * config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) * total.toNat <
        config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat *
          config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat *
          (2 * e + 3 * c + 5 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      (2 * e) / 3 + min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat e / 3 + c ≤
        churn.toNat := by
  obtain ⟨exit, act, cons, hex, hac, hco, -, -, -, hch⟩ := gloasWeightedChurn_eq_ok_iff.mp hchurn
  -- From PQ the exit churn counts in full and the core entry churn adds, so both only raise it.
  replace hch : (2 * exit.toNat) / 3 + act.toNat / 3 + cons.toNat ≤ churn.toNat := by
    have exitLe : (2 * exit.toNat) / 3 ≤ exitTerm fork exit := by
      unfold exitTerm
      split <;> omega
    rw [hch]
    omega
  simp only [getActivationChurnLimit, hex, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hac
  obtain ⟨activeTotal, htotalExit, -, hex⟩ := getExitChurnLimit_ok_iff.mp hex
  have coreLe := wsBalance_le_active htotal htotalExit
  have hconsQ' : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0 := fun zero => by
    simp [zero] at hconsQ
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, htotalExit, liftArith, divChecked,
    hconsQ', Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hco
  subst hac hex hco
  generalize hQe : config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat = Qe at *
  generalize hQc : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = Qc at *
  generalize hm : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = m at *
  generalize hM : config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = M at *
  generalize hi : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = i at *
  generalize ht : activeTotal.toNat = t at coreLe
  rw [UInt64.toNat_min, toNat_roundToIncrement, toNat_roundToIncrement, UInt64.toNat_max,
    UInt64.toNat_div, UInt64.toNat_div, hQe, hQc, hm, hM, hi, ht] at hch
  generalize hx : max m (t / Qe) = x at hch
  obtain ⟨hem, hexHi⟩ :=
    roundToIncrement_bounds hincrement hwhole (hx ▸ Nat.le_max_left m (t / Qe))
  obtain ⟨-, hcoHi⟩ := roundToIncrement_bounds hincrement (Nat.zero_mod i) (Nat.zero_le (t / Qc))
  generalize he : x - x % i = e at hem hexHi hch
  generalize hc : t / Qc - (t / Qc) % i = c at hcoHi hch
  have hexShare : t / Qe < e + i := Nat.lt_of_le_of_lt (hx ▸ Nat.le_max_right m (t / Qe)) hexHi
  have htQe : t < Qe * (e + i) :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ t hexitQ) (Nat.mul_le_mul_left Qe hexShare)
  have htQc : t < Qc * (c + i) :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ t hconsQ) (Nat.mul_le_mul_left Qc hcoHi)
  refine ⟨e, c, hem, coreLe.trans_lt htQe, (Nat.mul_le_mul_left _ coreLe).trans_lt ?_, hch⟩
  have hleft : 2 * Qc * t < 2 * Qe * Qc * (e + i) := by
    calc 2 * Qc * t = 2 * Qc * t := rfl
      _ < 2 * Qc * (Qe * (e + i)) := Nat.mul_lt_mul_of_pos_left htQe (by omega)
      _ = 2 * Qe * Qc * (e + i) := by ac_rfl
  have hright : 3 * Qe * t < 3 * Qe * Qc * (c + i) := by
    calc 3 * Qe * t < 3 * Qe * (Qc * (c + i)) := Nat.mul_lt_mul_of_pos_left htQc (by omega)
      _ = 3 * Qe * Qc * (c + i) := by ac_rfl
  calc (2 * Qc + 3 * Qe) * t = 2 * Qc * t + 3 * Qe * t := Nat.add_mul _ _ _
    _ < 2 * Qe * Qc * (e + i) + 3 * Qe * Qc * (c + i) := Nat.add_lt_add hleft hright
    _ = Qe * Qc * (2 * e + 3 * c + 5 * i) := by
      have : 2 * (e + i) + 3 * (c + i) = 2 * e + 3 * c + 5 * i := by omega
      calc 2 * Qe * Qc * (e + i) + 3 * Qe * Qc * (c + i)
          = Qe * Qc * (2 * (e + i)) + Qe * Qc * (3 * (c + i)) := by ac_rfl
        _ = Qe * Qc * (2 * (e + i) + 3 * (c + i)) := (Nat.mul_add _ _ _).symm
        _ = Qe * Qc * (2 * e + 3 * c + 5 * i) := by rw [this]

/-- From Gloas: the period is at most a bound that depends only on the parameters.

Here `Qe` and `Qc` are the quotients, `m` the minimum, `M` the activation cap and `i` the increment.

The activations must cover the rounding: `5 i + 2 ≤ 3 (min M m / 3)`.

The epochs that the churn needs are then at most `30 Qe Qc / (200 (2 Qc + 3 Qe))`. -/
theorem computeWeakSubjectivityPeriodGloas_le {config : Config}
    {state : BeaconState preset fork} {period : Epoch} (gloas : .glamsterdam ≤ fork)
    (hwhole : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (hexitQ : 0 < config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)
    (hconsQ : 0 < config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)
    (hactFloor : 5 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 2 ≤
      3 * (min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
        config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat / 3))
    (h : computeWeakSubjectivityPeriodGloas config state = .ok period) :
    period.toNat ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
      30 * config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat *
          config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat /
        (200 * (2 * config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat +
          3 * config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)) := by
  obtain ⟨total, churn, htotal, hchurn, hperiod⟩ :=
    computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp h
  obtain ⟨-, -, hpos, -, hvalue⟩ := balanceChurnPeriod_eq_ok_iff.mp hperiod
  -- A zero increment would make the minimum churn zero, and the activation floor then fails.
  have hincrement : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => by
      rw [zero, Nat.mod_zero] at hwhole
      rw [zero, hwhole] at hactFloor
      omega
  -- The exit churn is at least its minimum `m` and exceeds `t / Qe - i`.
  --
  -- The consolidation churn exceeds `t / Qc - i`.
  obtain ⟨e, c, hem, -, hsum, hch⟩ :=
    gloasWeightedChurn_bounds gloas hincrement hwhole hexitQ hconsQ htotal hchurn
  generalize hQe : config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat = Qe at *
  generalize hQc : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = Qc at *
  generalize hm : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = m at *
  generalize hM : config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = M at *
  generalize hi : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = i at *
  generalize ht : total.toNat = t at *
  generalize hchNat : churn.toNat = w at *
  rw [hvalue]
  refine Nat.add_le_add_left ?_ _
  have hminLe : min M m ≤ min M e := by omega
  have hactLe : 5 * i + 2 ≤ 3 * (min M e / 3) :=
    Nat.le_trans hactFloor (Nat.mul_le_mul_left 3 (Nat.div_le_div_right hminLe))
  -- So the activations cover the rounding: `2 e + 3 c + 5 i ≤ 3 churn`.
  have hthree : 2 * e + 3 * c + 5 * i ≤ 3 * w := by omega
  have htotalBound : (2 * Qc + 3 * Qe) * t < Qe * Qc * (3 * w) :=
    Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_left (Qe * Qc) hthree)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  generalize hq : 10 * t / (200 * w) = q
  have hqw : q * (200 * w) ≤ 10 * t := hq ▸ Nat.div_mul_le_self _ _
  have hstep : q * (200 * (2 * Qc + 3 * Qe)) * w ≤ 30 * Qe * Qc * w := by
    calc q * (200 * (2 * Qc + 3 * Qe)) * w
        = (2 * Qc + 3 * Qe) * (q * (200 * w)) := by ac_rfl
      _ ≤ (2 * Qc + 3 * Qe) * (10 * t) := Nat.mul_le_mul_left _ hqw
      _ = 10 * ((2 * Qc + 3 * Qe) * t) := by ac_rfl
      _ ≤ 10 * (Qe * Qc * (3 * w)) := Nat.mul_le_mul_left 10 (Nat.le_of_lt htotalBound)
      _ = 30 * Qe * Qc * w := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hstep hpos

/-- From Gloas, at the mainnet parameters, the period is at most 1658 epochs.

Below the activation cap of 256 ether, the exit churn is below 256 ether and `t < 8,421,376` ether.

At or above the cap, the activation third contributes 256 / 3 ether, about 85.3.

The precondition `10 t < 2^64` then bounds the total `t`. -/
theorem computeWeakSubjectivityPeriodGloas_le_mainnet
    {state : BeaconState Preset.mainnet fork} {period : Epoch} (gloas : .glamsterdam ≤ fork)
    (h : computeWeakSubjectivityPeriodGloas Config.mainnet state = .ok period) :
    period.toNat ≤ 1658 := by
  obtain ⟨total, churn, htotal, hchurn, hperiod⟩ :=
    computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp h
  obtain ⟨htOverflow, -, hpos, -, hvalue⟩ := balanceChurnPeriod_eq_ok_iff.mp hperiod
  obtain ⟨e, c, hem, htQe, hsum, hch⟩ :=
    gloasWeightedChurn_bounds gloas (by decide) (by decide) (by decide) (by decide) htotal hchurn
  have hdelay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := rfl
  have hQe : Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS.toNat = 32768 := rfl
  have hQc : Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = 65536 := rfl
  have hm : Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = 128000000000 := rfl
  have hM : Config.mainnet.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = 256000000000 := rfl
  have hi : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := rfl
  simp only [hQe, hQc, hm, hM, hi] at hem htQe hsum hch
  rw [hvalue, hdelay]
  generalize total.toNat = t at htOverflow htQe hsum ⊢
  generalize churn.toNat = w at hpos hch ⊢
  have hdiv : 10 * t / (200 * w) < 1403 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-! ## The staleness check -/

/-- After the first slot of the epoch, the root of the checkpoint block is the one the state holds.

The state reads it from its buffer of block roots. -/
theorem checkpointBlockRoot_of_lt {state : BeaconState preset fork} {epoch : Epoch}
    {start : Slot} (started : computeStartSlotAtEpoch preset epoch = .ok start)
    (later : start < state.slot) :
    checkpointBlockRoot state epoch = (getBlockRoot state epoch).mapError .accessor := by
  have ne : state.slot ≠ start := fun eq => absurd later (eq ▸ UInt64.lt_irrefl _)
  simp [checkpointBlockRoot, started, ne, Except.mapError, bind, Except.bind]

/-- At the first slot of the epoch, a filled header gives the root of the checkpoint block.

For a state that the transition reaches, the block is then before that slot. -/
theorem checkpointBlockRoot_of_filled {state : BeaconState preset fork} {epoch : Epoch}
    (started : computeStartSlotAtEpoch preset epoch = .ok state.slot)
    (filled : state.latestBlockHeader.stateRoot ≠ Vector.replicate 32 0) :
    checkpointBlockRoot state epoch =
      (SszType.hashTreeRoot state.latestBlockHeader).mapError .ssz := by
  simp [checkpointBlockRoot, started, filled, Except.mapError, bind, Except.bind, pure,
    Except.pure]

/-- At the first slot of the epoch, the post state of a block there gives the root of that block.

The state hashes to the state root of the block.

Its latest block header is the header of the block, with a zero state root. -/
theorem checkpointBlockRoot_of_block {state : BeaconState preset fork} {epoch : Epoch}
    {block : BeaconBlock preset fork} {bodyRoot : Root}
    (started : computeStartSlotAtEpoch preset epoch = .ok state.slot)
    (posted : SszType.hashTreeRoot state = .ok block.stateRoot)
    (bodyRooted : SszType.hashTreeRoot block.body = .ok bodyRoot)
    (header : state.latestBlockHeader =
      { slot := block.slot, proposerIndex := block.proposerIndex,
        parentRoot := block.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot }) :
    checkpointBlockRoot state epoch = (SszType.hashTreeRoot block).mapError .ssz := by
  rw [← BeaconBlock.hashTreeRoot_header bodyRooted]
  simp only [checkpointBlockRoot, started, header, Except.mapError, bind, Except.bind,
    ↓reduceIte, posted, pure, Except.pure]

/-- A checkpoint is within its period exactly when every step of the check succeeds.

The state is at the epoch of the checkpoint, and holds the checkpoint's root at that epoch.

The period and the current slot have values, and the end of the period is below `2^64`.

The answer is then whether the current epoch is at most the end of the period. -/
theorem isWithinWeakSubjectivityPeriod_eq_ok_iff {storeFork : Base.Fork} {config : Config}
    {store : Store preset storeFork} {wsState : BeaconState preset fork}
    {wsCheckpoint : Checkpoint} {within : Bool} :
    isWithinWeakSubjectivityPeriod config store wsState wsCheckpoint = .ok within ↔
      computeEpochAtSlot preset wsState.slot = wsCheckpoint.epoch ∧
        checkpointBlockRoot wsState wsCheckpoint.epoch = .ok wsCheckpoint.root ∧
        ∃ period slot, computeWeakSubjectivityPeriod config wsState = .ok period ∧
          store.getCurrentSlot config = .ok slot ∧
          wsCheckpoint.epoch.toNat + period.toNat < 2 ^ 64 ∧
          within = decide ((computeEpochAtSlot preset slot).toNat ≤
            wsCheckpoint.epoch.toNat + period.toNat) := by
  unfold isWithinWeakSubjectivityPeriod
  constructor
  · intro h
    dsimp only at h
    -- Each failed check throws, so the epoch and the root match.
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    rename_i hepoch
    simp only [ne_eq, Decidable.not_not] at hepoch
    simp only [bind_ok_iff] at h
    obtain ⟨root, hroot, h⟩ := h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    rename_i hrootEq
    simp only [ne_eq, Decidable.not_not] at hrootEq
    subst hrootEq
    simp only [bind_ok_iff, mapError_ok_iff, addChecked_ok_iff, pure, Except.pure,
      Except.ok.injEq] at h
    obtain ⟨period, hperiod, slot, hslot, last, ⟨hlt, hlast⟩, rfl⟩ := h
    rw [hepoch] at hlt hlast
    exact ⟨hepoch, hroot, period, slot, hperiod, hslot, hlt, by
      simp [UInt64.le_iff_toNat_le, hlast]⟩
  · rintro ⟨hepoch, hroot, period, slot, hperiod, hslot, hlt, rfl⟩
    simp [hepoch, hroot, hperiod, hslot, addChecked_of_lt hlt, bind, Except.bind, pure,
      Except.pure, Except.mapError, UInt64.le_iff_toNat_le, toNat_add_of_lt hlt]

/-- After the first slot of the epoch, the check succeeds as the check that reads the buffer does.

The state then reads the root of the checkpoint from its buffer of block roots.

So the conditions and the answer are those of a check that always reads that buffer. -/
theorem isWithinWeakSubjectivityPeriod_eq_ok_iff_of_lt {storeFork : Base.Fork}
    {config : Config} {store : Store preset storeFork} {wsState : BeaconState preset fork}
    {wsCheckpoint : Checkpoint} {within : Bool} {start : Slot}
    (started : computeStartSlotAtEpoch preset wsCheckpoint.epoch = .ok start)
    (later : start < wsState.slot) :
    isWithinWeakSubjectivityPeriod config store wsState wsCheckpoint = .ok within ↔
      getBlockRoot wsState wsCheckpoint.epoch = .ok wsCheckpoint.root ∧
        computeEpochAtSlot preset wsState.slot = wsCheckpoint.epoch ∧
        ∃ period slot, computeWeakSubjectivityPeriod config wsState = .ok period ∧
          store.getCurrentSlot config = .ok slot ∧
          wsCheckpoint.epoch.toNat + period.toNat < 2 ^ 64 ∧
          within = decide ((computeEpochAtSlot preset slot).toNat ≤
            wsCheckpoint.epoch.toNat + period.toNat) := by
  rw [isWithinWeakSubjectivityPeriod_eq_ok_iff, checkpointBlockRoot_of_lt started later,
    mapError_ok_iff]
  exact ⟨fun ⟨e, r, rest⟩ => ⟨r, e, rest⟩, fun ⟨r, e, rest⟩ => ⟨e, r, rest⟩⟩

/-- The check accepts the state at the checkpoint when the checkpoint block is at the first slot.

The state is the post state of that block, and the checkpoint names the root of the block.

The answer is then whether the current epoch is at most the end of the period. -/
theorem isWithinWeakSubjectivityPeriod_of_block {storeFork : Base.Fork} {config : Config}
    {store : Store preset storeFork} {wsState : BeaconState preset fork} {epoch : Epoch}
    {block : BeaconBlock preset fork} {bodyRoot root : Root} {period slot : UInt64}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (started : computeStartSlotAtEpoch preset epoch = .ok wsState.slot)
    (posted : SszType.hashTreeRoot wsState = .ok block.stateRoot)
    (bodyRooted : SszType.hashTreeRoot block.body = .ok bodyRoot)
    (header : wsState.latestBlockHeader =
      { slot := block.slot, proposerIndex := block.proposerIndex,
        parentRoot := block.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    (rooted : SszType.hashTreeRoot block = .ok root)
    (hperiod : computeWeakSubjectivityPeriod config wsState = .ok period)
    (hslot : store.getCurrentSlot config = .ok slot)
    (hlt : epoch.toNat + period.toNat < 2 ^ 64) :
    isWithinWeakSubjectivityPeriod config store wsState { epoch, root } =
      .ok (decide ((computeEpochAtSlot preset slot).toNat ≤ epoch.toNat + period.toNat)) := by
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨?_, ?_, period, slot, hperiod, hslot, hlt, rfl⟩
  · exact computeEpochAtSlot_computeStartSlotAtEpoch positive started
  · rw [checkpointBlockRoot_of_block started posted bodyRooted header, rooted]
    rfl

/-- A checkpoint within its period at the current slot of a store is within it at earlier slots.

So a checkpoint that is stale at some time stays stale at every later time. -/
theorem isWithinWeakSubjectivityPeriod_of_slot_le {storeFork storeFork' : Base.Fork}
    {config : Config} {store : Store preset storeFork} {store' : Store preset storeFork'}
    {wsState : BeaconState preset fork} {wsCheckpoint : Checkpoint} {slot slot' : Slot}
    (hwithin : isWithinWeakSubjectivityPeriod config store wsState wsCheckpoint = .ok true)
    (hslot : store.getCurrentSlot config = .ok slot)
    (hslot' : store'.getCurrentSlot config = .ok slot') (hle : slot' ≤ slot) :
    isWithinWeakSubjectivityPeriod config store' wsState wsCheckpoint = .ok true := by
  obtain ⟨hepoch, hroot, period, slot₀, hperiod, hslot₀, hlt, hdecide⟩ :=
    isWithinWeakSubjectivityPeriod_eq_ok_iff.mp hwithin
  rw [hslot] at hslot₀
  cases hslot₀
  -- An earlier slot is in an epoch no later.
  have hepochLe :
      (computeEpochAtSlot preset slot').toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp hle)
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨hepoch, hroot, period, slot', hperiod, hslot', hlt, ?_⟩
  have := of_decide_eq_true hdecide.symm
  exact (decide_eq_true (Nat.le_trans hepochLe this)).symm

end EthLib.Consensus
