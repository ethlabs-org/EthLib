module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Core replacement in the PQ weak subjectivity window

Each branch can spend the opening credit once. `Run.CoreLedger` prices each change at its update.

The overlap inequality and the budget for other changes remain premises.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models.Network

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {source a b : BeaconState preset fork} {pq : .pq ≤ fork}

/-- The replacement charge is twice the displaced stake plus the admitted stake. -/
def replacementCharge (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) : ℕ :=
  2 * coreDisplacedSum config pq updates + coreAdmittedSum config pq updates

/-- Entry limits and departure credits, excluding the opening credit. -/
def entryFunding (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) : ℕ :=
  coreEntryLimitSum config updates + coreDepartedSlashedSum pq updates +
    coreDepartedUnslashedSum pq updates

/-- Both branches start with the same credit. Each returns its own unspent balance. -/
theorem replacementCharge_pair_le
    {left : Run config checks ⟨fork, source⟩ ⟨fork, a⟩}
    {right : Run config checks ⟨fork, source⟩ ⟨fork, b⟩}
    {xs ys : List (BeaconState preset fork)} {c d : ℕ}
    (l : Run.CoreLedger pq left a c xs) (r : Run.CoreLedger pq right b d ys) :
    replacementCharge config pq xs + replacementCharge config pq ys +
        3 * ((a.coreEntryBalance pq).toNat + (b.coreEntryBalance pq).toNat) ≤
      3 * (entryFunding config pq xs + entryFunding config pq ys +
        2 * (source.coreEntryBalance pq).toNat) := by
  have la := l.admitted_limits
  have ld := l.displaced_limits
  have ra := r.admitted_limits
  have rd := r.displaced_limits
  unfold replacementCharge entryFunding
  omega

/-- Given overlap and a funding budget, opening credit costs at most six caps, even after a leak.

From PQ draft 5f07d0fe8 the opening credit is below three caps, not one. -/
theorem safetyMargin_of_entryCarry {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (order : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pre : Run config checks g ⟨fork, source⟩)
    {left : Run config checks ⟨fork, source⟩ ⟨fork, a⟩}
    {right : Run config checks ⟨fork, source⟩ ⟨fork, b⟩}
    {xs ys : List (BeaconState preset fork)} {c d : ℕ}
    (l : Run.CoreLedger pq left a c xs) (r : Run.CoreLedger pq right b d ys)
    {total churn period : UInt64}
    (core : getTotalCoreBalance source pq = .ok total)
    (rate : gloasWeightedChurn config source = .ok churn)
    (computed : computeWeakSubjectivityPeriodGloas config source = .ok period)
    {accountable other excess : ℕ}
    -- Include repricing and all losses outside replacement in `other`.
    (overlap : total.toNat ≤ 3 * accountable + other +
      replacementCharge config pq xs + replacementCharge config pq ys)
    (budget : other + 3 * (entryFunding config pq xs + entryFunding config pq ys) ≤
      6 * ((period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat) +
        excess) :
    (100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
      300 * (accountable + 6 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) + 100 * excess := by
  obtain ⟨t, k, ht, hk, hp⟩ := computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp computed
  simp only [wsBalance, pq, ↓reduceDIte, core, Except.ok.injEq] at ht
  rw [rate, Except.ok.injEq] at hk
  subst t k
  have decay := churn_le_of_balanceChurnPeriod_eq_ok hp
  have opening : (source.coreEntryBalance pq).toNat ≤
    3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    (pre.coreEntryWithin caps genesis order).le pq
  have pair := replacementCharge_pair_le l r
  have ten : SAFETY_DECAY.toNat = 10 := rfl
  rw [ten] at decay ⊢
  omega

end EthLib.Consensus.DirectSafety
