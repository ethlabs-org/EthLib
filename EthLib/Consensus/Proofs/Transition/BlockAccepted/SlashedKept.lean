module

public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
-- The proofs use the private steps that keep the flags, the scores and the deposit carry.
import all EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
-- The proofs use the private steps that keep the stored maxima.
import all EthLib.Consensus.Proofs.Transition.StoredBound
-- The proofs use the private reads of the pending payments after a parent payload.
import all EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
-- The proofs use the private frame of the registry and the flags up to the attestations.
import all EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations

/-!
# Proofs: what an Izar block keeps up to its attestations

The attestations of a block run after its slashings.

The steps up to there keep the scores, the deposit carry and the caps of the effective balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base StoredBound

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset .pq} {state input proposed first : BeaconState preset .pq}
  {block : BeaconBlock preset .pq}

/-- Up to its attestations, a block keeps the history, the deposit carry and the scores. -/
theorem blockKept_slashed (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) : BlockKept state first :=
  (started.step_of BlockKept BlockKept.refl BlockKept.trans
    (fun _ paid => kept_parentPayload paid)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact BlockKept.of_eq)
    (fun _ executed => (Kept.blockExecution executed).kept)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact BlockKept.of_eq)
    (fun early => absurd early (by decide))).trans <|
  (BlockKept.foldlM (fun _ _ _ ok => (Kept.proposerSlashing ok).kept) proposedOk).trans <|
    BlockKept.foldlM (fun _ _ _ ok => (Kept.attesterSlashing ok).kept) slashedOk

/-- Up to its attestations, a block keeps the lists of flags in the size of the registry. -/
theorem participationMatches_slashed (shaped : Shaped state)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) :
    ParticipationMatches first := by
  obtain ⟨steady, flags, -⟩ := attestationsStart_same started proposedOk slashedOk
  intro altair
  rw [steady.2, flags.1, flags.2]
  exact shaped.participationMatches altair

/-- Up to its attestations, a block keeps every stored maximum and the caps that they set. -/
theorem storedMaxima_slashed (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    (bounded : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (within : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance) :
    (∀ v ∈ first.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) ∧
      ∀ v ∈ first.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance := by
  have kept : Keeps state first :=
    (started.step_of Keeps Keeps.refl Keeps.trans
      (fun _ paid => keeps_processParentExecutionPayload paid) keeps_processBlockHeader
      (fun _ executed => keeps_processBlockExecution executed) keeps_processRandao
      (fun early => absurd early (by decide))).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processProposerSlashing ok) proposedOk).trans <|
      Keeps.foldlM (fun _ _ _ ok => keeps_processAttesterSlashing ok) slashedOk
  exact ⟨kept.bounded bounded, kept.within (fun _ => within) (by decide)⟩

/-- A slashing puts no weight on a pending payment. -/
private theorem weight_slashValidator_le {state after : BeaconState preset .pq}
    {index : ValidatorIndex} (computed : slashValidator config state index = .ok after)
    (position : Nat) : (paymentAt after (by decide) position).weight.toNat ≤
      (paymentAt state (by decide) position).weight.toNat := by
  rcases paymentAt_slashValidator (gloas := by decide) computed position with same | empty
  · exact Nat.le_of_eq (by rw [same])
  · rw [empty]
    exact Nat.zero_le _

/-- **Up to its attestations, a block keeps the room of each pending payment.**

No payment gains weight, and the flags and the effective balances stay. -/
theorem paymentRoom_slashed (room : PaymentRoom state)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) : PaymentRoom first := by
  let Falls (s t : BeaconState preset .pq) : Prop := ∀ position,
    (paymentAt t (by decide) position).weight.toNat ≤
      (paymentAt s (by decide) position).weight.toNat
  have refl : ∀ s, Falls s s := fun _ _ => Nat.le_refl _
  have trans : ∀ {s t u}, Falls s t → Falls t u → Falls s u :=
    fun one two position => (two position).trans (one position)
  have same : ∀ {s t : BeaconState preset .pq},
      t.builderPendingPayments = s.builderPendingPayments → Falls s t :=
    fun kept position => Nat.le_of_eq (by simp only [paymentAt, kept])
  have headFalls : Falls state input := started.step_of Falls refl trans
    (fun _ paid position => by
      rcases paymentAt_processParentExecutionPayload paid position with same | empty
      · exact Nat.le_of_eq (by rw [same])
      · rw [empty]
        exact Nat.zero_le _)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact refl _)
    (fun _ executed => by
      have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
      simp only [processBlockExecution, gloas, ↓reduceDIte] at executed
      obtain ⟨withdrawn, withdrawnOk, biddedOk⟩ := bind_ok_iff.mp executed
      refine trans (same (processWithdrawals_payments gloas withdrawnOk)) fun position => ?_
      rcases paymentAt_processExecutionPayloadBid biddedOk position with same | ⟨-, zero⟩
      · exact Nat.le_of_eq (by rw [same])
      · rw [zero]
        exact Nat.zero_le _)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact refl _)
    (fun early => absurd early (by decide))
  have proposedFalls : Falls input proposed := foldlM_ok_rel Falls refl trans (fun _ _ _ ok =>
    weight_slashValidator_le (slashValidator_of_processProposerSlashing ok)) proposedOk
  have firstFalls : Falls proposed first := foldlM_ok_rel Falls refl trans (fun s _ t ok =>
    foldlM_ok_rel (fun a b : BeaconState preset .pq × Bool => Falls a.1 b.1) (fun _ => refl _)
      (fun one two => trans one two) (fun _ _ _ ok => by
        obtain ⟨_, ⟨-, slashed, -⟩ | ⟨-, same, -⟩⟩ := slashIfSlashable_cases ok
        · exact weight_slashValidator_le slashed
        · rw [same]
          exact refl _) (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashedOk
  obtain ⟨steady, flags, -⟩ := attestationsStart_same started proposedOk slashedOk
  -- The unflagged balances read the flags and the effective balances, which the steps keep.
  have unflagged : ∀ participation, unflaggedBalance first participation =
      unflaggedBalance state participation := fun participation => by
    unfold unflaggedBalance
    rw [steady.2]
    refine congrArg List.sum (List.map_congr_left fun position member => ?_)
    have kept := steady.1 position (List.mem_range.mp member)
    simp only [effectiveAt] at kept
    rw [kept]
  intro gloas position inside
  have altair : Fork.altair ≤ Fork.pq := by decide
  have recent : ∀ current, recentParticipation first altair current =
      recentParticipation state altair current := fun current => by
    cases current <;> simp only [recentParticipation, flags.1, flags.2]
  have falls := firstFalls position |>.trans (proposedFalls position) |>.trans (headFalls position)
  rw [paymentAt_of_lt inside, paymentAt_of_lt inside] at falls
  rw [unflagged, recent]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right falls _) (room gloas position inside)

end EthLib.Consensus
