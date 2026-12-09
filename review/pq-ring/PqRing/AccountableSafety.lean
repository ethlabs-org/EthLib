import PqRing.Finality
import PqRing.Entry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A conditional quorum lemma on the ring

Row "Byzantine orbit stake is a hypothesis; accountable safety" of `statements.md`.

It was claimed in #13 r568, and its forms were ruled in r611.

r627 accepts it as a conditional quorum lemma.

It is not accountable safety for FFG finality: the bridge to real finality is open (below).

The statements are deterministic.

Byzantine stake is a premise over every index, the orbit included.

No orbit member is assumed honest.

## The statements

- **A1, `quorum_overlap`.** Two supermajorities overlap in the weight their sets share.

  Each set loses a third of its weight in the bound.
- **A2, `core_turnover`.** One `updateCore` adds at most the entry budget it reads to the core.

  That budget is the accumulated balance plus half the consolidation churn.

  The update also displaces at most that budget of old members that are still candidates.

  Both bounds are R4's `updateCore_turnover`.
- **A3, `accountable_safety`.** It takes two vote certificates, each a supermajority of its set.

  Each set is the counted set of a ring epoch, read through `getAttestingSet`.

  Let every common signer's two votes be a slashable pair.

  Each such signer then has one key on both branches.

  Their weight bounds the first set's weight, less the stake the two sets do not share.

  `accountable_safety_next` reads that difference across one `updateCore`.

  It is the two orbits, the old members that are no longer candidates, and entry budgets.
- **A4, `no_conflict_of_byzantine`.** It is the contrapositive with a Byzantine set.

  Below the bound, every common signer cannot have voted a slashable pair.

## What the certificate is, and what is a premise

- **A conditional vote certificate.** `Finalization` is a supermajority of a ring epoch's set.

  Each signer has one vote, whose target is the certificate's checkpoint.

  The ring epoch need not equal the target epoch.

  The votes are not authenticated, and no FFG finalization is derived.
- **Slashable pairs, not conflicting checkpoints.** `conflict` assumes the votes' slashability.

  Every overlapping pair of votes is slashable by that premise.

  It does not require the checkpoints to conflict.

  No signed target is a finalized checkpoint here.

  `double_vote` proves that premise for two different checkpoints of one epoch.
- **The span.** The intended application is one epoch or two consecutive epochs (r611 (b)).

  A3's two epochs are not restricted.
- **Keys.** Both branches' PQ segments run from one common PQ state `X` (R2's `keys_agree`).

  `X` is a common PQ state, not a finalized checkpoint.

  A finalized checkpoint that `X` stands for is at or after `PQ_FORK_EPOCH` (r611 (d), form (ii)).

## The bridge to FFG finality is open (r627)

The spec tests both the previous and the current target against the current active total.

That is Altair beacon-chain.md :735–745.

Phase0 beacon-chain.md :1974–2002 finalizes older checkpoints through the justification bits.

So the certificate's supermajority of its own set is not the spec's test.

GPT 8a4e's separation: a previous target of 60, a previous total of 120 and a current total of 90.

It passes the spec and fails the certificate.

Deriving certificates from FFG finality is a separate open row.

## The Heze tail (r601)

Take a Heze-era validator whose key was registered after the last pre-fork finalized checkpoint.

It cannot re-register under PQ, because the PQ rule refuses an already-registered validator.

Its stake is excluded from accountable safety for every conflict whose last shared finalized
checkpoint is before `PQ_FORK_EPOCH`, and nothing else ends that exclusion.

`PqRing.HezeKeyControl.heze_keys_split` is the control: finalized 5, fork 10, keys A and B.

Form (ii) applies when the last shared finalized checkpoint is at or after the fork.

A common PQ state alone does not establish that.

So the statements here do not cover those conflicts.
-/

namespace EthLib.Consensus.Ring.AccountableSafety

open Base Uint64 BigOperators

variable {preset : Preset} {config : Config}

/-- A1: two supermajorities overlap in the weight their counted sets share, less a third of each.

In whole numbers: `3·w(Q₁ ∩ Q₂) + w A₁ + w A₂ ≥ 3·w(A₁ ∩ A₂)`. -/
theorem quorum_overlap {α : Type} [DecidableEq α] (w : α → ℕ) {A₁ A₂ Q₁ Q₂ : Finset α}
    (sub₁ : Q₁ ⊆ A₁) (sub₂ : Q₂ ⊆ A₂)
    (super₁ : 2 * (∑ i ∈ A₁, w i) ≤ 3 * (∑ i ∈ Q₁, w i))
    (super₂ : 2 * (∑ i ∈ A₂, w i) ≤ 3 * (∑ i ∈ Q₂, w i)) :
    3 * (∑ i ∈ A₁ ∩ A₂, w i) ≤
      3 * (∑ i ∈ Q₁ ∩ Q₂, w i) + (∑ i ∈ A₁, w i) + (∑ i ∈ A₂, w i) := by
  -- Inclusion and exclusion, for the quorums and for the counted sets.
  have quorums := Finset.sum_union_inter (s₁ := Q₁) (s₂ := Q₂) (f := w)
  have sets := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := w)
  -- The union of the quorums lies in the union of the counted sets.
  have union : (∑ i ∈ Q₁ ∪ Q₂, w i) ≤ (∑ i ∈ A₁ ∪ A₂, w i) :=
    Finset.sum_le_sum_of_subset (Finset.union_subset_union sub₁ sub₂)
  omega

/-! ## A2: one update adds and displaces at most the entry budget -/

/-- The weight of a validator at a ring state: its effective balance, 0 outside the registry. -/
def weight (s : RingState preset) (i : ValidatorIndex) : ℕ := (effectiveBalanceOf s i).toNat

private theorem coreWeight_eq_sum {s : RingState preset} {l : List ValidatorIndex}
    (nodup : l.Nodup) : coreWeight s l = ∑ i ∈ l.toFinset, weight s i := by
  unfold coreWeight weight
  rw [List.sum_toFinset _ nodup]

private theorem missing_nodup (xs ys : List ValidatorIndex) : (missing xs ys).Nodup :=
  (List.nodup_dedup xs).filter _

private theorem missing_toFinset (xs ys : List ValidatorIndex) :
    (missing xs ys).toFinset = xs.toFinset \ ys.toFinset := by
  ext i
  simp [missing]

/-- A2: one successful `updateCore` adds at most the budget it reads to the core.

That budget is the accumulated balance plus half the consolidation churn.

It also displaces at most that budget of the old core's members that are still candidates.

Both bounds are R4's `updateCore_turnover`. -/
theorem core_turnover {s out : RingState preset} {epoch prev : Epoch} {set : AttestingSet}
    {candidates final : List ValidatorIndex} (pred : arith (subChecked epoch 1) = .ok prev)
    (read : getAttestingSet s prev = .ok set)
    (ok : updateCore config s epoch candidates = .ok (out, final)) :
    ∃ rate, getConsolidationChurnLimit config s = .ok rate ∧
      (∑ i ∈ final.toFinset \ set.core.toFinset, weight s i) ≤
        s.coreEntryBalance.toNat + rate.toNat / 2 ∧
      (∑ i ∈ (set.core.filter (candidates.contains ·)).toFinset \ final.toFinset, weight s i) ≤
        s.coreEntryBalance.toNat + rate.toNat / 2 := by
  obtain ⟨rate, read', added, displaced⟩ := updateCore_turnover pred read ok
  refine ⟨rate, read', ?_, ?_⟩
  · rw [← missing_toFinset, ← coreWeight_eq_sum (missing_nodup _ _)]
    omega
  · rw [← missing_toFinset, ← coreWeight_eq_sum (missing_nodup _ _)]
    omega

/-! ## A3: common keys and quorum overlap under a slashable-pair premise -/

/-- A conditional vote certificate at a ring epoch, read at a ring state.

Its signers are a supermajority of the counted set of `epoch` under `w`.

The set is read through `getAttestingSet`.

Each signer's `vote` targets `checkpoint`; the ring epoch need not equal the target epoch.

The votes are not authenticated, and no FFG finalization is derived from the certificate.

The signers are registered candidates at the state.

R2's `processAttestingSetUpdate_snapshot` gives that for the members of a written set. -/
structure Finalization (s : RingState preset) (epoch : Epoch) (w : ValidatorIndex → ℕ) where
  set : AttestingSet
  read : getAttestingSet s epoch = .ok set
  checkpoint : Checkpoint
  signers : Finset ValidatorIndex
  counted : signers ⊆ (set.core ++ set.orbit).toFinset
  supermajority : 2 * (∑ i ∈ (set.core ++ set.orbit).toFinset, w i) ≤ 3 * (∑ i ∈ signers, w i)
  vote : ValidatorIndex → AttestationData
  target : ∀ i ∈ signers, (vote i).target = checkpoint
  candidate : ∀ i ∈ signers, i ∈ registeredIndices s ∧ isAttestingCandidate s i epoch = true

/-- The counted set of a certificate: its set's core and orbit. -/
abbrev Finalization.stake {s : RingState preset} {epoch : Epoch} {w : ValidatorIndex → ℕ}
    (f : Finalization s epoch w) : Finset ValidatorIndex :=
  (f.set.core ++ f.set.orbit).toFinset

/-- Two attestation data that `isSlashableAttestationData` slashes, in either order. -/
def SlashablePair (a b : AttestationData) : Prop :=
  isSlashableAttestationData a b = true ∨ isSlashableAttestationData b a = true

/-- Two certificates for different checkpoints of one epoch make a double vote.

Each common signer voted for two targets of that epoch. -/
theorem double_vote {s₁ s₂ : RingState preset} {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (sameEpoch : f₁.checkpoint.epoch = f₂.checkpoint.epoch)
    (conflict : f₁.checkpoint ≠ f₂.checkpoint) :
    ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) := by
  intro i member
  obtain ⟨in₁, in₂⟩ := Finset.mem_inter.mp member
  have t₁ := f₁.target i in₁
  have t₂ := f₂.target i in₂
  have apart : f₁.vote i ≠ f₂.vote i := fun same =>
    conflict (t₁.symm.trans ((congrArg AttestationData.target same).trans t₂))
  left
  simp [isSlashableAttestationData, apart, t₁, t₂, sameEpoch]

/-- A3: the conditional quorum lemma for two vote certificates.

`conflict` assumes that every overlapping pair of votes is slashable.

It does not require the two checkpoints to conflict.

Both branches' PQ segments run from one common PQ state `X`, not a finalized checkpoint.

Each branch reads its certificate at a state finalized no later than the epoch of `X`.

Each common signer then has one key on both branches, its key in `X`.

Its two votes are a slashable pair.

Three times their weight bounds the first set's weight, less the stake the sets do not share.

That stake counts twice where only the first set holds it, and once where only the second does.
-/
theorem accountable_safety {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (branch₁ : RegChain x s₁.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s₁.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    -- Every overlapping pair is slashable; the model has no FFG composition (r611 (a), r627).
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf x i ∧ (keyOf x i).isSome ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) := by
  refine ⟨fun i member => ?_, ?_⟩
  · obtain ⟨in₁, in₂⟩ := Finset.mem_inter.mp member
    obtain ⟨registered₁, candidate₁⟩ := f₁.candidate i in₁
    obtain ⟨registered₂, candidate₂⟩ := f₂.candidate i in₂
    obtain ⟨same, atX, some⟩ := keys_agree branch₁ branch₂ checkpoint₁ checkpoint₂ registered₁
      candidate₁ registered₂ candidate₂
    exact ⟨same, atX, some, conflict i member⟩
  · have overlap := quorum_overlap w f₁.counted f₂.counted f₁.supermajority f₂.supermajority
    have split₁ := Finset.sum_inter_add_sum_sdiff f₁.stake f₂.stake w
    have split₂ := Finset.sum_inter_add_sum_sdiff f₂.stake f₁.stake w
    rw [Finset.inter_comm f₂.stake f₁.stake] at split₂
    simp only [Finalization.stake] at split₁ split₂ ⊢
    omega

/-- A sum over a union is at most the sum of the two sums. -/
private theorem sum_union_le (w : ValidatorIndex → ℕ) (a b : Finset ValidatorIndex) :
    (∑ i ∈ a ∪ b, w i) ≤ (∑ i ∈ a, w i) + (∑ i ∈ b, w i) := by
  have := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := w)
  omega

/-- The stake that one set holds and another does not lies in its orbit or its extra core. -/
private theorem stake_sdiff_le (w : ValidatorIndex → ℕ) (a b : AttestingSet) :
    (∑ i ∈ (a.core ++ a.orbit).toFinset \ (b.core ++ b.orbit).toFinset, w i) ≤
      (∑ i ∈ a.orbit.toFinset, w i) + (∑ i ∈ a.core.toFinset \ b.core.toFinset, w i) := by
  calc (∑ i ∈ (a.core ++ a.orbit).toFinset \ (b.core ++ b.orbit).toFinset, w i)
      ≤ ∑ i ∈ a.orbit.toFinset ∪ (a.core.toFinset \ b.core.toFinset), w i := by
        apply Finset.sum_le_sum_of_subset
        intro i member
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or] at member
        simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
        rcases member.1 with core | orbit
        · exact .inr ⟨core, member.2.1⟩
        · exact .inl orbit
    _ ≤ _ := sum_union_le _ _ _

/-- The conditional quorum lemma over one update, weighed at the state that holds the first set.

The second set's core is the core that `updateCore` computed from that state.

The first set's weight is then at most three times the common signers' weight, plus the rest.

The rest is the two orbits, twice the old non-candidate members, and three entry budgets.

Two budgets cover displaced members, and one covers entered members. -/
theorem accountable_safety_next {x : BeaconState preset .pq} {s s₂ out : RingState preset}
    {epoch prev : Epoch} {candidates final : List ValidatorIndex}
    (f₁ : Finalization s prev (weight s)) (f₂ : Finalization s₂ epoch (weight s))
    (pred : arith (subChecked epoch 1) = .ok prev)
    (update : updateCore config s epoch candidates = .ok (out, final))
    (written : f₂.set.core = final)
    (branch₁ : RegChain x s.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    ∃ rate, getConsolidationChurnLimit config s = .ok rate ∧
      (∑ i ∈ f₁.stake, weight s i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, weight s i) +
        2 * (∑ i ∈ f₁.set.orbit.toFinset, weight s i) +
        (∑ i ∈ f₂.set.orbit.toFinset, weight s i) +
        2 * (∑ i ∈ f₁.set.core.toFinset \ (f₁.set.core.filter (candidates.contains ·)).toFinset,
          weight s i) +
        3 * (s.coreEntryBalance.toNat + rate.toNat / 2) := by
  obtain ⟨rate, read, added, displaced⟩ := core_turnover pred f₁.read update
  refine ⟨rate, read, ?_⟩
  have bound := (accountable_safety f₁ f₂ branch₁ branch₂ checkpoint₁ checkpoint₂ conflict).2
  have only₁ := stake_sdiff_le (weight s) f₁.set f₂.set
  have only₂ := stake_sdiff_le (weight s) f₂.set f₁.set
  simp only [Finalization.stake] at bound ⊢
  rw [written] at only₁ only₂ bound
  -- The old core members the new core lacks are no longer candidates, or displaced.
  have lost : (∑ i ∈ f₁.set.core.toFinset \ final.toFinset, weight s i) ≤
      (∑ i ∈ f₁.set.core.toFinset \ (f₁.set.core.filter (candidates.contains ·)).toFinset,
        weight s i) +
      (∑ i ∈ (f₁.set.core.filter (candidates.contains ·)).toFinset \ final.toFinset,
        weight s i) := by
    calc _ ≤ ∑ i ∈ (f₁.set.core.toFinset \ (f₁.set.core.filter (candidates.contains ·)).toFinset) ∪
          ((f₁.set.core.filter (candidates.contains ·)).toFinset \ final.toFinset), weight s i := by
          apply Finset.sum_le_sum_of_subset
          intro i member
          simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_filter]
            at member ⊢
          by_cases kept : candidates.contains i = true
          · exact .inr ⟨⟨member.1, kept⟩, member.2⟩
          · exact .inl ⟨member.1, fun h => kept h.2⟩
      _ ≤ _ := sum_union_le _ _ _
  omega

/-! ## A4: Byzantine stake as a premise -/

/-- A4: below A3's bound, not every common signer of two certificates votes a slashable pair.

Every validator outside the Byzantine set never signs a slashable pair.

The Byzantine set ranges over every index, the orbit included. -/
theorem no_conflict_of_byzantine {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} (byzantine : Finset ValidatorIndex)
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (branch₁ : RegChain x s₁.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s₁.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (honest : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) →
      i ∈ byzantine)
    (bounded : 3 * (∑ i ∈ byzantine, w i) + 2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) +
      (∑ i ∈ f₂.stake \ f₁.stake, w i) < (∑ i ∈ f₁.stake, w i)) :
    ¬ ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) := by
  intro conflict
  have bound := (accountable_safety f₁ f₂ branch₁ branch₂ checkpoint₁ checkpoint₂ conflict).2
  have within : (∑ i ∈ f₁.signers ∩ f₂.signers, w i) ≤ (∑ i ∈ byzantine, w i) :=
    Finset.sum_le_sum_of_subset fun i member => honest i member (conflict i member)
  omega

end EthLib.Consensus.Ring.AccountableSafety
