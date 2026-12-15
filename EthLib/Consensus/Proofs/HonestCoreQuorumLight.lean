module

public import EthLib.Consensus.Proofs.HonestCoreQuorum

/-!
# The honest core quorum for light cores

`quorum_of_genesis` charges each member of the last slot's committees at the cap.

A core of 32 ETH validators then cannot meet its margin.

This module bounds that excluded stake from the weights read at the source state instead.

At `e + 1` it is the largest stake of `N` members of `x`'s core of `e + 1`, plus their rise `R`.

At `e + 2` it adds a second rise and the stake that the update at `e` admits.

The admitted stake is within the carry and the entry churn, by task 396's spend inequality.

The rise is a per-subset premise, `subsetRises`, which implies the net `rises` of `quorum_of_x`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The largest stake of at most `n` members of `C`, under the weights `w`. -/
def topStake (w : ValidatorIndex → Nat) (C : Finset ValidatorIndex) (n : Nat) : Nat :=
  (C.powerset.filter fun S => S.card ≤ n).sup (stake w)

/-- A subset of `C` with at most `n` members weighs at most `topStake w C n`. -/
theorem stake_le_topStake {w : ValidatorIndex → Nat} {C S : Finset ValidatorIndex} {n : Nat}
    (sub : S ⊆ C) (small : S.card ≤ n) : stake w S ≤ topStake w C n :=
  Finset.le_sup (f := stake w) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, small⟩)

/-- `topStake` is at most `n` times a bound on each weight. -/
theorem topStake_le_mul {w : ValidatorIndex → Nat} {M : Nat} (bounded : ∀ v, w v ≤ M)
    (C : Finset ValidatorIndex) (n : Nat) : topStake w C n ≤ n * M := by
  unfold topStake
  refine Finset.sup_le fun S member => ?_
  have small := (Finset.mem_filter.mp member).2
  calc stake w S ≤ ∑ _v ∈ S, M := Finset.sum_le_sum fun v _ => bounded v
    _ = S.card * M := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ n * M := Nat.mul_le_mul_right M small

/-- **The quorum at a later state, from a margin and a bound `L` on the excluded stake.**

This is `quorum_of_margin` with `L` in place of `|T| · M`.

`L` bounds the stake at `t` of the core members in `T`, the last slot's committees. -/
theorem quorum_of_margin_excluded {a t : ValidatorIndex → Nat} {C K T : Finset ValidatorIndex}
    {R F L : Nat} (sub : K ⊆ C) (rise : stake t C ≤ stake a C + R)
    (fall : stake a K ≤ stake t K + F) (excluded : stake t (C ∩ T) ≤ L)
    (margin : 2 * stake a C + 2 * R + 3 * F + 3 * L ≤ 3 * stake a K) :
    2 * stake t C ≤ 3 * stake t (K \ T) := by
  classical
  have split : stake t (K \ T) + stake t (K ∩ T) = stake t K := by
    unfold stake
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter K T), Finset.sdiff_union_inter]
  have inter : stake t (K ∩ T) ≤ stake t (C ∩ T) :=
    stake_mono (Finset.inter_subset_inter_right sub)
  omega

/-- A per-subset rise bound gives the net bound on the whole set. -/
theorem rise_of_subsetRise {a t : ValidatorIndex → Nat} {C : Finset ValidatorIndex} {R : Nat}
    (subsetRise : ∀ S ⊆ C, stake t S ≤ stake a S + R) : stake t C ≤ stake a C + R :=
  subsetRise C (Finset.Subset.refl C)

/-- A sum over the distinct elements of a list is at most the sum over the list. -/
private theorem stake_toFinset_le' (l : List ValidatorIndex) (w : ValidatorIndex → Nat) :
    stake w l.toFinset ≤ (l.map w).sum := by
  classical
  induction l with
  | nil => simp [stake]
  | cons a rest ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    unfold stake at ih ⊢
    by_cases present : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem present]
      omega
    · rw [Finset.sum_insert present]
      omega

/-- **The stake an attesting-set update admits is within the carry and the entry churn.**

The members of the core it writes that are not in the core it reads were admitted.

`computeCoreIndicesFrom_leaves` bounds their stake by the carry and the churn.

The stake is read at the input's balances.

During a leak nothing is admitted. -/
theorem updateWritten_admitted_le {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (computed : processAttestingSetUpdate config update pq = .ok after) {C : Nat}
    (churnLe : ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C) :
    stake (effectiveBalanceNat update)
        (Models.Network.updateWritten config pq update \ Models.Network.updateRead pq update) ≤
      (update.coreEntryBalance pq).toNat + C := by
  classical
  obtain ⟨candidates, core, middle, previous, coreOk, previousEpochOk, previousOk, writtenSet,
    readSet⟩ := updateWritten_cases lookahead computed
  obtain ⟨previousEpoch', previous', displaced, admitted, epochOk', setOk', -, -, -, -, origin,
      spent⟩ := computeCoreIndicesFrom_leaves coreOk
  obtain rfl : previousEpoch' = getCurrentEpoch update + 1 := by
    rw [previousEpochOk] at epochOk'
    exact (Except.ok.inj epochOk').symm
  obtain rfl : previous' = previous := by
    rw [previousOk] at setOk'
    exact (Except.ok.inj setOk').symm
  rw [writtenSet, readSet]
  -- The new members were admitted.
  have sub : core.toFinset \ previous'.core.data.toList.toFinset ⊆ admitted.toFinset := by
    intro v member
    obtain ⟨inCore, notRead⟩ := Finset.mem_sdiff.mp member
    rcases origin v (List.mem_toFinset.mp inCore) with isAdmitted | inPrevious
    · exact List.mem_toFinset.mpr isAdmitted
    · exact absurd (List.mem_toFinset.mpr inPrevious) notRead
  have bound := (stake_mono (w := effectiveBalanceNat update) sub).trans
    (stake_toFinset_le' admitted (effectiveBalanceNat update))
  rcases spent with ⟨-, rfl, -⟩ | ⟨churn, churnOk, budget⟩
  · simp at bound
    omega
  · have := churnLe churn churnOk
    omega

/-- **The quorum premise at the end of `e + 1`, with the excluded stake read at `x`.**

This is `quorum_next_epoch` with `top_x(C, N) + R` in place of `N · M`.

`C` is the core of `e + 1` that `x` holds, and `subsetRise` bounds the rise of each subset of it. -/
theorem quorum_next_epoch_top {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x t : BeaconState preset .pq} (run : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {R F N : Nat}
    (subsetRise : ∀ S ⊆ attestingSet.core.data.toList.toFinset,
      stake (fun v => balanceAt t v.toNat) S ≤ stake (fun v => balanceAt x v.toNat) S + R)
    (fall : stake (fun v => balanceAt x v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
      stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) + 2 * R + 3 * F +
        3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) N + R) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)))) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  have held : Models.Network.heldCore (by decide) x (getCurrentEpoch t) =
      attestingSet.core.data.toList.toFinset := by
    have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch t) lookahead three
      run (Nat.le_refl _) (Nat.le_refl _) next (Nat.le_trans (Nat.le_of_eq next) (Nat.le_succ _))
    unfold Models.Network.heldCore
    rw [← same, read]
  have filterEq : honest.filter (· ∈ attestingSet.core.data.toList.toFinset) =
      honest.filter (· ∈ attestingSet.core.data) := by
    ext v
    simp
  rw [held, filterEq] at margin
  set C := attestingSet.core.data.toList.toFinset
  set T := (committees.flatMap Array.toList).toFinset
  have excluded : stake (fun v => balanceAt t v.toNat) (C ∩ T) ≤
      topStake (fun v => balanceAt x v.toNat) C N + R := by
    have rise := subsetRise (C ∩ T) Finset.inter_subset_left
    have top := stake_le_topStake (w := fun v => balanceAt x v.toNat) (C := C)
      Finset.inter_subset_left ((Finset.card_le_card Finset.inter_subset_right).trans count)
    omega
  have sub : honest.filter (· ∈ attestingSet.core.data) ⊆ C := by
    intro v member
    simpa [C] using (Finset.mem_filter.mp member).2
  exact quorum_of_margin_excluded sub (rise_of_subsetRise subsetRise) fall excluded margin

/-- **The core read at `e + 1`, in a later slot's committees, weighs at most `top_x + R`.**

Take a state `after` at `e + 1` reached from `x`, and members `T` of at most `N`.

`after` reads `x`'s core of `e + 1` as its own, so the per-subset rise from `x` applies to it. -/
theorem stake_read_inter_le {x after : BeaconState preset .pq}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (toAfter : Run config .bls ⟨.pq, x⟩ ⟨.pq, after⟩)
    (moved : (getCurrentEpoch after).toNat = (getCurrentEpoch x).toNat + 1) {R N : Nat}
    (subsetRises : ∀ attestingSet : AttestingSet preset,
      getAttestingSet after (by decide) (getCurrentEpoch after) = .ok attestingSet →
      ∀ S ⊆ attestingSet.core.data.toList.toFinset,
        stake (fun v => balanceAt after v.toNat) S ≤ stake (fun v => balanceAt x v.toNat) S + R)
    (T : Finset ValidatorIndex) (small : T.card ≤ N) :
    stake (fun v => balanceAt after v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) ∩ T) ≤
      topStake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N + R := by
  classical
  have epochAfter : getCurrentEpoch x + 1 = getCurrentEpoch after := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one,
      Nat.mod_eq_of_lt (moved ▸ (getCurrentEpoch after).toNat_lt)]
    omega)
  have sameSet := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch after) lookahead
    three toAfter (Nat.le_refl _) (Nat.le_refl _) moved (Nat.le_succ_of_le (Nat.le_of_eq moved))
  rw [epochAfter]
  cases readX : getAttestingSet x (by decide) (getCurrentEpoch after) with
  | error _ =>
    have empty : Models.Network.heldCore (by decide) x (getCurrentEpoch after) = ∅ := by
      unfold Models.Network.heldCore
      rw [readX]
    rw [empty]
    simp [stake]
  | ok attestingSet =>
    have readAfter : getAttestingSet after (by decide) (getCurrentEpoch after) = .ok attestingSet :=
      sameSet.trans readX
    rw [Models.Network.heldCore_of_ok readX]
    have rise := subsetRises attestingSet readAfter (attestingSet.core.data.toList.toFinset ∩ T)
      Finset.inter_subset_left
    have top := stake_le_topStake (w := fun v => balanceAt x v.toNat)
      (C := attestingSet.core.data.toList.toFinset)
      (S := attestingSet.core.data.toList.toFinset ∩ T)
      Finset.inter_subset_left ((Finset.card_le_card Finset.inter_subset_right).trans small)
    omega

end EthLib.Consensus
