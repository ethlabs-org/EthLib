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

/-- **The quorum premise at the end of `e + 2`, with the excluded stake read at `x`.**

This is the `e + 2` case of `quorum_of_x`, with `L` in place of `N · M`.

`L` is `top_x(C(e+1), N) + 2R + carry_x + C`.

The excluded core members were in `x`'s core of `e + 1`, or the update at `e` admitted them.

At the update slot the first weigh at most `top_x + R`, and the second at most carry plus churn.

One more rise `R` to `t` covers all of them. -/
theorem quorum_two_epochs_top (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The ring of attesting sets holds three epochs.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run leads from `x` to `t`.
    {x t : BeaconState preset .pq} (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩)
    -- The attesting sets of `x` are within their sizes.
    (sized : AttestingSetsSized config x)
    -- They hold each validator once.
    (nodup : AttestingSetsNodup x)
    -- `t` is two epochs after `x`.
    (two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2)
    {attestingSet : AttestingSet preset}
    -- `t` reads this attesting set for its epoch.
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    -- These are the honest validators.
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {R F N C : Nat}
    -- No honest validator is slashed in the last state.
    (clean : HonestUnslashed honest t)
    -- Between two states of a run from `x`, each part of the core rises by at most `R`.
    --
    -- It asks only of a later state where no honest validator is slashed.
    (subsetRises : ∀ (s u : BeaconState preset .pq),
      Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
      ∀ S ⊆ attestingSet.core.data.toList.toFinset,
        stake (fun v => balanceAt u v.toNat) S ≤ stake (fun v => balanceAt s v.toNat) S + R)
    -- Between the same states, the honest members of the core fall by at most `F`.
    (falls : ∀ (s u : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt u v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    -- The committees of a slot hold at most `N` validators.
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    -- An update of the run in the epoch of `x` admits at most `C` by churn.
    (churns : ∀ mid update : BeaconState preset .pq, Models.Network.Run.UpdateAt run mid update →
      getCurrentEpoch update = getCurrentEpoch x →
      ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C)
    -- The honest members of that core are active two epochs after `x`.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- This is the margin at `x`.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat + C) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N + 2 * R +
            (x.coreEntryBalance (by decide)).toNat + C)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then the honest members outside the committees hold two thirds of the core at `t`.
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  obtain ⟨mid, update, after, input, updateEpoch, readEq, coreEq, same, moved, ⟨toAfter⟩, ⟨post⟩,
    carry⟩ := Run.core_two_epochs lookahead three (Nat.le_refl _) run sized nodup two
  have tEarly : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 := Nat.le_of_eq two
  have afterEarly : (getCurrentEpoch after).toNat ≤ (getCurrentEpoch x).toNat + 2 := by omega
  -- The update's margin, from `x`.
  have netRises : ∀ (s u : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
        stake (fun v => balanceAt u v.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R :=
    fun s u first second early cleanU set readU =>
      rise_of_subsetRise (subsetRises s u first second early cleanU set readU)
  have atUpdate := updateMargin_of_x lookahead three input updateEpoch readEq honest clean
    (S := 2 * ((x.coreEntryBalance (by decide)).toNat + C) + (2 * R + 3 * F + 3 * (
      topStake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
        2 * R + (x.coreEntryBalance (by decide)).toNat + C)))
    netRises falls (by omega)
  have churnLe := churns mid update input updateEpoch
  have activeU := input.active_of_x seedLookahead updateEpoch active
  obtain ⟨-, next, -, -, -, -, -, updated⟩ := input
  have edge : processAttestingSetUpdate config update (by decide) = .ok next := by
    have := EpochStage.action_cases.mp updated
    simpa only [EpochStage.Edge, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte] using this
  have quorum := updateWritten_honestQuorum lookahead edge
    (honest.filter (· ∈ Models.Network.updateRead (by decide) update))
    (fun _ member => (Finset.mem_filter.mp member).2)
    (by rw [readEq]; exact activeU) churnLe
    (2 * R + 3 * F + 3 * (
      topStake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
        2 * R + (x.coreEntryBalance (by decide)).toNat + C))
    (by omega)
  -- The written core is the one `t` reads.
  have epochT : getCurrentEpoch x + 2 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (two ▸ (getCurrentEpoch t).toNat_lt)]
    omega)
  have written : Models.Network.updateWritten config (by decide) update =
      attestingSet.core.data.toList.toFinset := by
    rw [← coreEq, epochT, Models.Network.heldCore_of_ok read]
  have admitted := updateWritten_admitted_le lookahead edge churnLe
  rw [written, readEq] at admitted
  rw [written, ← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same),
    ← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same)] at quorum
  rw [← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same)] at admitted
  -- The excluded stake: members of `x`'s core of `e + 1`, then the admitted.
  have excluded : stake (fun v => balanceAt t v.toNat)
      (attestingSet.core.data.toList.toFinset ∩ (committees.flatMap Array.toList).toFinset) ≤
      (topStake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
        2 * R + (x.coreEntryBalance (by decide)).toNat + C) := by
    have rise := subsetRises after t ⟨toAfter⟩ ⟨post⟩ tEarly clean attestingSet read
      (attestingSet.core.data.toList.toFinset ∩ (committees.flatMap Array.toList).toFinset)
      Finset.inter_subset_left
    have cover :
        attestingSet.core.data.toList.toFinset ∩ (committees.flatMap Array.toList).toFinset ⊆
          ((Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) ∩
              (committees.flatMap Array.toList).toFinset) ∪
            (attestingSet.core.data.toList.toFinset \
              (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) := by
      intro v member
      obtain ⟨inW, inT⟩ := Finset.mem_inter.mp member
      by_cases old : v ∈ (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨old, inT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inW, old⟩)
    have split := (stake_mono (w := fun v => balanceAt after v.toNat) cover).trans
      (stake_union_le _ _)
    have readPart := stake_read_inter_le lookahead three toAfter moved
      (fun set readAfter =>
        subsetRises x after ⟨.nil⟩ ⟨toAfter⟩ afterEarly (clean.of_run post) set readAfter)
      (committees.flatMap Array.toList).toFinset count
    omega
  have sub : honest.filter (· ∈ attestingSet.core.data) ⊆
      attestingSet.core.data.toList.toFinset := by
    intro v member
    simpa using (Finset.mem_filter.mp member).2
  have more : (honest.filter (· ∈ Models.Network.updateRead (by decide) update)).filter
      (· ∈ attestingSet.core.data.toList.toFinset) ⊆
      honest.filter (· ∈ attestingSet.core.data) := by
    intro v member
    simp only [Finset.mem_filter, List.mem_toFinset, Array.mem_toList_iff] at member ⊢
    exact ⟨member.1.1, member.2⟩
  have moreStake := stake_mono (w := fun v => balanceAt after v.toNat) more
  exact quorum_of_margin_excluded sub
    (netRises after t ⟨toAfter⟩ ⟨post⟩ tEarly clean attestingSet read)
    (falls after t ⟨toAfter⟩ ⟨post⟩ tEarly clean attestingSet read) excluded (by omega)

/-- **The honest core quorum of `plausible_liveness_pq` for light cores, from genesis.**

This is `quorum_of_genesis` with the excluded stake read from the source weights.

In place of `N · MAX_EFFECTIVE_BALANCE_IZAR` the margin charges `L`.

`L` is the largest stake of `N` members of `x`'s core of `e + 1`, read at `x`.

It adds two subset rises `R`, the carry at `x` and `coreEntryChurnCap`.

`N` is `⌈(CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH⌉`, read from the configuration.

`subsetRises` bounds the rise of each subset of a core; `rise_of_subsetRise` gives the net form.

`quorum_of_genesis` stays as it is. -/
theorem quorum_of_genesis_top (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex) {R F : Nat}
    (subsetRises : ∀ (s u : BeaconState preset .pq),
      Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
      ∀ S ⊆ attestingSet.core.data.toList.toFinset,
        stake (fun v => balanceAt u v.toNat) S ≤ stake (fun v => balanceAt s v.toNat) S + R)
    (falls : ∀ (s u : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt u v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) + 2 * R +
          (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
  intro t run after within clean attestingSet read committees committeesOk
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have sized : AttestingSetsSized config x := shared.attestingSetsSized_of_lt early
  have count := count_of_run sized t ⟨run⟩ committees committeesOk
  by_cases next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1
  · have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
      omega)
    rw [epochT] at margin
    exact quorum_next_epoch_top lookahead three run next read honest
      (subsetRises x t ⟨.nil⟩ ⟨run⟩ within clean attestingSet read)
      (falls x t ⟨.nil⟩ ⟨run⟩ within clean attestingSet read) count (by omega)
  · have two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2 := by omega
    exact quorum_two_epochs_top lookahead three seedLookahead run sized
      (shared.attestingSetsNodup_of_lt early) two read honest clean subsetRises falls count
      (fun mid update input updateEpoch limit computed =>
        Models.Network.runCoreChurnWithin_of_run caps (Nat.le_refl _) genesis (fun _ => raised)
          shared update (input.within (Nat.le_refl _) updateEpoch) limit computed)
      active margin

end EthLib.Consensus
