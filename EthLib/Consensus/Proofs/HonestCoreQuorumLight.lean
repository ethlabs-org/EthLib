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

end EthLib.Consensus
