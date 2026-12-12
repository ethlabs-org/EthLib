module

public import EthLib.Cryptography.Proofs.Bls.Fp2
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Proofs: `Fp2` as a field built in Mathlib

`Fp2` is isomorphic, as a ring, to `AdjoinRoot (X^2 + 1)` over `ZMod p`, with `i` sent to the root.

So it is isomorphic, as a ring, to Mathlib's `GaloisField p 2`, the field of `p^2` elements.

`X^2 + 1` is irreducible over `ZMod p`, since `p` is 3 modulo 4 and so `-1` is not a square.
-/

public section

namespace EthLib.Cryptography.Bls.Fp2

open Polynomial

open scoped Fp

/-- `X^2 + 1` is irreducible over `ZMod p`, since `-1` is not a square modulo `p`. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x root => ?_
  · rw [show (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) = X ^ 2 + C 1 by simp, natDegree_X_pow_add_C]
    decide
  · -- A root would make `-1` a square, and `p` is 3 modulo 4.
    have square : IsSquare (-1 : ZMod Fp.modulus) :=
      ⟨x, by simp [sq] at root; linear_combination -root⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp square) (by decide)

/-- The field structure of `AdjoinRoot (X^2 + 1)`, for the construction below only. -/
local instance : Fact (Irreducible (X ^ 2 + 1 : (ZMod Fp.modulus)[X])) := ⟨irreducible_X_sq_add_one⟩

/-- The embedding of `ZMod p` into `Fp2`, through `Fp`, as a ring map. -/
private def ofZModHom : ZMod Fp.modulus →+* Fp2 where
  toFun z := ofFp (Fp.toZMod.symm z)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

/-- An element is `c0 + c1 i`. -/
private theorem eq_ofFp_add_ofFp_mul_i (a : Fp2) : a = ofFp a.c0 + ofFp a.c1 * i := by
  ext <;> simp

/-- The ring map from `AdjoinRoot (X^2 + 1)` to `Fp2` that sends the root to `i`. -/
private noncomputable def ofAdjoinRoot : AdjoinRoot (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) →+* Fp2 :=
  AdjoinRoot.lift ofZModHom i (by
    rw [eval₂_add, eval₂_X_pow, eval₂_one, sq, i_sq, neg_add_cancel])

private theorem ofAdjoinRoot_bijective : Function.Bijective ofAdjoinRoot := by
  refine ⟨ofAdjoinRoot.injective, fun a => ⟨AdjoinRoot.of _ (Fp.toZMod a.c0) +
    AdjoinRoot.of _ (Fp.toZMod a.c1) * AdjoinRoot.root _, ?_⟩⟩
  rw [eq_ofFp_add_ofFp_mul_i a]
  simp [ofAdjoinRoot, AdjoinRoot.lift_of, AdjoinRoot.lift_root, ofZModHom]

/-- `Fp2` is isomorphic as a ring to `AdjoinRoot (X^2 + 1)` over `ZMod p`. -/
noncomputable def equivAdjoinRoot : Fp2 ≃+* AdjoinRoot (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) :=
  (RingEquiv.ofBijective ofAdjoinRoot ofAdjoinRoot_bijective).symm

/-- The isomorphism sends `i` to the root of `X^2 + 1`. -/
theorem equivAdjoinRoot_i : equivAdjoinRoot i = AdjoinRoot.root _ := by
  rw [equivAdjoinRoot, RingEquiv.symm_apply_eq]
  simp [ofAdjoinRoot, AdjoinRoot.lift_root]

/-- The isomorphism sends an element of `Fp` to its residue in `ZMod p`. -/
theorem equivAdjoinRoot_ofFp (x : Fp) :
    equivAdjoinRoot (ofFp x) = AdjoinRoot.of _ (Fp.toZMod x) := by
  rw [equivAdjoinRoot, RingEquiv.symm_apply_eq]
  simp [ofAdjoinRoot, AdjoinRoot.lift_of, ofZModHom]

/-- `AdjoinRoot (X^2 + 1)` over `ZMod p` has `p^2` elements. -/
private theorem card_adjoinRoot : Nat.card (AdjoinRoot (X ^ 2 + 1 : (ZMod Fp.modulus)[X])) =
    Fp.modulus ^ 2 := by
  have monic : (X ^ 2 + 1 : (ZMod Fp.modulus)[X]).Monic := by
    rw [show (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) = X ^ 2 + C 1 by simp]
    exact monic_X_pow_add_C _ two_ne_zero
  have : Module.Finite (ZMod Fp.modulus) (AdjoinRoot (X ^ 2 + 1 : (ZMod Fp.modulus)[X])) :=
    (AdjoinRoot.powerBasis monic.ne_zero).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod Fp.modulus), Nat.card_zmod,
    (AdjoinRoot.powerBasis monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    show (X ^ 2 + 1 : (ZMod Fp.modulus)[X]) = X ^ 2 + C 1 by simp, natDegree_X_pow_add_C]

/-- `Fp2` is isomorphic as a ring to Mathlib's `GaloisField p 2`. -/
noncomputable def equivGaloisField : Fp2 ≃+* GaloisField Fp.modulus 2 :=
  equivAdjoinRoot.trans (GaloisField.algEquivGaloisField Fp.modulus 2 card_adjoinRoot).toRingEquiv

/-- The isomorphism sends an element of `Fp` to its residue in the prime field of `GaloisField`. -/
theorem equivGaloisField_ofFp (x : Fp) :
    equivGaloisField (ofFp x) = algebraMap (ZMod Fp.modulus) _ (Fp.toZMod x) := by
  rw [equivGaloisField, RingEquiv.trans_apply, equivAdjoinRoot_ofFp]
  exact (GaloisField.algEquivGaloisField Fp.modulus 2 card_adjoinRoot).commutes (Fp.toZMod x)

/-- The isomorphism sends `i` to a square root of `-1`. -/
theorem equivGaloisField_i_mul_self : equivGaloisField i * equivGaloisField i = -1 := by
  rw [← _root_.map_mul equivGaloisField, i_sq, _root_.map_neg, _root_.map_one]

end EthLib.Cryptography.Bls.Fp2
