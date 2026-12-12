module

public import EthLib.Cryptography.Bls.MapToCurve
public import EthLib.Cryptography.Proofs.Bls.Compress
public import EthLib.Cryptography.Proofs.Bls.HashToCurve
public import EthLib.Cryptography.Proofs.Models.Rfc9380G1

/-!
# Proofs: the map to `G1` reaches the curve, and its SSWU map is RFC 9380's

Sources: RFC 9380 §4.1, §6.6.2, §6.6.3, §8.8.1 and Appendix E.2.

The SSWU map always finds a square root, so it never fails.

Its output lies on `E' : y^2 = x^3 + A' * x + B'`.

Read in `ZMod p`, it is the point of a model of the SSWU map of §8.8.1, for every square root.

The 11-isogeny sends a point of `E'` to a valid point of `E : y^2 = x^3 + 4`, the curve of `G1`.

A polynomial identity of degree 63 shows this, and the kernel checks it on the coefficient lists.

At a pole of the isogeny, the map returns the identity point, which is valid too.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.MapToCurve

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Models
open scoped EthLib.Cryptography.Bls.Fp

local notation "F" => ZMod Fp.modulus

/-- A field element of the specification, seen in Mathlib's `ZMod p`. -/
private abbrev toF (a : Fp) : F := Fp.toZMod a

/-! ## The SSWU map to `E'` -/

/-- The right-hand side `g(x) = x^3 + A' * x + B'` of `E'`. -/
private def g {K : Type} [BaseField K] (x : K) : K := x * x * x + Aprime * x + Bprime

/-- The first candidate `x1` of the SSWU map. -/
private def x1 {K : Type} [BaseField K] (u : K) : K :=
  if BaseField.isZero (Z * (u * u) * (Z * (u * u)) + Z * (u * u)) then
    Bprime * BaseField.inverse (Z * Aprime)
  else (-Bprime * BaseField.inverse Aprime) *
    (BaseField.one + BaseField.inverse (Z * (u * u) * (Z * (u * u)) + Z * (u * u)))

/-- A square root of `-Z = -11`. -/
private def sqrtNegZ : Fp :=
  Fp.ofNat (0x4610e003bd3ac94dfa9246c390d7a78942602029175a4ca * 2 ^ 192 +
    0x366d601f33f3946e3ed39794735c38315d874bc1d70637c3)

private theorem sqrtNegZ_sq : toF sqrtNegZ * toF sqrtNegZ = -toF Z := by
  have h : sqrtNegZ * sqrtNegZ = -Z := by decide_eq_at_model [sqrtNegZ, Z]
  unfold toF
  rw [← Fp.toZMod_mul, ← Fp.toZMod_neg, h]

private theorem aprime_ne_zero : toF Aprime ≠ 0 := fun h =>
  (show Aprime ≠ (0 : Fp) by decide_eq_at_model [Aprime])
    (Fp.toZMod_inj.mp (h.trans Fp.toZMod_zero.symm))

-- At the exceptional `u`, the map takes `x1 = B' / (Z * A')`, and `g(x1)` is a square.
private theorem sqrt_exceptional_ok :
    (Fp.sqrt (g (Bprime * BaseField.inverse (Z * Aprime)))).isOk = true := by
  rw [Fp.sqrt_isOk_eq]
  simp only [g, Z, Aprime, Bprime, Fp.baseField_ofNat, Fp.baseField_inverse, Fp.toModel_add,
    Fp.toModel_mul, Fp.toModel_inverse, Fp.toModel_ofNat]
  decide +kernel

/-- `g(t * x1) = t^3 * g(x1)` when `x1 = (-B' / A') * (1 + 1 / (t^2 + t))`. -/
private theorem g_mul (t : F) (ht : t * t + t ≠ 0) :
    let x := (-toF Bprime * (toF Aprime)⁻¹) * (1 + (t * t + t)⁻¹)
    (t * x) * (t * x) * (t * x) + toF Aprime * (t * x) + toF Bprime =
      t * t * t * (x * x * x + toF Aprime * x + toF Bprime) := by
  intro x
  have hd : (t * t + t) * (t * t + t)⁻¹ = 1 := mul_inv_cancel₀ ht
  have ha : toF Aprime * (toF Aprime)⁻¹ = 1 := mul_inv_cancel₀ aprime_ne_zero
  linear_combination
    toF Bprime * toF Aprime * (toF Aprime)⁻¹ * (t - 1) * hd + toF Bprime * (t * t * t - 1) * ha

-- With `c^2 = -z` and `s^2 = -g`, the product `c * z * u^3 * s` squares to `(z * u^2)^3 * g`.
private theorem sq_witness {c z u s gx : F} (hc : c * c = -z) (hs : s * s = -gx) :
    (c * z * (u * u * u) * s) * (c * z * (u * u * u) * s) =
      (z * (u * u)) * (z * (u * u)) * (z * (u * u)) * gx := by
  linear_combination z ^ 2 * u ^ 6 * s ^ 2 * hc - z ^ 3 * u ^ 6 * hs

/-- `g(x1)` or `g(Z * u^2 * x1)` is a square, so the map takes a square root of one of them. -/
private theorem sqrt_ok (u : Fp) :
    ∃ c, Fp.sqrt (g (if (Fp.sqrt (g (x1 u))).isOk then x1 u else Z * (u * u) * x1 u)) = .ok c := by
  by_cases hok : (Fp.sqrt (g (x1 u))).isOk = true
  · rw [ite_eq_left hok]
    cases hs : Fp.sqrt (g (x1 u)) with
    | ok c => exact ⟨c, rfl⟩
    | error e => rw [hs] at hok; cases hok
  rw [ite_eq_right hok]
  have hden : BaseField.isZero (Z * (u * u) * (Z * (u * u)) + Z * (u * u)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    apply hok
    rw [x1, ite_eq_left hz]
    exact sqrt_exceptional_ok
  -- `g(x1)` is not a square, so `-g(x1)` is one.
  rcases HashToCurve.sq_or_neg_sq (g (x1 u)) with hs | hs
  · exact absurd (by rw [Fp.sqrt_complete hs]; rfl) hok
  have hne : toF (Z * (u * u)) * toF (Z * (u * u)) + toF (Z * (u * u)) ≠ 0 := fun h => by
    have h' : BaseField.isZero (Z * (u * u) * (Z * (u * u)) + Z * (u * u)) = true := by
      rw [Fp.baseField_isZero, G1.isZero_iff]
      simp only [toF] at h
      push_toZMod at h ⊢
      exact h
    rw [hden] at h'
    cases h'
  have hx1 : x1 u = (-Bprime * (Aprime : Fp).inverse) *
      (Fp.one + (Z * (u * u) * (Z * (u * u)) + Z * (u * u)).inverse) := by
    rw [x1, ite_eq_right (Bool.ne_true_of_eq_false hden), Fp.baseField_inverse,
      Fp.baseField_inverse, Fp.baseField_one, Fp.one_def]
  have hg : toF (g (Z * (u * u) * x1 u)) =
      toF (Z * (u * u)) * toF (Z * (u * u)) * toF (Z * (u * u)) * toF (g (x1 u)) := by
    have h := g_mul (toF (Z * (u * u))) hne
    rw [hx1]
    simp only [toF, g, Fp.toZMod_add, Fp.toZMod_mul, Fp.toZMod_neg, Fp.toZMod_inverse,
      Fp.one_def, Fp.toZMod_one] at h ⊢
    linear_combination h
  refine ⟨_, Fp.sqrt_complete (b := sqrtNegZ * Z * (u * u * u) *
    Fp.powNat (g (x1 u)) ((Fp.modulus + 1) / 4)) ?_⟩
  have hs' := congrArg Fp.toZMod hs
  push_toZMod at hs'
  have h := sq_witness (c := toF sqrtNegZ) (z := toF Z) (u := toF u)
    (s := toF (Fp.powNat (g (x1 u)) ((Fp.modulus + 1) / 4))) (gx := toF (g (x1 u)))
    sqrtNegZ_sq hs'
  apply Fp.toZMod.injective
  simp only [toF] at h hg
  push_toZMod at h hg ⊢
  linear_combination h - hg

/-- The square root of the base field succeeds exactly when the one of `Fp` does. -/
private theorem isSome_baseField_sqrt (a : Fp) : (BaseField.sqrt a).isSome = (Fp.sqrt a).isOk := by
  rw [Fp.baseField_sqrt]
  cases Fp.sqrt a <;> rfl

/-- The SSWU map succeeds when its last square root does, over any base field. -/
private theorem simpleSwuG1_ok_of {K : Type} [BaseField K] (u : K)
    (h : ∃ c, BaseField.sqrt (g (if (BaseField.sqrt (g (x1 u))).isSome then x1 u
      else Z * (u * u) * x1 u)) = some c) :
    ∃ p, simpleSwuG1 u = .ok p := by
  obtain ⟨c, hc⟩ := h
  revert hc
  unfold simpleSwuG1 g x1
  intro hc
  dsimp only
  rw [hc]
  exact ⟨_, rfl⟩

/-- The SSWU map succeeds on every input (RFC 9380 §6.6.2). -/
theorem simpleSwuG1_ok (u : Fp) : ∃ p, simpleSwuG1 u = .ok p := by
  refine simpleSwuG1_ok_of u ?_
  obtain ⟨c, hc⟩ := sqrt_ok u
  rw [isSome_baseField_sqrt]
  exact ⟨c, by rw [Fp.baseField_sqrt, hc]; rfl⟩

/-- Every output `(x, y)` of the SSWU map lies on the curve, over any base field.

It assumes that every root the square root returns squares to its input.

It also assumes that a negation does not change a square. -/
private theorem simpleSwuG1_curve_eq_of {K : Type} [BaseField K] {u : K} {p : K × K}
    (hsqrt : ∀ {a c : K}, BaseField.sqrt a = some c → c * c = a)
    (hneg : ∀ y : K, -y * -y = y * y) (h : simpleSwuG1 u = .ok p) :
    p.2 * p.2 = p.1 * p.1 * p.1 + Aprime * p.1 + Bprime := by
  revert h
  unfold simpleSwuG1
  extract_lets zu2 den x1 gx1 x2 x
  intro h
  split at h
  · rename_i y hy
    cases h
    -- The sign of `y` does not change its square.
    refine Eq.trans ?_ (hsqrt hy)
    split
    · rfl
    · exact hneg y
  · cases h

/-- Every output `(x, y)` of the SSWU map lies on `E' : y^2 = x^3 + A' * x + B'`. -/
theorem simpleSwuG1_curve_eq {u : Fp} {p : Fp × Fp} (h : simpleSwuG1 u = .ok p) :
    p.2 * p.2 = p.1 * p.1 * p.1 + Aprime * p.1 + Bprime :=
  simpleSwuG1_curve_eq_of Fp.baseField_sqrt_mul_self (fun y => neg_mul_neg y y) h

/-! ## The SSWU map is the model of RFC 9380

The point is read in `ZMod p`, the field of RFC 9380 §8.8.1 itself.
-/

/-- `Z` is the `Z = 11` of RFC 9380 §8.8.1. -/
theorem Z_eq_spec : Fp.toZMod (Z : Fp) = Rfc9380G1.z := by
  rw [Z, Fp.baseField_ofNat, Fp.toZMod_ofNat, Rfc9380G1.z, Nat.cast_ofNat]

/-- `A'` is the `A'` that RFC 9380 §8.8.1 prints. -/
theorem Aprime_eq_spec : Fp.toZMod (Aprime : Fp) = Rfc9380G1.aPrime := by
  rw [Aprime, Fp.baseField_ofNat, Fp.toZMod_ofNat, Rfc9380G1.aPrime, Nat.cast_ofNat]

/-- `B'` is the `B'` that RFC 9380 §8.8.1 prints. -/
theorem Bprime_eq_spec : Fp.toZMod (Bprime : Fp) = Rfc9380G1.bPrime := by
  rw [Bprime, Fp.baseField_ofNat, Fp.toZMod_ofNat, Rfc9380G1.bPrime, Nat.cast_ofNat]

/-- `A'` of RFC 9380 §8.8.1 is not 0 modulo `p`, as §6.6.2 asks of `A`. -/
theorem aPrime_ne_zero : (Rfc9380G1.aPrime : F) ≠ 0 := by
  rw [← Aprime_eq_spec]
  exact aprime_ne_zero

/-- `B'` of RFC 9380 §8.8.1 is not 0 modulo `p`, as §6.6.2 asks of `B`. -/
theorem bPrime_ne_zero : (Rfc9380G1.bPrime : F) ≠ 0 := by
  rw [← Bprime_eq_spec]
  exact fun h => (show Bprime ≠ (0 : Fp) by decide_eq_at_model [Bprime])
    (Fp.toZMod_inj.mp (h.trans Fp.toZMod_zero.symm))

/-- `Z = 11` is not a square modulo `p`, one of the two RFC 9380 §6.6.2 conditions the proof uses.

`-Z` is a square, so a root of `Z` would make `-1` a square, which `p ≡ 3 (mod 4)` rules out. -/
theorem Z_not_isSquare : ¬IsSquare (Rfc9380G1.z : F) := by
  rw [← Z_eq_spec]
  rintro ⟨r, hr⟩
  have hZ : Fp.toZMod Z ≠ 0 := fun h =>
    (show Z ≠ (0 : Fp) by decide_eq_at_model [Z]) (Fp.toZMod_inj.mp (h.trans Fp.toZMod_zero.symm))
  have hr0 : r ≠ 0 := fun h => hZ (hr.trans (by rw [h, mul_zero]))
  -- The quotient of the root of `-Z` by `r` squares to `-1`.
  apply Cryptography.Fp2.zmod_mul_self_ne_neg_one (p := Fp.modulus) (by decide)
    (Fp.toZMod sqrtNegZ / r)
  field_simp
  linear_combination sqrtNegZ_sq - hr

/-- `g` of the map is the model's `g`, in `ZMod p`. -/
private theorem toZMod_g (x : Fp) :
    Fp.toZMod (g x) =
      Rfc9380Sswu.g (Fp.toZMod Aprime) (Fp.toZMod Bprime) (Fp.toZMod x) := by
  simp only [g, Rfc9380Sswu.g]
  push_toZMod
  ring

/-- `g(B' / (Z A'))` is a square modulo `p`, the other RFC 9380 §6.6.2 condition the proof uses. -/
theorem isSquare_g_exceptional :
    IsSquare (Rfc9380Sswu.g (Rfc9380G1.aPrime : F) Rfc9380G1.bPrime
      (Rfc9380G1.bPrime / (Rfc9380G1.z * Rfc9380G1.aPrime))) := by
  rw [← Aprime_eq_spec, ← Bprime_eq_spec, ← Z_eq_spec]
  have ok := sqrt_exceptional_ok
  cases root : Fp.sqrt (g (Bprime * BaseField.inverse (Z * Aprime))) with
  | error e => rw [root] at ok; cases ok
  | ok c =>
    -- The root of the library squares to `g` there, and so does its image in `ZMod p`.
    have square := congrArg Fp.toZMod (Fp.sqrt_ok root)
    rw [Fp.toZMod_mul, toZMod_g, Fp.toZMod_mul, Fp.baseField_inverse, Fp.toZMod_inverse,
      Fp.toZMod_mul, ← div_eq_mul_inv] at square
    exact ⟨Fp.toZMod c, square.symm⟩

/-- The first abscissa of the map is the model's `x1`, RFC 9380 §6.6.2 steps 1 to 3. -/
private theorem toZMod_x1 (u : Fp) :
    Fp.toZMod (x1 u) =
      Rfc9380Sswu.x1 (Fp.toZMod Aprime) (Fp.toZMod Bprime) (Fp.toZMod Z) (Fp.toZMod u) := by
  have denominator : Fp.toZMod (Z * (u * u) * (Z * (u * u)) + Z * (u * u)) =
      Fp.toZMod Z ^ 2 * Fp.toZMod u ^ 4 + Fp.toZMod Z * Fp.toZMod u ^ 2 := by
    push_toZMod
    ring
  unfold x1 Rfc9380Sswu.x1
  dsimp only
  rw [← denominator]
  by_cases zero : Fp.toZMod (Z * (u * u) * (Z * (u * u)) + Z * (u * u)) = 0
  · rw [ite_eq_left (by rw [Fp.baseField_isZero, G1.isZero_iff]; exact zero),
      ite_eq_left (by rw [zero, inv_zero])]
    simp only [Fp.baseField_inverse, Fp.toZMod_inverse, Fp.toZMod_mul, div_eq_mul_inv]
  · rw [ite_eq_right (fun isZero => zero (by rwa [Fp.baseField_isZero, G1.isZero_iff] at isZero)),
      ite_eq_right (inv_ne_zero zero)]
    simp only [Fp.baseField_inverse, Fp.baseField_one, Fp.toZMod_inverse, Fp.toZMod_mul,
      Fp.toZMod_add, Fp.toZMod_neg, Fp.toZMod_one, div_eq_mul_inv]

/-- The square root of the base field succeeds exactly on the squares of `ZMod p`. -/
private theorem isSome_sqrt_iff (a : Fp) :
    (BaseField.sqrt a).isSome = true ↔ IsSquare (Fp.toZMod a) := by
  constructor
  · intro isSome
    obtain ⟨c, root⟩ := Option.isSome_iff_exists.mp isSome
    exact ⟨Fp.toZMod c, by rw [← Fp.toZMod_mul, Fp.baseField_sqrt_mul_self root]⟩
  · rintro ⟨r, square⟩
    have root : Fp.toZMod.symm r * Fp.toZMod.symm r = a :=
      Fp.toZMod.injective (by rw [Fp.toZMod_mul, RingEquiv.apply_symm_apply, square])
    rw [Fp.baseField_sqrt_complete root]
    rfl

/-- A call of the map that succeeds returns the abscissa `x` it chose, and a value at `g(x)`.

The abscissa is `x1 u` when `sqrt` succeeds on `g(x1 u)`, and `Z u^2 x1 u` otherwise.

The ordinate is the selected value `y` of `sqrt` at `g(x)` or its negation, as `sgn0 u` picks.

It holds over any base field.

Whether the value squares to its input is a separate property of the square-root operation. -/
private theorem simpleSwuG1_eq_ok {K : Type} [BaseField K] {u : K} {point : K × K}
    (ok : simpleSwuG1 u = .ok point) :
    ∃ x y, x = (if (BaseField.sqrt (g (x1 u))).isSome then x1 u else Z * (u * u) * x1 u) ∧
      BaseField.sqrt (g x) = some y ∧
      point = (x, if BaseField.sgn0 u = BaseField.sgn0 y then y else -y) := by
  revert ok
  unfold simpleSwuG1 g x1
  intro ok
  dsimp only at ok ⊢
  split at ok
  · rename_i y root
    cases ok
    exact ⟨_, y, rfl, root, rfl⟩
  · cases ok

/-- A square root of `ZMod p` that the model can use: the library's, and 0 off the squares. -/
private noncomputable def sqrtOrZero (a : F) : F :=
  Fp.toZMod ((BaseField.sqrt (Fp.toZMod.symm a)).getD 0)

/-- At the image of an element with a root, the root of the model is the image of that root. -/
private theorem sqrtOrZero_toZMod {a y : Fp} (root : BaseField.sqrt a = some y) :
    sqrtOrZero (Fp.toZMod a) = Fp.toZMod y := by
  rw [sqrtOrZero, RingEquiv.symm_apply_apply, root, Option.getD_some]

/-- On a square, the root squares back. -/
private theorem sqrtOrZero_mul_self {a : F} (square : IsSquare a) :
    sqrtOrZero a * sqrtOrZero a = a := by
  have image : Fp.toZMod (Fp.toZMod.symm a) = a := RingEquiv.apply_symm_apply _ a
  obtain ⟨y, root⟩ :=
    Option.isSome_iff_exists.mp ((isSome_sqrt_iff (Fp.toZMod.symm a)).mpr (image.symm ▸ square))
  have value := sqrtOrZero_toZMod root
  rw [image] at value
  rw [value, ← Fp.toZMod_mul, Fp.baseField_sqrt_mul_self root, image]

/-- The map gives the point of the model in `ZMod p`, with the library's square root. -/
private theorem simpleSwuG1_eq_map (u : Fp) :
    (fun point => (Fp.toZMod point.1, Fp.toZMod point.2)) <$> simpleSwuG1 u =
      .ok (Rfc9380Sswu.map sqrtOrZero Rfc9380Sswu.sgn0Fp (Fp.toZMod Aprime) (Fp.toZMod Bprime)
        (Fp.toZMod Z) (Fp.toZMod u)) := by
  obtain ⟨point, ok⟩ := simpleSwuG1_ok u
  obtain ⟨chosen, y, chosenEq, root, rfl⟩ := simpleSwuG1_eq_ok ok
  -- Both take `x1` when `g(x1)` is a square, and `x2 = Z u^2 x1` otherwise.
  have abscissa :
      Fp.toZMod chosen =
        Rfc9380Sswu.x (Fp.toZMod Aprime) (Fp.toZMod Bprime) (Fp.toZMod Z) (Fp.toZMod u) := by
    rw [chosenEq, Rfc9380Sswu.x, Rfc9380Sswu.x2, ← toZMod_x1, ← toZMod_g]
    by_cases isSome : (BaseField.sqrt (g (x1 u))).isSome = true
    · rw [ite_eq_left isSome, ite_eq_left ((isSome_sqrt_iff _).mp isSome)]
    · rw [ite_eq_right isSome, ite_eq_right (mt (isSome_sqrt_iff _).mpr isSome), Fp.toZMod_mul,
        Fp.toZMod_mul, Fp.toZMod_mul, pow_two]
  -- The two signs agree, since both read the parity of the representative below `p`.
  have sign : ∀ a : Fp, BaseField.sgn0 a = Rfc9380Sswu.sgn0Fp (Fp.toZMod a) := fun a => by
    rw [Fp.baseField_sgn0, Fp.val_eq]
    rfl
  rw [ok, Except.map_ok]
  -- The root of the model at `g(x)` is the image of the root that the map took.
  have rootEq := sqrtOrZero_toZMod root
  rw [toZMod_g, abscissa] at rootEq
  refine congrArg Except.ok (Prod.ext abscissa ?_)
  rw [apply_ite Fp.toZMod, Fp.toZMod_neg, sign u, sign y, ← rootEq]
  rfl

/-- The SSWU map gives the point of the model of RFC 9380 §8.8.1, for every choice of square root.

The point is read in `ZMod p`.

Assume `sqrt` returns a root of each square of `ZMod p`.

The two RFC conditions used by the proof hold for `E'`.

So the model's point does not depend on the root. -/
theorem simpleSwuG1_eq_map_rfc {sqrt : F → F} (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    (u : Fp) :
    (fun point => (Fp.toZMod point.1, Fp.toZMod point.2)) <$> simpleSwuG1 u =
      .ok (Rfc9380G1.simpleSwu sqrt (Fp.toZMod u)) := by
  rw [simpleSwuG1_eq_map, Aprime_eq_spec, Bprime_eq_spec, Z_eq_spec, Rfc9380G1.simpleSwu,
    Rfc9380Sswu.map_eq_of_sqrt hsqrt (fun _ square => sqrtOrZero_mul_self square)
      Rfc9380Sswu.sgn0Fp (fun _ nonzero => Rfc9380Sswu.sgn0Fp_neg_ne (by decide) nonzero)
      Z_not_isSquare isSquare_g_exceptional]

/-- The model's pair lies on `E'`, for the BLS12-381 modulus and a `sqrt` that squares back.

Assume `sqrt` returns a root of each square of `ZMod p`. -/
theorem simpleSwu_mul_self {sqrt : F → F} (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    (u : F) :
    (Rfc9380G1.simpleSwu sqrt u).2 * (Rfc9380G1.simpleSwu sqrt u).2 =
      Rfc9380Sswu.g Rfc9380G1.aPrime Rfc9380G1.bPrime (Rfc9380G1.simpleSwu sqrt u).1 :=
  Rfc9380Sswu.map_mul_self hsqrt _ Z_not_isSquare isSquare_g_exceptional u

/-! ## Polynomials as coefficient lists, lowest degree first

These lists serve only to check the isogeny identity, over any commutative ring.
-/

namespace ListPoly

variable {R : Type*} [CommRing R]

/-- The value at `x` of the polynomial with coefficients `l`, by Horner's rule. -/
private def eval (l : List R) (x : R) : R := l.foldr (fun c acc => c + x * acc) 0

/-- The sum of two polynomials. -/
private def add : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- The product of two polynomials. -/
private def mul : List R → List R → List R
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

@[simp] private theorem eval_nil (x : R) : eval [] x = 0 := rfl

@[simp] private theorem eval_cons (a : R) (l : List R) (x : R) :
    eval (a :: l) x = a + x * eval l x := rfl

private theorem eval_add (p q : List R) (x : R) : eval (add p q) x = eval p x + eval q x := by
  induction p, q using add.induct with
  | case1 q => simp [add]
  | case2 p hp => cases p <;> simp_all [add]
  | case3 a p b q ih => rw [add, eval_cons, ih, eval_cons, eval_cons]; ring

private theorem eval_map_mul (a : R) (q : List R) (x : R) :
    eval (q.map (a * ·)) x = a * eval q x := by
  induction q with
  | nil => simp
  | cons b q ih => rw [List.map_cons, eval_cons, ih, eval_cons]; ring

private theorem eval_mul (p q : List R) (x : R) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => rw [mul, eval_add, eval_map_mul, eval_cons, ih, eval_cons]; ring

private theorem eval_append (p q : List R) (x : R) :
    eval (p ++ q) x = eval p x + x ^ p.length * eval q x := by
  induction p with
  | nil => simp
  | cons a p ih => rw [List.cons_append, eval_cons, ih, eval_cons, List.length_cons]; ring

end ListPoly

open ListPoly

/-! ## The isogeny identity -/

/-- A coefficient list of the specification, seen in Mathlib's `ZMod p`. -/
private def toFs (l : List Fp) : List F := l.map toF

/-- A constant of the specification is the cast of its integer. -/
private theorem toF_ofNat (n : Nat) : toF (BaseField.ofNat n) = (n : F) := Fp.toZMod_ofNat n

-- The map to `ZMod p` sends the Horner value of a coefficient list to that of the mapped list.
private theorem toZMod_evaluate (l : List Fp) (x : Fp) :
    Fp.toZMod (evaluate l x) = eval (toFs l) (Fp.toZMod x) := by
  induction l with
  | nil => simp only [evaluate, toFs, List.foldr_nil, List.map_nil, eval_nil,
      Fp.baseField_zero, Fp.toZMod_zero]
  | cons a l ih =>
    simp only [evaluate, toFs, List.foldr_cons, List.map_cons, eval_cons, Fp.toZMod_add,
      Fp.toZMod_mul] at ih ⊢
    rw [ih]

-- The kernel multiplies the coefficient lists: about 5 s and 1.5 GB.
private theorem coefficients_eq :
    mul [toF Bprime, toF Aprime, 0, 1]
        (mul (mul (toFs K3) (toFs K3))
          (mul (toFs K2 ++ [1]) (mul (toFs K2 ++ [1]) (toFs K2 ++ [1])))) =
      add (mul (mul (toFs K1) (mul (toFs K1) (toFs K1)))
          (mul (toFs K4 ++ [1]) (toFs K4 ++ [1])))
        (mul [4] (mul (mul (toFs K2 ++ [1]) (mul (toFs K2 ++ [1]) (toFs K2 ++ [1])))
          (mul (toFs K4 ++ [1]) (toFs K4 ++ [1])))) := by
  -- The coefficients become casts of integers, so the kernel computes only in `ZMod p`.
  simp only [toFs, K1, K2, K3, K4, List.map_cons, List.map_nil, Aprime, Bprime, toF_ofNat,
    k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11, k2_0, k2_1, k2_2,
    k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7,
    k3_8, k3_9, k3_10, k3_11, k3_12, k3_13, k3_14, k3_15, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5,
    k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, k4_12, k4_13, k4_14]
  exact of_decide_eq_true (inst := instDecidableEqList _ _) (by decide +kernel)

private theorem eval_monic (l : List F) (x : F) :
    eval (l ++ [1]) x = eval l x + x ^ l.length := by
  rw [eval_append, eval_cons, eval_nil]
  ring

/-- `g(x) * y_num^2 * x_den^3 = x_num^3 * y_den^2 + 4 * x_den^3 * y_den^2` for every `x`.

With `y^2 = g(x)`, it is the equation of `E` at the image point. -/
private theorem isogeny_identity (x : F) :
    (x * x * x + toF Aprime * x + toF Bprime) * eval (toFs K3) x ^ 2 *
        (eval (toFs K2) x + x ^ 10) ^ 3 =
      eval (toFs K1) x ^ 3 * (eval (toFs K4) x + x ^ 15) ^ 2 +
        4 * (eval (toFs K2) x + x ^ 10) ^ 3 * (eval (toFs K4) x + x ^ 15) ^ 2 := by
  have hk2 : (toFs K2).length = 10 := rfl
  have hk4 : (toFs K4).length = 15 := rfl
  have hl := congrArg (fun l => eval l x) coefficients_eq
  simp only [eval_mul, eval_add, eval_monic, hk2, hk4, eval_cons, eval_nil] at hl
  linear_combination hl

/-! ## Validity -/

-- Off the poles, the image `(x_num / x_den, y * y_num / y_den)` satisfies `Y^2 = X^3 + 4`.
private theorem image_equation {x y : F}
    (hc : y * y = x * x * x + toF Aprime * x + toF Bprime)
    (hxd : eval (toFs K2) x + x ^ 10 ≠ 0) (hyd : eval (toFs K4) x + x ^ 15 ≠ 0) :
    (y * eval (toFs K3) x * (eval (toFs K4) x + x ^ 15)⁻¹) *
        (y * eval (toFs K3) x * (eval (toFs K4) x + x ^ 15)⁻¹) =
      eval (toFs K1) x * (eval (toFs K2) x + x ^ 10)⁻¹ *
        (eval (toFs K1) x * (eval (toFs K2) x + x ^ 10)⁻¹) *
        (eval (toFs K1) x * (eval (toFs K2) x + x ^ 10)⁻¹) + 4 := by
  field_simp
  linear_combination
    eval (toFs K3) x ^ 2 * (eval (toFs K2) x + x ^ 10) ^ 3 * hc + isogeny_identity x

/-- The isogeny sends every point of `E' : y^2 = x^3 + A' * x + B'` to a valid point of `G1`. -/
theorem isoMapG1_valid {x y : Fp} (h : y * y = x * x * x + Aprime * x + Bprime) :
    G1.Valid (isoMapG1 x y) := by
  rw [isoMapG1]
  simp only [Fp.baseField_isZero, Fp.baseField_powNat, Fp.baseField_inverse, Fp.baseField_one]
  by_cases hd : ((evaluate K2 x + Fp.powNat x 10).isZero ||
      (evaluate K4 x + Fp.powNat x 15).isZero) = true
  · rw [ite_eq_left hd]
    exact G1.valid_zero
  · rw [ite_eq_right hd]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hd
    have hne {a : Fp} (ha : a.isZero = false) : Fp.toZMod a ≠ 0 := fun h0 => by
      rw [G1.isZero_iff.mpr h0] at ha
      exact Bool.noConfusion ha
    have hxd := hne hd.1
    have hyd := hne hd.2
    have hc := congrArg Fp.toZMod h
    apply G1.valid_of_affine_eq
    apply Fp.toZMod.injective
    push_toZMod at hxd hyd hc ⊢
    simp only [Fp.toZMod_inverse, Fp.toZMod_add, Fp.toZMod_powNat, toZMod_evaluate] at hxd hyd ⊢
    exact image_equation hc hxd hyd

end EthLib.Cryptography.Bls.MapToCurve
