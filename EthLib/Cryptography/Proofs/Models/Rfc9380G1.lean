module

public import EthLib.Cryptography.Proofs.Models.Rfc9380Sswu

/-!
# The map to `E'` of BLS12-381 G1 as RFC 9380 writes it

The model follows the suite of [RFC 9380 §8.8.1][suite], which maps to a curve `E'` first.

It is the simplified SWU map of §6.6.2 with `A'`, `B'` and `Z` as printed, and `sgn0` for `m = 1`.

It imports nothing from the implementation.

The 11-isogeny of Appendix E.2, from `E'` to the curve of G1, is not part of this model.

[suite]: https://www.rfc-editor.org/rfc/rfc9380#section-8.8.1
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc9380G1

variable {F : Type*} [Field F]

/-- `A'` of the curve `E' : y'^2 = x'^3 + A' * x' + B'`, RFC 9380 §8.8.1. -/
def aPrime : F :=
  0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d

/-- `B'` of the curve `E'`, RFC 9380 §8.8.1. -/
def bPrime : F :=
  0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

/-- `Z = 11`, RFC 9380 §8.8.1. -/
def z : F :=
  11

/-- The simplified SWU map of the suite, from `u` to a coordinate pair, in `ZMod p` for a prime `p`.

It is the map of §6.6.2 with the constants of §8.8.1 and `sgn0` of §4.1 for `m = 1`.

`sqrt` is any function; the definition itself promises no point of `E'`.

For the modulus of BLS12-381 and a `sqrt` that squares back on squares, the pair lies on `E'`. -/
noncomputable def simpleSwu {p : ℕ} [Fact p.Prime] (sqrt : ZMod p → ZMod p) (u : ZMod p) :
    ZMod p × ZMod p :=
  Rfc9380Sswu.map sqrt Rfc9380Sswu.sgn0Fp aPrime bPrime z u

end EthLib.Cryptography.Models.Rfc9380G1
