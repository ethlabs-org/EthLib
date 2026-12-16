module

public import EthLib.Cryptography.Xmss.SingleTree

/-!
# Proofs: single-tree leanXMSS rejects a non-codeword and a wrong length

`SingleTree.verify` returns false when the message digest's digits do not sum to 160.

`SingleTree.decodeSignature` returns `none` for any size other than 2,264 bytes.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss.SingleTree

/-- **Verification rejects a signature whose message digest is not a codeword.**

The digest is the one `verify` reads: the signature's leaf index and randomizer over the message.

Its 80 base-4 digits must sum to 160. -/
theorem verify_eq_false_of_not_codeword (key : PublicKey) (message : Message) (sig : Signature)
    (off : (digits (messageDigest (m := Id) digest key sig.leafIndex message
      sig.randomizer).run).foldl (fun sum digit => sum + digit.val) 0 ≠ 160) :
    verify key message sig = false := by
  have none : codeword? (messageDigest (m := Id) digest key sig.leafIndex message
      sig.randomizer).run = none := by
    simp only [codeword?, beq_iff_eq, off, ite_false]
  simp only [verify, verifyWith, bind, Id.run] at none ⊢
  rw [none]
  rfl

/-- **A signature of any size other than 2,264 bytes decodes to nothing.** -/
theorem decodeSignature_eq_none_of_size_ne {bytes : ByteArray} (size : bytes.size ≠ 2264) :
    decodeSignature bytes = none := by
  unfold decodeSignature
  exact dite_eq_right_of_eq_false (eq_false size)

end EthLib.Cryptography.Xmss.SingleTree
