import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.HonestVrf
import EthLib.Consensus.Proofs.LivenessBlock

/-!
# The PQ honest-key premise holds at a state upgraded from a constructed Heze state

This is the witness for the restated `ProposalConditions.registered` of pq-orbit-swarm task 434.

The Heze state is `BoundaryControl.heze` with other registrations.

Each validator `i` registers the XMSS key of seed `xmssSeed i` and the VRF root of `vrfSeed i`.

Both stay unevaluated terms: the proofs read the 18 bytes of each key's public parameter only.
-/

namespace EthLib.Consensus.HonestKeysWitness

open Base Cryptography.Xmss.SingleTree

/-! ## The keys -/

/-- The key range: one leaf, at index 0. -/
def leaves : KeyLeaves := ⟨0, 0, by decide⟩

/-- The XMSS seed of validator `i`. -/
def xmssSeed (i : Nat) : Bytes32 := Vector.replicate 32 (20 + i).toUInt8

/-- The VRF seed of validator `i`. -/
def vrfSeed (i : Nat) : Bytes32 := Vector.replicate 32 (40 + i).toUInt8

/-- The 36-byte XMSS key of validator `i`: the root of its tree, then its public parameter. -/
def xmssKey (i : Nat) : Vector UInt8 36 :=
  (publicKey (xmssSeed i) leaves).root ++ (publicKey (xmssSeed i) leaves).publicParam

/-- The key bytes are the encoding of the public key. -/
theorem packBytes_xmssKey (i : Nat) :
    packBytes (xmssKey i) = encodePublicKey (publicKey (xmssSeed i) leaves) := by
  apply ByteArray.ext
  simp only [xmssKey, packBytes, encodePublicKey, Vector.toArray_append, ByteArray.data_append]

/-- The PQ data that validator `i` registers: its XMSS key, then its VRF root. -/
def pqData (i : Nat) : Vector UInt8 72 := xmssKey i ++ computeVrfRoot (vrfSeed i)

/-- The registration of validator `i`, written at slot 0, so finalized. -/
def registration (i : Nat) : ValidatorPQRegistration := ⟨i.toUInt64, pqData i, 0⟩

/-- The key that a registration names is the XMSS key. -/
theorem pqKey_pqData (i : Nat) : pqKey (pqData i) = xmssKey i := by
  ext j hj
  simp [pqKey, pqData, Vector.getElem_append_left hj]

/-- The public parameters of the eight seeds. -/
def paramList : List (List UInt8) :=
  [[5, 102, 223, 18, 126, 30, 37, 186, 202, 103, 165, 138, 106, 124, 207, 172, 88, 5],
    [231, 81, 91, 173, 13, 163, 43, 208, 33, 222, 87, 150, 102, 207, 33, 138, 86, 50],
    [36, 76, 206, 52, 232, 62, 30, 62, 162, 32, 50, 59, 16, 122, 41, 19, 143, 64],
    [90, 45, 250, 139, 241, 105, 56, 47, 45, 59, 154, 199, 159, 100, 14, 254, 17, 26],
    [123, 70, 71, 76, 127, 169, 201, 123, 89, 203, 23, 75, 208, 245, 48, 160, 231, 132],
    [106, 42, 82, 175, 92, 59, 204, 247, 127, 165, 140, 234, 160, 106, 91, 225, 60, 51],
    [65, 41, 125, 213, 139, 228, 144, 247, 12, 49, 33, 222, 5, 143, 101, 40, 98, 129],
    [172, 7, 145, 167, 9, 230, 123, 19, 45, 64, 160, 44, 215, 206, 197, 134, 27, 255]]

/-- The derived keys of the eight validators of `BoundaryControl.heze`, from byte 18 on. -/
def legacyList : List (List UInt8) :=
  [[203, 67, 162, 63, 197, 190, 108, 90, 206, 209, 102, 217, 234, 128, 202, 118, 250, 26],
    [36, 24, 23, 243, 146, 253, 218, 63, 205, 29, 17, 1, 29, 114, 41, 52, 19, 150],
    [136, 134, 184, 125, 48, 137, 223, 140, 128, 240, 16, 166, 11, 91, 18, 45, 235, 63],
    [102, 95, 22, 197, 10, 38, 214, 13, 155, 76, 233, 228, 150, 206, 71, 10, 22, 186],
    [111, 244, 67, 184, 36, 48, 105, 218, 217, 179, 53, 133, 239, 172, 82, 2, 81, 208],
    [76, 210, 203, 39, 205, 131, 71, 59, 11, 225, 163, 205, 214, 91, 137, 163, 143, 64],
    [191, 181, 16, 229, 227, 71, 118, 52, 178, 241, 145, 45, 119, 20, 81, 57, 82, 11],
    [151, 175, 165, 207, 145, 90, 173, 67, 236, 239, 126, 247, 100, 214, 112, 195, 76, 174]]

/-- No public parameter is the tail of a derived key. -/
theorem paramList_ne : ∀ i < 8, ∀ j < 8, paramList[i]! ≠ legacyList[j]! := by decide

/-- The public parameters of the eight seeds, as the kernel computes them. -/
theorem params : (List.range 8).map (fun i => (keyValues (xmssSeed i) leaves).1.toList) =
    paramList := by
  decide +kernel

/-- The derived keys of the eight validators of `BoundaryControl.heze`, from byte 18 on. -/
theorem legacyTails : (List.range 8).map (fun j =>
    ((computeLegacyXmssPubkey (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes).toList.drop 18)) =
    legacyList := by
  decide +kernel

/-- No registered XMSS key is the derived key of a validator of `BoundaryControl.heze`. -/
theorem legacy_ne_xmssKey {i j : Nat} (hi : i < 8) (hj : j < 8) :
    computeLegacyXmssPubkey (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes ≠ xmssKey i := by
  intro same
  have tail := congrArg (fun v : Vector UInt8 36 => v.toList.drop 18) same
  have keyTail : (xmssKey i).toList.drop 18 = (keyValues (xmssSeed i) leaves).1.toList := by
    simp only [xmssKey, publicKey, Vector.toList, Vector.toArray_append, Array.toList_append]
    exact List.drop_left' (by simp)
  have param : (keyValues (xmssSeed i) leaves).1.toList = paramList[i]! := by
    have := congrArg (·[i]!) params
    simpa [List.getElem!_eq_getElem?_getD, hi] using this
  have legacy : ((computeLegacyXmssPubkey
      (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes).toList.drop 18) = legacyList[j]! := by
    have := congrArg (·[j]!) legacyTails
    simpa [List.getElem!_eq_getElem?_getD, hj] using this
  rw [keyTail, param, legacy] at tail
  exact paramList_ne i hi j hj tail.symm

end EthLib.Consensus.HonestKeysWitness
