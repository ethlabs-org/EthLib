module

import EthLib.Consensus.Transition.AcSnapshot

/-!
# Snapshot cycle and capture index known answers

The EIP-8453 minimal and mainnet pyspecs give the expected pairs, as `AcSnapshot.md` describes.

For each dynasty, the pair gives the last-dynasty bit and the next capture index.
-/

open EthLib.Consensus

private def capture (length : {n : UInt64 // 2 ≤ n}) (dynasty : UInt64) : Bool × Fin 3 :=
  (isLastAcSnapshotDynasty length dynasty, computeNextAcSnapshotIndex length dynasty)

-- Minimal cycles have sixteen dynasties.
example : [0, 14, 15, 16, 31, 32, 48, 18446744073709551615].map (capture ⟨16, by decide⟩) =
    [(false, 2), (false, 2), (true, 2), (false, 0), (true, 0), (false, 1), (false, 2),
      (true, 2)] := by decide

-- Mainnet cycles have 512 dynasties.
example : [0, 510, 511, 512, 1023, 1024, 1536, 18446744073709551615].map
    (capture ⟨512, by decide⟩) =
    [(false, 2), (false, 2), (true, 2), (false, 0), (true, 0), (false, 1), (false, 2),
      (true, 0)] := by decide
