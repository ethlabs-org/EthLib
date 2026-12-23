import KernelControls.LeakWitnessState

/-!
# The states of the leaking-run witness

The states the run of the witness visits, each written out as a change of the one before it.

They were computed once by compiled evaluation from `LeakWitness.s0`.

A kernel module checks each step between two of them, so no module repeats another's work.

- `cN`: the state at slot `N` after `processSlot`.
- `e87`, `e95`: after `processEpoch` as well, the two crossings.
- `sN`: the state at slot `N`, the cached or crossed state with the slot moved on.
- `h98`, `x98`, `r98`, `sF`: after each stage of the block of slot 98; its parent payload is empty.

Each state root is left as the term `processSlot` computes, not written out.

No step compares a state root, so the kernel never hashes a whole state.

The other steps keep the state roots, which a frame lemma shows rather than the kernel.
-/

namespace EthLib.Consensus.LeakWitness

open Base

/-- The state at slot 87 after `processSlot`. -/
def c87 : BeaconState Preset.minimal .pq := { s0 with
  stateRoots := ((processSlot s0).toOption.getD s0).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 87 after `processSlot` and `processEpoch`. -/
def e87 : BeaconState Preset.minimal .pq := { c87 with
  balances := ⟨#[2048000000000, 2048000000000, 2048000000000, 2048000000000, 1023987962373,
      1023987962373, 1023987962373, 1023987962373], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨#v[true, true, false, false]⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 4⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0, 4, 4, 4, 4], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 6, 0, 3, 3]
  ptcWindow := fun _ => .ofVector #v[#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0,
      0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0,
      0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0,
      0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0,
      0, 0, 0, 0, 0, 0], #v[2, 2, 2, 2, 2, 2, 2, 2], #v[1, 1, 1, 1, 1, 1, 1, 1], #v[4, 4, 4, 4, 4,
      4, 4, 4], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[6, 6, 6, 6, 6, 6, 6, 6], #v[3, 3, 3, 3, 3, 3, 3,
      3], #v[7, 7, 7, 7, 7, 7, 7, 7], #v[5, 5, 5, 5, 5, 5, 5, 5]]
  attestingSets := fun _ => #v[⟨12, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩,
      ⟨10, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩, ⟨11, ⟨#[0, 1, 2, 3, 4, 5,
      6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩] }

/-- The state at slot 88. -/
def s88 : BeaconState Preset.minimal .pq := { e87 with slot := 88 }

/-- The state at slot 88 after `processSlot`. -/
def c88 : BeaconState Preset.minimal .pq := { s88 with
  stateRoots := ((processSlot s88).toOption.getD s88).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4] }

/-- The state at slot 89. -/
def s89 : BeaconState Preset.minimal .pq := { c88 with slot := 89 }

/-- The state at slot 89 after `processSlot`. -/
def c89 : BeaconState Preset.minimal .pq := { s89 with
  stateRoots := ((processSlot s89).toOption.getD s89).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 90. -/
def s90 : BeaconState Preset.minimal .pq := { c89 with slot := 90 }

/-- The state at slot 90 after `processSlot`. -/
def c90 : BeaconState Preset.minimal .pq := { s90 with
  stateRoots := ((processSlot s90).toOption.getD s90).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 91. -/
def s91 : BeaconState Preset.minimal .pq := { c90 with slot := 91 }

/-- The state at slot 91 after `processSlot`. -/
def c91 : BeaconState Preset.minimal .pq := { s91 with
  stateRoots := ((processSlot s91).toOption.getD s91).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 92. -/
def s92 : BeaconState Preset.minimal .pq := { c91 with slot := 92 }

/-- The state at slot 92 after `processSlot`. -/
def c92 : BeaconState Preset.minimal .pq := { s92 with
  stateRoots := ((processSlot s92).toOption.getD s92).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 93. -/
def s93 : BeaconState Preset.minimal .pq := { c92 with slot := 93 }

/-- The state at slot 93 after `processSlot`. -/
def c93 : BeaconState Preset.minimal .pq := { s93 with
  stateRoots := ((processSlot s93).toOption.getD s93).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4] }

/-- The state at slot 94. -/
def s94 : BeaconState Preset.minimal .pq := { c93 with slot := 94 }

/-- The state at slot 94 after `processSlot`. -/
def c94 : BeaconState Preset.minimal .pq := { s94 with
  stateRoots := ((processSlot s94).toOption.getD s94).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 95. -/
def s95 : BeaconState Preset.minimal .pq := { c94 with slot := 95 }

/-- The state at slot 95 after `processSlot`. -/
def c95 : BeaconState Preset.minimal .pq := { s95 with
  stateRoots := ((processSlot s95).toOption.getD s95).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 95 after `processSlot` and `processEpoch`. -/
def e95 : BeaconState Preset.minimal .pq := { c95 with
  balances := ⟨#[2048000000000, 2048000000000, 2048000000000, 2048000000000, 1023975863711,
      1023975863711, 1023975863711, 1023975863711], fun h => absurd h (by decide)⟩
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨#v[false, true, true, false]⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 4⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0, 8, 8, 8, 8], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => #v[0, 5, 3, 0, 6, 0, 3, 3, 0, 3, 5, 2, 1, 1, 0, 2]
  ptcWindow := fun _ => .ofVector #v[#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0,
      0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0,
      0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[2, 2, 2, 2, 2, 2, 2,
      2], #v[1, 1, 1, 1, 1, 1, 1, 1], #v[4, 4, 4, 4, 4, 4, 4, 4], #v[0, 0, 0, 0, 0, 0, 0, 0],
      #v[6, 6, 6, 6, 6, 6, 6, 6], #v[3, 3, 3, 3, 3, 3, 3, 3], #v[7, 7, 7, 7, 7, 7, 7, 7], #v[5, 5,
      5, 5, 5, 5, 5, 5], #v[4, 4, 4, 4, 4, 4, 4, 4], #v[3, 3, 3, 3, 3, 3, 3, 3], #v[6, 6, 6, 6, 6,
      6, 6, 6], #v[5, 5, 5, 5, 5, 5, 5, 5], #v[0, 0, 0, 0, 0, 0, 0, 0], #v[7, 7, 7, 7, 7, 7, 7,
      7], #v[1, 1, 1, 1, 1, 1, 1, 1], #v[2, 2, 2, 2, 2, 2, 2, 2]]
  attestingSets := fun _ => #v[⟨12, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩,
      ⟨13, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩, ⟨11, ⟨#[0, 1, 2, 3, 4, 5,
      6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩] }

/-- The state at slot 96. -/
def s96 : BeaconState Preset.minimal .pq := { e95 with slot := 96 }

/-- The state at slot 96 after `processSlot`. -/
def c96 : BeaconState Preset.minimal .pq := { s96 with
  stateRoots := ((processSlot s96).toOption.getD s96).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 97. -/
def s97 : BeaconState Preset.minimal .pq := { c96 with slot := 97 }

/-- The state at slot 97 after `processSlot`. -/
def c97 : BeaconState Preset.minimal .pq := { s97 with
  stateRoots := ((processSlot s97).toOption.getD s97).stateRoots
  blockRoots := .ofVector #v[Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228,
      35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
      #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56,
      142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249], #v[59, 89, 236, 40, 55, 216,
      145, 45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106,
      187, 116, 6, 109, 249, 249], Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4,
      Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4, Vector.replicate 32 4] }

/-- The state at slot 98. -/
def s98 : BeaconState Preset.minimal .pq := { c97 with slot := 98 }

/-- The block of slot 98, with the attestations of slots 88, 91, 92 and 93. -/
def block98 : BeaconBlock Preset.minimal .pq := block s98 [88, 91, 92, 93] (by decide)

/-- The root of the body of the block of slot 98, as the term that computes it.

No step of the run reads its value, so no check makes the kernel hash the body. -/
def bodyRootOf : Root :=
  match Serialization.Ssz.SszType.hashTreeRoot block98.body with
  | .ok root => root
  | .error _ => Vector.replicate 32 0

/-- The state at slot 98 after the header of its block (`processBlockHeader`). -/
def h98 : BeaconState Preset.minimal .pq := { s98 with
  latestBlockHeader := ⟨98, 3, #v[59, 89, 236, 40, 55, 216, 145, 45, 124, 196, 118, 141, 228, 35,
      115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187, 116, 6, 109, 249, 249],
    Vector.replicate 32 0, bodyRootOf⟩ }

/-- The state at slot 98 after the bid of its block (`processBlockExecution`). -/
def x98 : BeaconState Preset.minimal .pq := { h98 with
  latestExecutionPayloadBid := fun _ => ⟨Vector.replicate 32 9, #v[59, 89, 236, 40, 55, 216, 145,
      45, 124, 196, 118, 141, 228, 35, 115, 79, 103, 40, 56, 142, 88, 101, 79, 162, 173, 106, 187,
      116, 6, 109, 249, 249], Vector.replicate 32 10, Vector.replicate 32 5, Vector.replicate 20 0,
      0, 18446744073709551615, 98, 0, 0, ⟨#[], by decide⟩, Vector.replicate 32 0⟩ }

/-- The state at slot 98 after the VRF reveal of its block (`processRandao`). -/
def r98 : BeaconState Preset.minimal .pq := { x98 with
  randaoMixes := .ofVector #v[Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, #v[9, 89, 250, 182, 248, 202, 121, 135, 117, 211, 152, 59, 217, 248,
      134, 123, 81, 226, 72, 178, 245, 77, 95, 247, 252, 86, 202, 147, 118, 48, 245, 178],
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5,
      Vector.replicate 32 5, Vector.replicate 32 5, Vector.replicate 32 5] }

/-- The state after the block of slot 98 (`processOperations`): the last state of the run. -/
def sF : BeaconState Preset.minimal .pq := { r98 with
  balances := ⟨#[2048000000000, 2048000000000, 2048000000000, 2048008679896, 1023975863711,
      1023975863711, 1023975863711, 1023975863711], fun h => absurd h (by decide)⟩
  previousEpochParticipation := fun _ => ⟨#[2, 2, 2, 2, 0, 0, 0, 0],
      fun h => absurd h (by decide)⟩ }

end EthLib.Consensus.LeakWitness
