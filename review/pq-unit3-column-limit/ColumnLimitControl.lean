import EthLib.Consensus.DataAvailability.Column

/-!
# From Gloas the column builder fails past `MAX_BLOB_COMMITMENTS_PER_BLOCK` rows

Arbitrary-input control for the new premise `within` of `getDataColumnSidecars_exists_ok`.

`getDataColumnSidecars_exists_ok_of_computed` gains the same premise.

Spec 43baf66f3 (#5642) gives the cells and proofs of a column their limit at every fork.

That limit is `MAX_BLOB_COMMITMENTS_PER_BLOCK`.

So from Gloas `getDataColumnSidecars` throws at its last line when there are more rows.

The preset `small` is the minimal preset with a limit of one commitment per block.

- `two_rows_fail`: at Gloas, two full rows fail.
- `one_row_builds`: at Gloas, one full row builds, so the limit alone separates the two.
- `zero_columns_build`: with no column, two empty rows build no sidecar and succeed.
  So the premise `within` is guarded by a nonzero count of columns.

The rows are inputs, not the cells of real blobs, and neither case is a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.ColumnLimitControl

open Base Cryptography.Kzg

/-- The minimal preset with room for one commitment per block. -/
def small : Preset :=
  { Preset.minimal with MAX_BLOB_COMMITMENTS_PER_BLOCK := 1 }

/-- A full row: one cell and one proof for each column. -/
def row : Array Cell × Array KZGProof :=
  (Array.replicate small.NUMBER_OF_COLUMNS.toNat (Vector.replicate _ 0),
    Array.replicate small.NUMBER_OF_COLUMNS.toNat default)

/-- Whether a computation failed. -/
def fails {α : Type} : Except Serialization.Ssz.Err α → Bool
  | .error _ => true
  | .ok _ => false

/-- The column builder at Gloas, on some rows, with the fields of Gloas. -/
def build (rows : List (Array Cell × Array KZGProof)) :
    Except Serialization.Ssz.Err (List (DataColumnSidecar small .glamsterdam)) :=
  getDataColumnSidecars small (fork := .glamsterdam) (fun before => absurd before (by decide))
    (fun before => absurd before (by decide)) (fun before => absurd before (by decide))
    (fun _ => default) (fun _ => 0) rows

/-- At Gloas, two rows are more than the limit of one, so the builder fails. -/
theorem two_rows_fail : fails (build [row, row]) = true := by
  decide +kernel

#print axioms two_rows_fail

/-- At Gloas, one row is within the limit, so the builder succeeds. -/
theorem one_row_builds : fails (build [row]) = false := by
  decide +kernel

#print axioms one_row_builds

/-- The preset `small` with cells wider than an extended blob, so it has no column. -/
def noColumns : Preset :=
  { small with FIELD_ELEMENTS_PER_CELL := 2 * small.FIELD_ELEMENTS_PER_BLOB + 1 }

/-- With no column, the builder returns no sidecar for two empty rows, past the limit of one. -/
theorem zero_columns_build :
    fails (getDataColumnSidecars noColumns (fork := .glamsterdam)
      (fun before => absurd before (by decide)) (fun before => absurd before (by decide))
      (fun before => absurd before (by decide)) (fun _ => default) (fun _ => 0)
      [(#[], #[]), (#[], #[])]) = false := by
  decide +kernel

#print axioms zero_columns_build

end EthLib.Consensus.ColumnLimitControl
