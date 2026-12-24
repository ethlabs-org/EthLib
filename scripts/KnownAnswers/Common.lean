module

public import EthLib.Networking.Snappy.Block

/-!
# What every family of the known answers shares

The count of its cases, and the readers of the case directories and of their Snappy files.
-/

open EthLib

public section

namespace KnownAnswers

/-- The subdirectories of a directory, in name order. -/
def caseDirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let dirs ← entries.filterM fun e => e.path.isDir
  return (dirs.map (·.path)).qsort (·.toString < ·.toString)

/-- The counts of one family: cases run, cases that disagree, and the paths of the first five.

`known` counts the cases that disagree as their entry in a list of known disagreements says. -/
structure Tally where
  run : Nat := 0
  failed : Nat := 0
  names : Array String := #[]
  known : Nat := 0

/-- Count one case, and keep its name when it fails. -/
def Tally.add (t : Tally) (name : String) (ok : Bool) : Tally :=
  { t with
    run := t.run + 1, failed := t.failed + (if ok then 0 else 1),
    names := if ok || t.names.size ≥ 5 then t.names else t.names.push name }

/-- Count one case that disagrees as expected. -/
def Tally.addKnown (t : Tally) : Tally :=
  { t with run := t.run + 1, known := t.known + 1 }

/-- The bytes of an `ssz_snappy` file of a reference test, or none when it does not decompress. -/
def snappyFile (path : System.FilePath) : IO (Option ByteArray) := do
  if !(← path.pathExists) then return none
  return (Networking.Snappy.decompress (← IO.FS.readBinFile path)).toOption

end KnownAnswers
