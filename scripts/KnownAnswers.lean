module

import EthLib.Base.Hex
import EthLib.Consensus.Shuffle
import EthLib.Consensus.Transition.AcSnapshot
import EthLib.Consensus.Transition.Height
import EthLib.Cryptography.Hash.Sha256
import EthLib.Cryptography.Kzg.Polynomials
import EthLib.Cryptography.Kzg.TrustedSetup

/-!
# Known answers through the compiled specification

Run pinned test vectors through the specification, with no export and no binding in between.

The Python suite reaches the specification through the C exports and the Python extension.

This program calls the definitions that the theorems are about, compiled.

So a disagreement lies in the specification, in the compiler or in how this program reads files.

The shuffling, snapshot and SHA-256 families read their vectors from `tests/`.

`tests/sources.toml` records their pinned origins.

The trusted-setup family checks the embedded setup itself, so it reads no file.
-/

open EthLib

namespace KnownAnswers

/-- The text split at each occurrence of `sep`, as lists of characters. -/
def splitChars (sep : Char) (text : List Char) : List (List Char) :=
  text.foldr (fun c acc => if c = sep then [] :: acc else
    match acc with
    | first :: rest => (c :: first) :: rest
    | [] => [[c]]) [[]]

/-- The bytes of a hex string, with or without `0x`, or none for a malformed string. -/
def hexBytes (text : String) : Option ByteArray :=
  let chars := text.toList
  Base.hexBytes? (if chars.take 2 == ['0', 'x'] then chars.drop 2 else chars)

/-- The value of the first line that starts with `key` and a colon, after leading spaces.

Single quotes and spaces are dropped, and a key that no line starts with gives none. -/
def field (yaml : String) (key : String) : Option String :=
  let label := key.toList ++ [':']
  (splitChars '\n' yaml.toList).findSome? fun line =>
    let line := line.dropWhile (· = ' ')
    if line.take label.length == label then
      some (String.ofList ((line.drop label.length).filter fun c => c ≠ '\'' ∧ c ≠ ' '))
    else none

/-- The numbers of the first YAML flow list in the text, such as `[6, 9, 2]`.

A malformed list gives none, and text with no list gives the empty list.

A long list wraps onto several lines, so the line breaks and spaces between items are dropped. -/
def numbers (text : String) : Option (List Nat) :=
  let inner := (text.toList.dropWhile (· ≠ '[')).drop 1 |>.takeWhile (· ≠ ']')
  if inner.isEmpty then some [] else
  (splitChars ',' inner).mapM fun item =>
    (String.ofList (item.filter fun c => c ≠ ' ' ∧ c ≠ '\n')).toNat?

/-- The subdirectories of a directory, in name order. -/
def caseDirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let dirs ← entries.filterM fun e => e.path.isDir
  return (dirs.map (·.path)).qsort (·.toString < ·.toString)

/-- The counts of one family: cases run, cases that disagree, and the paths of the first five. -/
structure Tally where
  run : Nat := 0
  failed : Nat := 0
  names : Array String := #[]

/-- Count one case, and keep its name when it fails. -/
def Tally.add (t : Tally) (name : String) (ok : Bool) : Tally :=
  { run := t.run + 1, failed := t.failed + (if ok then 0 else 1),
    names := if ok || t.names.size ≥ 5 then t.names else t.names.push name }

/-! ## Families -/

/-- The last-dynasty bit and capture index of each pinned snapshot case. -/
def acSnapshots (root : System.FilePath) : IO Tally := do
  let path := root / "tests/consensus/ac_snapshot/cases.txt"
  let mut tally : Tally := {}
  for row in ← IO.FS.lines path do
    let ok := Id.run do
      let [c, d, last, index] := row.splitOn " " | return false
      let some length := c.toNat? | return false
      let some dynasty := d.toNat? | return false
      -- A fixture outside the uint64 domain must not wrap to a valid input.
      if length ≥ UInt64.size || dynasty ≥ UInt64.size then return false
      if h : 2 ≤ length.toUInt64 then
        let cycle : {n : UInt64 // 2 ≤ n} := ⟨length.toUInt64, h⟩
        return toString (Consensus.isLastAcSnapshotDynasty cycle dynasty.toUInt64) == last &&
          toString (Consensus.computeNextAcSnapshotIndex cycle dynasty.toUInt64).val == index
      else return false
    tally := tally.add row ok
  return tally

/-- Count the pinned tickets from both snapshots, keeping repeated indices. -/
def snapshotSeats (root : System.FilePath) : IO Tally := do
  let uint64? (s : String) : Option UInt64 := do
    let n ← s.toNat?
    guard (n < UInt64.size)
    return n.toUInt64
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/seats.txt") do
    let actual : Option Nat := do
      let [c, d, k, old, new, expected] := row.splitOn " " | none
      let c ← uint64? c
      if h : 2 ≤ c then
        let count := Consensus.countSnapshotSeats ⟨c, h⟩ (← uint64? d) (← uint64? k)
          (← (old.splitOn ",").mapM uint64?) (← (new.splitOn ",").mapM uint64?)
        guard (some count == expected.toNat?)
        return count
      else none
    tally := tally.add row actual.isSome
  return tally

/-- Compare the selected logical number or delay overflow with the pinned result. -/
def proposerSnapshots (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/proposers.txt") do
    let ok := Id.run do
      let expected :: inputs := (row.splitOn " ").reverse | return false
      let some [c, d, e, f, a, b, z] := inputs.reverse.mapM String.toNat? | return false
      if [c, d, e, f, a, b, z].any (· ≥ UInt64.size) then return false
      if h : 2 ≤ c.toUInt64 then
        match Consensus.getProposerSnapshotNumber ⟨c.toUInt64, h⟩ d.toUInt64 e.toUInt64
            f.toUInt64 #v[a.toUInt64, b.toUInt64, z.toUInt64] with
        | .ok n => return expected == toString n
        | .error .overflow => return expected == "overflow"
        | .error _ => return false
      else return false
    tally := tally.add row ok
  return tally

/-- Compare dynasty readiness at the entry slot, delay and finality boundaries. -/
def dynastyReadiness (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/readiness.txt") do
    let ok : Option Bool := do
      let name :: inputs ← pure (row.splitOn " ") | none
      let p ← match name with
        | "minimal" => some Consensus.Preset.minimal
        | "mainnet" => some Consensus.Preset.mainnet
        | _ => none
      let expected :: nums ← pure inputs.reverse | none
      let values ← nums.reverse.mapM String.toNat?
      guard (values.all (· < UInt64.size))
      let [c, d, h, slot, final, entry, a, b, z] := values.map Nat.toUInt64 | none
      if hc : 2 ≤ c then
        match Consensus.isDynastyReadyToAdvance p ⟨c, hc⟩ d h slot final entry #v[a, b, z] with
        | .ok ready => return expected == toString ready
        | .error .overflow => return expected == "overflow"
        | .error _ => return false
      none
    tally := tally.add row (ok == some true)
  return tally

/-- Compare the dynasty number and both rotated slots with the pinned step. -/
def dynastyAdvances (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/advances.txt") do
    let ok : Option Bool := do
      let [d, start, slot, expected] := row.splitOn " " | none
      let values ← [d, start, slot].mapM String.toNat?
      guard (values.all (· < UInt64.size))
      let [d, start, slot] := values.map Nat.toUInt64 | none
      match Consensus.advanceDynasty d start slot with
      | .ok (n, prev, curr) => return expected == s!"{n},{prev},{curr}"
      | .error .overflow => return expected == "overflow"
      | .error _ => return false
    tally := tally.add row (ok == some true)
  return tally

/-- Compare the predecessor check with the pinned height-event cases. -/
def previousHeights (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/height/previous.txt") do
    let ok : Option Bool := do
      let [j, t, expected] := row.splitOn " " | none
      let j ← j.toNat?
      let t ← t.toNat?
      guard (j < UInt64.size && t < UInt64.size)
      match Consensus.isPreviousHeightJustified j.toUInt64 t.toUInt64 with
      | .ok result => return expected == toString result
      | .error .overflow => return expected == "overflow"
      | .error _ => return false
    tally := tally.add row (ok == some true)
  return tally

/-- Compare captured weights in registry order, including rejection of an oversized weight. -/
def snapshotWeights (root : System.FilePath) : IO Tally := do
  let validator (text : String) : Option Consensus.Validator := do
    let [a, x, b, s] ← (text.splitOn ",").mapM String.toNat? | none
    guard ([a, x, b].all (· < UInt64.size) && s ≤ 1)
    return ⟨default, default, b.toUInt64, s == 1, 0, a.toUInt64, x.toUInt64, 0⟩
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/weights.txt") do
    let ok : Option Bool := do
      let [name, increment, limit, epoch, entries, expected] := row.splitOn " " | none
      let preset ← match name with
        | "minimal" => some Consensus.Preset.minimal
        | "mainnet" => some Consensus.Preset.mainnet
        | _ => none
      let e ← epoch.toNat?
      let i ← if increment == "-" then some preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        else increment.toNat?
      let l ← if limit == "-" then some preset.VALIDATOR_REGISTRY_LIMIT.toNat else limit.toNat?
      guard ([e, i, l].all (· < UInt64.size))
      let preset := { preset with
        EFFECTIVE_BALANCE_INCREMENT := i.toUInt64
        VALIDATOR_REGISTRY_LIMIT := l.toUInt64 }
      let vs ← if entries == "-" then some [] else (entries.splitOn ";").mapM validator
      match Consensus.getAcWeights preset vs.toArray e.toUInt64 with
      | .ok ws =>
        let out := String.intercalate "," (ws.data.toList.map toString)
        return expected == (if out.isEmpty then "-" else out)
      | .error (.arith .overflow) => return expected == "overflow"
      | .error (.arith .divisionByZero) => return expected == "zero-increment"
      | .error (.ssz (.overLimit cap actual)) =>
        return expected == "registry-limit" && cap == l && actual == vs.length
      | .error _ => return false
    tally := tally.add row (ok == some true)
  return tally

/-- Compare the typed descriptor and its SSZ bytes and root with the pinned snapshot. -/
def snapshotDescriptors (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot/descriptors.txt") do
    let ok : Option Bool := do
      let [name, weights, seed, epoch, wire, digest] := row.splitOn " " | none
      let preset ← match name with
        | "minimal" => some Consensus.Preset.minimal
        | "mainnet" => some Consensus.Preset.mainnet
        | _ => none
      let ws ← if weights == "-" then some [] else (weights.splitOn ",").mapM String.toNat?
      let e ← epoch.toNat?
      let s ← hexBytes seed
      let bytes ← hexBytes wire
      let expectedRoot ← hexBytes digest
      guard (e < UInt64.size && ws.all (· < UInt16.size))
      let data := (ws.map Nat.toUInt16).toArray
      if hs : s.data.size = 32 then
        if hw : data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat then
          let value : Consensus.AcSnapshot preset := ⟨⟨data, hw⟩, ⟨s.data, hs⟩, e.toUInt64⟩
          let encoded ← (Serialization.Ssz.SszType.serialize value).toOption
          let decoded ← (Serialization.Ssz.SszType.deserialize
            (Consensus.AcSnapshot preset) bytes).toOption
          let hash ← (Serialization.Ssz.SszType.hashTreeRoot value).toOption
          return encoded == bytes && decide (decoded = value) && hash.toArray == expectedRoot.data
      none
    tally := tally.add row (ok == some true)
  return tally

/-- Compare complete ring transitions with the pinned output bytes. -/
def snapshotTransitions (root : System.FilePath) (file : String)
    (step : (p : Consensus.Preset) → {n : UInt64 // 2 ≤ n} → UInt64 → UInt64 →
      Vector (Consensus.AcSnapshot p) 3 →
      Except Consensus.AccessorError (Vector (Consensus.AcSnapshot p) 3)) :
    IO Tally := do
  let mut tally : Tally := {}
  for row in ← IO.FS.lines (root / "tests/consensus/ac_snapshot" / file) do
    let ok : Option Bool := do
      let [name, c, d, e, pre, post] := row.splitOn " " | none
      let preset ← match name with
        | "minimal" => some Consensus.Preset.minimal
        | "mainnet" => some Consensus.Preset.mainnet
        | _ => none
      let [c, d, e] ← [c, d, e].mapM String.toNat? | none
      guard ([c, d, e].all (· < UInt64.size))
      let pre ← hexBytes pre
      let post ← hexBytes post
      let ring ← (Serialization.Ssz.SszType.deserialize (Vector (Consensus.AcSnapshot preset) 3)
        pre).toOption
      if h : 2 ≤ c.toUInt64 then
        let out ← (step preset ⟨_, h⟩ d.toUInt64 e.toUInt64 ring).toOption
        return (← (Serialization.Ssz.SszType.serialize out).toOption) == post
      none
    tally := tally.add row (ok == some true)
  return tally

/-- The shuffling vectors of consensus-specs: each case gives a seed, a count and a list.

The list holds the shuffled index of every index below the count.

It runs the vectors of the minimal and the mainnet presets.

The [format of consensus-specs][format] describes the files.

[format]: https://github.com/ethereum/consensus-specs/blob/aa16bb4c156184e9548a997d53efaf2a228a6304/tests/formats/shuffling/README.md
-/
def shuffling (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset) in [("minimal", Consensus.Preset.minimal),
      ("mainnet", Consensus.Preset.mainnet)] do
    let dir := root / "tests/consensus/shuffling" / presetName / "phase0/shuffling/core/shuffle"
    for case in ← caseDirs dir do
      let yaml ← IO.FS.readFile (case / "mapping.yaml")
      let ok := Id.run do
        let some seedHex := field yaml "seed" | return false
        let some count := (field yaml "count").bind (·.toNat?) | return false
        let some seed := hexBytes seedHex | return false
        -- A seed of another length cannot reach the shuffle, so the case fails.
        if h : seed.size = 32 then
          -- The list is the only one in the file, and it can span several lines.
          let some expected := numbers yaml | return false
          let seed : Base.Bytes32 := ⟨seed.data, h⟩
          -- A count that the shuffle refuses is a disagreement, since every vector has an answer.
          match Consensus.computeShuffledPermutation preset count.toUInt64 seed with
          | .ok permutation => return permutation.toList == expected.map UInt64.ofNat
          | .error _ => return false
        else return false
      tally := tally.add case.toString ok
  return tally

/-- The SHA-256 vectors: NIST CAVP short and long messages, and the FIPS 180-2 examples. -/
def sha256 (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/cryptography/sha256/hash") do
    -- Each case is a directory with a `data.yaml`; `format.md` beside them is not a case.
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := match (field yaml "message").bind hexBytes, (field yaml "output").bind hexBytes with
      | some message, some expected => Cryptography.Hash.Sha256.hash message == expected
      | _, _ => false
    tally := tally.add case.toString ok
  return tally

/-- The embedded KZG setup decodes, lies in the subgroup, and its two bases of `G1` agree.

Every monomial `G1` point, Lagrange `G1` point and `G2` point is checked in the subgroup.

The Lagrange points are checked equal to the inverse 4096-point DFT of the monomial points.

Both sides are in bit-reversed order. -/
def kzgTrustedSetup : IO Tally := do
  let mut tally : Tally := {}
  match Cryptography.Kzg.TrustedSetup.ofHex with
  | .error _ => return tally.add "TrustedSetup.ofHex" false
  | .ok setup =>
    tally := tally.add "TrustedSetup.ofHex" true
    let n := Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_BLOB
    for i in [:n] do
      let p := setup.g1Monomial.toArray[i]!
      tally := tally.add s!"g1Monomial[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:n] do
      let p := setup.g1LagrangeBrp.toArray[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:Cryptography.Kzg.Constants.KZG_SETUP_G2_LENGTH] do
      let p := setup.g2Monomial.toArray[i]!
      tally := tally.add s!"g2Monomial[{i}].inSubgroup" (Cryptography.Bls.G2.inSubgroup p)
    let roots := Cryptography.Kzg.computeRootsOfUnity n
    let invRoots := Array.ofFn (n := n) fun i => roots[(n - i.val) % n]!
    let invN := (Cryptography.Bls.Fr.ofNat n).inverse
    let raw := Cryptography.Kzg.fftG1 setup.g1Monomial.toArray invRoots
    let scaled := raw.map fun p => Cryptography.Bls.G1.mul p invN
    let expectedBrp := Cryptography.Kzg.BitReversal.bitReversalPermutation scaled
    for i in [:n] do
      let actual := Cryptography.Bls.G1.compress setup.g1LagrangeBrp.toArray[i]!
      let expected := Cryptography.Bls.G1.compress expectedBrp[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].idft" (actual == expected)
    return tally

/-- Run one family, print its counts and its time, and say whether it ran a case and all agreed. -/
def report (name : String) (family : IO Tally) : IO Bool := do
  let start ← IO.monoNanosNow
  let tally ← family
  let stop ← IO.monoNanosNow
  let millis := (stop - start).toFloat / 1000000
  -- One line per family, then the paths of up to five cases that disagree.
  IO.println s!"{name}: {tally.run} cases, {tally.failed} disagree, {millis} ms"
  for n in tally.names do IO.println s!"  disagrees: {n}"
  -- A family fails when any case disagrees, or when it finds no case.
  return tally.failed == 0 && tally.run > 0

end KnownAnswers

public def main (args : List String) : IO UInt32 := do
  -- Run it as `lake exe known-answers`, optionally followed by the repository root.
  let root : System.FilePath := args.headD "."
  let a ← KnownAnswers.report "shuffling" (KnownAnswers.shuffling root)
  let b ← KnownAnswers.report "sha256" (KnownAnswers.sha256 root)
  let c ← KnownAnswers.report "kzg-trusted-setup" KnownAnswers.kzgTrustedSetup
  let d ← KnownAnswers.report "ac-snapshots" (KnownAnswers.acSnapshots root)
  let e ← KnownAnswers.report "snapshot-seats" (KnownAnswers.snapshotSeats root)
  let f ← KnownAnswers.report "proposer-snapshots" (KnownAnswers.proposerSnapshots root)
  let g ← KnownAnswers.report "snapshot-weights" (KnownAnswers.snapshotWeights root)
  let h ← KnownAnswers.report "snapshot-descriptors" (KnownAnswers.snapshotDescriptors root)
  let i ← KnownAnswers.report "snapshot-captures" <|
    KnownAnswers.snapshotTransitions root "captures.txt" fun p c d e ring =>
      let v : Consensus.Validator :=
        ⟨default, default, 7 * p.EFFECTIVE_BALANCE_INCREMENT, false, 0, 5, 6, 0⟩
      Consensus.updateAcSnapshots p c d e #[v] ring
  let j ← KnownAnswers.report "snapshot-seals" <|
    KnownAnswers.snapshotTransitions root "seals.txt" fun p c d e ring =>
      let mix : Base.Bytes32 := Vector.ofFn fun i => i.val.toUInt8
      let mixes := Vector.ofFn fun i => if i.val == 3 then mix else Vector.replicate 32 0
      Consensus.processAcSnapshotSeedUpdate p c d e mixes ring
  let k ← KnownAnswers.report "dynasty-readiness" (KnownAnswers.dynastyReadiness root)
  let l ← KnownAnswers.report "dynasty-advances" (KnownAnswers.dynastyAdvances root)
  let m ← KnownAnswers.report "previous-heights" (KnownAnswers.previousHeights root)
  return if a && b && c && d && e && f && g && h && i && j && k && l && m then 0 else 1
