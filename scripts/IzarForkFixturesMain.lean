module

public import IzarForkFixtures
import EthLib.Consensus.Transition.UpgradeIzar

/-!
# Replaying the Izar fork fixtures of consensus-specs 1880af939

`lake exe izar-fork-fixtures CASE...` reads each case directory.

Each directory holds its `pre.ssz_snappy`, `post.ssz_snappy` and optional `data.yaml`.

A case must round-trip and match the upgrade output in every field and at the state root.
-/

open IzarForkFixtures EthLib EthLib.Serialization.Ssz

private def replay (fixture : IzarForkCase) : Except String (List String) := do
  let post ← match Consensus.upgradeToIzar1880 .minimal fixture.pre with
    | .error e => throw s!"upgrade: {repr e}"
    | .ok post => pure post
  let .seq fields := SszType.toValue post | throw "expected a container"
  let names := Consensus.BeaconState.names .pq
  unless fields.length == names.length do throw "unexpected field count"
  let desc ← stateDesc
  let .progressiveContainer _ _ types := desc | throw "expected Izar layout"
  let actual ← ((names.zip fields).zip types).mapM fun ((name, v), t) => do
    return (name, ← ssz name (serialize t v))
  let root ← ssz "upgraded root" (hashTreeRoot desc (.seq fields))
  return checkIzarForkCase fixture (fun name => actual.lookup name) ++
    (if root == fixture.postRoot then [] else ["state root"])

/-- Reads each case, prints its verdict and exits with 1 when any case fails. -/
public def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: izar-fork-fixtures CASE..."
    return 2
  let mut failed := 0
  for path in args do
    match ← readIzarForkCase (System.FilePath.mk path) with
    | .error e =>
      IO.println s!"FAIL {path}: {e}"
      failed := failed + 1
    | .ok case =>
      let failures := match replay case with
        | .error e => [e]
        | .ok failures => failures
      if failures.isEmpty then
        IO.println s!"PASS {path}: {case.post.size} fields, {case.validators.size} validators"
      else
        IO.println s!"FAIL {path}: {", ".intercalate failures}"
        failed := failed + 1
  IO.println s!"{args.length - failed} of {args.length} cases pass"
  return if failed = 0 then 0 else 1
