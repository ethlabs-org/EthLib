import EthLib.Consensus.Transition.Block
open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

def fromE {ε α : Type} [Repr ε] : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

def check (dir label : String) (fork : Fork) (expected : Bool) : IO Unit := do
  let base := dir ++ "/" ++ label
  let s ← fromE (SszType.deserialize (BeaconState Preset.minimal fork) (← IO.FS.readBinFile (base ++ ".state")))
  let bytes ← IO.FS.readBinFile (base ++ ".idx")
  let i ← fromE (SszType.deserialize (IndexedAttestation Preset.minimal fork) bytes)
  let encoded ← fromE (SszType.serialize i)
  let root ← fromE (SszType.hashTreeRoot i)
  unless encoded == bytes && bytesOfVector root == (← IO.FS.readBinFile (base ++ ".root")) do
    throw (IO.userError s!"{label}: SSZ mismatch")
  let valid ← fromE (isValidIndexedAttestation Config.minimal SignatureChecks.bls s i)
  unless valid == expected do throw (IO.userError s!"{label}: expected {expected}, got {valid}")
  if label == "placeholder" then
    unless ← fromE (isValidIndexedAttestation Config.minimal SignatureChecks.acceptAll s i) do
      throw (IO.userError "disabled-check placeholder failed")
  IO.println s!"{label}: production {valid}, bytes and root match"

def main : List String → IO Unit
  | [dir] => do
    for label in ["signed", "swap", "tampered", "short", "long", "placeholder", "changedkey", "missingkey", "domain"] do
      check dir label .pq (label == "signed")
    check dir "heze" .hegota true
  | _ => throw (IO.userError "expected fixture directory")
