import EthLib.Consensus.Containers.State
open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

def get {ε α : Type} [Repr ε] : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

def main : List String → IO Unit
  | [dir] => do
    let active := BeaconState.activeFields .pq
    unless active.length == 49 && (active.zipIdx.filter (!·.1)).map Prod.snd == [8,9,10,22,23,28] &&
        (BeaconState.names .pq).length == 43 && (BeaconState.names .pq).getLast? == some "validator_preregistrations" do
      throw (IO.userError "field layout")
    for n in [0,1,65] do
      let base := dir ++ "/reg" ++ toString n
      let bytes ← IO.FS.readBinFile (base ++ ".ssz")
      let s ← get (SszType.deserialize (BeaconState Preset.minimal .pq) bytes)
      let regs := s.validatorPreregistrations (by decide)
      unless regs.data.size == n && (← get (SszType.serialize s)) == bytes &&
          bytesOfVector (← get (SszType.hashTreeRoot s)) ==
            (← IO.FS.readBinFile (base ++ ".root")) do
        throw (IO.userError "spec-to-Lean mismatch")
      let regs := regs.data.map fun r => { r with expiryEpoch := r.expiryEpoch + 7 }
      let changed := { s with validatorPreregistrations := fun _ => ⟨regs⟩ }
      IO.FS.writeBinFile (base ++ ".out") (← get (SszType.serialize changed))
      IO.FS.writeBinFile (base ++ ".outroot") (bytesOfVector (← get (SszType.hashTreeRoot changed)))
  | _ => throw (IO.userError "expected fixture directory")
