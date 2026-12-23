import EthLib.Consensus.Transition.Operations
open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

def get {ε α : Type} [Repr ε] : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

def check (input op : ByteArray) (inc : UInt64) (expect : Option Nat) : IO Unit := do
  let p := { Preset.minimal with EFFECTIVE_BALANCE_INCREMENT := inc, BASE_REWARD_FACTOR := 1 }
  let s ← get (SszType.deserialize (BeaconState p .pq) input)
  let cfg := { Config.minimal with IZAR_FORK_EPOCH := 2 }
  let att ← get (SszType.deserialize (Attestation p .pq) op)
  let a ← get (getTotalActiveBalance s)
  let r ← get (getTotalReserveBalance cfg.IZAR_FORK_EPOCH s)
  let t := getBaseRewardTotal cfg s
  let effective := (s.validators.data.toList.map (·.effectiveBalance.toNat)).sum
  unless a == inc && r == 256000000000 && effective == 512000000000 &&
      t.toOption.map UInt64.toNat == expect do throw (IO.userError (reprStr t))
  IO.println s!"inc={inc} active={a} reserve={r} result={reprStr t}"
  match expect, processAttestation cfg .bls s s.latestBlockHeader.slot att with
  | some _, .ok _ | none, .error (.accessor (.arith .overflow)) => pure ()
  | _, other => throw (IO.userError (reprStr (other.map (fun _ => true))))

def main : List String → IO Unit
  | [dir] => do
    let b ← IO.FS.readBinFile (dir ++ "/epoch-pre.ssz")
    let a ← IO.FS.readBinFile (dir ++ "/attest-signed.ssz")
    check b a (2^64-1-256000000000) (some (2^64-1))
    check b a (2^64-256000000000) none
  | _ => throw (IO.userError "expected PQ pre-state")
