import EthLib.Consensus.Transition.Operations
import EthLib.Networking.Snappy.Block

/-!
# The overflow edge of the Izar base-reward total

Control for the core and orbit rule of ethlabs-org/consensus-specs `3c2f7efb5`.

It asks the question of `Floor.lean`, which stays as the control of the old reserve sum.

From Izar the base reward per increment has a divisor that reads the active stake.

The divisor is `integer_squareroot(get_total_active_stake(state))`.

That is izar/beacon-chain.md:1750-1756.

The stake is `get_total_balance` over every active validator (izar/beacon-chain.md:1917).

`get_total_balance` is `max(EFFECTIVE_BALANCE_INCREMENT, sum(...))` of `Gwei` values.

That is phase0/beacon-chain.md:1559.

The `max` cannot overflow, so the edge of the stake is its `uint64` sum, raising past `2^64 - 1`.

`process_attestation` reads that stake for each attester's base reward.

On the modified `core_only` input below, the attestation succeeds at a stake of `2^64 - 1`.

On the same input it fails at `2^64`.

The claim is limited to that input.

It leaves untested the orbit multiplication before the division in `get_attester_base_reward`.

That is izar/beacon-chain.md:2090, which a case whose attesters are all in the core cannot reach.

Run from the root of the repository:

```bash
lake env lean --run scripts/xmss-review/FloorIzar.lean
```

The input is the spec's attestation case `core_only`, as the spec gives it at `3c2f7efb5`.

It is under `tests/consensus/pq/minimal/izar/operations/attestation/pyspec_tests`.

The control first checks that the unchanged case gives the spec's post-state byte for byte.

It then raises the effective balance of one active validator that does not attest.

The edge values come from the case's own records, not from the code under test.
-/

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

/-- The case, relative to the root of the repository. -/
def casePath : System.FilePath :=
  "tests/consensus/pq/minimal/izar/operations/attestation/pyspec_tests/core_only"

/-- The configuration of the case: the Izar cases' schedule with the values of its `config.yaml`.

Every fork before Izar is at epoch 0 and Izar at epoch 2 (tests/consensus/pq/README.md). -/
def config : Config :=
  { Config.minimal with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 2,
    CORE_SIZE := 40, ORBIT_SIZE := 16, SHARD_COMMITTEE_PERIOD := 4,
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 16 }

/-- The value of a result, or stop with its error. -/
def get {ε α : Type} [Repr ε] (what : String) : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError s!"{what}: {reprStr e}")

/-- The bytes of an `ssz_snappy` file of the case. -/
def readCase (name : String) : IO ByteArray := do
  get name (Networking.Snappy.decompress (← IO.FS.readBinFile (casePath / name)))

/-- Stop with a message unless a check holds. -/
def check (holds : Bool) (what : String) : IO Unit := do
  unless holds do throw (IO.userError s!"check failed: {what}")
  IO.println s!"ok: {what}"

/-- `is_active_validator` (phase0/beacon-chain.md:1091), on the record. -/
def active (v : Validator) (epoch : Epoch) : Bool :=
  v.activationEpoch ≤ epoch && epoch < v.exitEpoch

/-- The state with the effective balance of one validator replaced. -/
def withEffective (s : BeaconState Preset.minimal .pq) (i : Nat) (balance : Gwei) :
    BeaconState Preset.minimal .pq :=
  let records := s.validators.data.modify i fun v => { v with effectiveBalance := balance }
  -- From Gloas the registry has no limit.
  { s with validators := .ofData records rfl }

/-- One attestation on a state, with the parent slot that the operation vectors take. -/
def attest (s : BeaconState Preset.minimal .pq) (a : Attestation Preset.minimal .pq) :
    Except TransitionError (BeaconState Preset.minimal .pq) :=
  processAttestation config .bls s s.latestBlockHeader.slot a

def main : IO Unit := do
  let pre ← get "pre"
    (SszType.deserialize (BeaconState Preset.minimal .pq) (← readCase "pre.ssz_snappy"))
  let att ← get "attestation"
    (SszType.deserialize (Attestation Preset.minimal .pq) (← readCase "attestation.ssz_snappy"))
  let postBytes ← readCase "post.ssz_snappy"
  -- The unchanged case gives the spec's state after it.
  let after ← get "the unchanged attestation" (attest pre att)
  check ((SszType.serialize after).toOption == some postBytes)
    "the unchanged case gives the spec's post-state"
  let spec ← get "post" (SszType.deserialize (BeaconState Preset.minimal .pq) postBytes)
  -- The active validators of the current epoch, and those that the attestation names.
  let epoch := getCurrentEpoch pre
  let records := pre.validators.data
  let attesters ← get "attesters" (getAttestingIndices pre att)
  let activeAt (i : Nat) : Bool := match records[i]? with
    | some v => active v epoch
    | none => false
  let quiet := (List.range records.size).filter fun i =>
    activeAt i && !attesters.contains i.toUInt64
  let some target := quiet.head?
    | throw (IO.userError "no active validator outside the attestation")
  let others := (List.range records.size).filterMap fun i =>
    if i != target && activeAt i then records[i]?.map (·.effectiveBalance.toNat) else none
  let rest := others.sum
  IO.println s!"epoch {epoch}, {records.size} validators, {attesters.length} attesters"
  IO.println s!"validator {target} is active and does not attest; the other active stake is {rest}"
  -- At `2^64 - 1` the total is that sum, and the attestation succeeds.
  let fits := withEffective pre target (2 ^ 64 - 1 - rest).toUInt64
  let total ← get "the total at 2^64 - 1" (getBaseRewardTotal config fits)
  IO.println s!"total at the edge: {total}"
  check (total.toNat == 2 ^ 64 - 1) "the base-reward total is 2^64 - 1"
  let edge ← get "the attestation at 2^64 - 1" (attest fits att)
  check ((edge.currentEpochParticipation (by decide)).data ==
        (spec.currentEpochParticipation (by decide)).data &&
      (edge.previousEpochParticipation (by decide)).data ==
        (spec.previousEpochParticipation (by decide)).data)
    "the attestation succeeds and writes the spec's participation flags"
  -- At `2^64` the sum overflows, and so does the attestation.
  let over := withEffective pre target (2 ^ 64 - rest).toUInt64
  IO.println s!"total past the edge: {reprStr (getBaseRewardTotal config over)}"
  let overflowAt : Except AccessorError Gwei → Option Nat
    | .error (.balanceOverflow total) => some total
    | _ => none
  check (overflowAt (getBaseRewardTotal config over) == some (2 ^ 64))
    "the base-reward total overflows at 2^64"
  match attest over att with
  | .error (.accessor error) =>
    check (overflowAt (.error error) == some (2 ^ 64))
      "the attestation fails with the overflow of that total"
  | other => throw (IO.userError s!"the attestation at 2^64: {reprStr (other.map fun _ => ())}")
