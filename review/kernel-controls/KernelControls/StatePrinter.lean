import EthLib.Consensus.Transition.StateTransition

/-!
# A printer of states as Lean source, and an equality the kernel decides

Shared by the kernel witnesses of pq-orbit-swarm tasks 442 and 465.

A witness that crosses several steps checks each step in its own module.

So each state between two steps must be written out as a definition.

`render` prints a PQ state as Lean source: `{ base with ... }`, with only the fields that differ.

`unhandled` names the fields that differ but that `render` does not print, so a caller can stop.

Run them under `#eval` on states computed by compiled code, then paste the output.

`stateEq` compares two states on every field but the state roots.

It compares arrays and vectors through their lists, which the kernel reduces cheaply.

The kernel reduces it on a computed state, which it does not for a derived `DecidableEq`.

The state roots are left out: comparing them makes the kernel hash a whole state.

That costs over 25 GiB at eight validators on minimal.

`eq_of_stateEq` turns `stateEq` and equal state roots into equality.
-/

namespace EthLib.Consensus.StatePrinter

open Base

/-! ## Decidable equality of states -/

/-- Arrays compared through their lists.

Lean core compares arrays by well-founded recursion on the index.

The kernel reduces that only at a cost of gigabytes for a few thousand bytes.

Lists compare by structural recursion. -/
instance (priority := high) instDecidableEqArrayOfList {α : Type} [DecidableEq α] :
    DecidableEq (Array α) := fun a b => decidable_of_iff (a.toList = b.toList) Array.toList_inj

/-- Vectors compared through their lists, as arrays are. -/
instance (priority := high) instDecidableEqVectorOfList {α : Type} [DecidableEq α] {n : Nat} :
    DecidableEq (Vector α n) := fun a b =>
  decidable_of_iff (a.toList = b.toList) ⟨Vector.toList_inj.mp, fun h => h ▸ rfl⟩

/-- A function from a decidable proposition is equal to another when their values agree. -/
instance {p : Prop} [Decidable p] {α : Type} [DecidableEq α] : DecidableEq (p → α) := fun f g =>
  if h : p then
    if e : f h = g h then .isTrue (funext fun _ => e) else .isFalse (fun eq => e (eq ▸ rfl))
  else .isTrue (funext fun x => absurd x h)

instance {f fork : Fork} {α : Type} [DecidableEq α] : DecidableEq (Since f fork α) :=
  inferInstanceAs (DecidableEq (f ≤ fork → α))

instance {f fork : Fork} {α : Type} [DecidableEq α] : DecidableEq (Until f fork α) :=
  inferInstanceAs (DecidableEq (fork < f → α))

instance {f l fork : Fork} {α : Type} [DecidableEq α] : DecidableEq (During f l fork α) :=
  inferInstanceAs (DecidableEq (f ≤ fork ∧ fork < l → α))

deriving instance DecidableEq for ExecutionPayloadBid

/-- Whether two states agree on every field but the state roots. -/
def stateEq {preset : Preset} {fork : Fork} (a b : BeaconState preset fork) : Bool :=
  decide (a.genesisTime = b.genesisTime) &&
    decide (a.genesisValidatorsRoot = b.genesisValidatorsRoot) &&
    decide (a.slot = b.slot) && decide (a.forkVersions = b.forkVersions) &&
    decide (a.latestBlockHeader = b.latestBlockHeader) && decide (a.blockRoots = b.blockRoots) &&
    decide (a.historicalRoots = b.historicalRoots) && decide (a.eth1Data = b.eth1Data) &&
    decide (a.eth1DataVotes = b.eth1DataVotes) &&
    decide (a.eth1DepositIndex = b.eth1DepositIndex) &&
    decide (a.validators = b.validators) && decide (a.balances = b.balances) &&
    decide (a.randaoMixes = b.randaoMixes) && decide (a.slashings = b.slashings) &&
    decide (a.previousEpochAttestations = b.previousEpochAttestations) &&
    decide (a.currentEpochAttestations = b.currentEpochAttestations) &&
    decide (a.previousEpochParticipation = b.previousEpochParticipation) &&
    decide (a.currentEpochParticipation = b.currentEpochParticipation) &&
    decide (a.justificationBits = b.justificationBits) &&
    decide (a.previousJustifiedCheckpoint = b.previousJustifiedCheckpoint) &&
    decide (a.currentJustifiedCheckpoint = b.currentJustifiedCheckpoint) &&
    decide (a.finalizedCheckpoint = b.finalizedCheckpoint) &&
    decide (a.inactivityScores = b.inactivityScores) &&
    decide (a.currentSyncCommittee = b.currentSyncCommittee) &&
    decide (a.nextSyncCommittee = b.nextSyncCommittee) &&
    decide (a.latestExecutionPayloadHeader = b.latestExecutionPayloadHeader) &&
    decide (a.latestBlockHash = b.latestBlockHash) &&
    decide (a.nextWithdrawalIndex = b.nextWithdrawalIndex) &&
    decide (a.nextWithdrawalValidatorIndex = b.nextWithdrawalValidatorIndex) &&
    decide (a.historicalSummaries = b.historicalSummaries) &&
    decide (a.depositRequestsStartIndex = b.depositRequestsStartIndex) &&
    decide (a.depositBalanceToConsume = b.depositBalanceToConsume) &&
    decide (a.exitBalanceToConsume = b.exitBalanceToConsume) &&
    decide (a.earliestExitEpoch = b.earliestExitEpoch) &&
    decide (a.consolidationBalanceToConsume = b.consolidationBalanceToConsume) &&
    decide (a.earliestConsolidationEpoch = b.earliestConsolidationEpoch) &&
    decide (a.pendingDeposits = b.pendingDeposits) &&
    decide (a.pendingPartialWithdrawals = b.pendingPartialWithdrawals) &&
    decide (a.pendingConsolidations = b.pendingConsolidations) &&
    decide (a.proposerLookahead = b.proposerLookahead) && decide (a.builders = b.builders) &&
    decide (a.nextWithdrawalBuilderIndex = b.nextWithdrawalBuilderIndex) &&
    decide (a.executionPayloadAvailability = b.executionPayloadAvailability) &&
    decide (a.builderPendingPayments = b.builderPendingPayments) &&
    decide (a.builderPendingWithdrawals = b.builderPendingWithdrawals) &&
    decide (a.latestExecutionPayloadBid = b.latestExecutionPayloadBid) &&
    decide (a.payloadExpectedWithdrawals = b.payloadExpectedWithdrawals) &&
    decide (a.ptcWindow = b.ptcWindow) &&
    decide (a.validatorPqRegistrations = b.validatorPqRegistrations) &&
    decide (a.builderPqRegistrations = b.builderPqRegistrations) &&
    decide (a.validatorPreregistrations = b.validatorPreregistrations) &&
    decide (a.builderPreregistrations = b.builderPreregistrations) &&
    decide (a.attestingSets = b.attestingSets) && decide (a.coreEntryBalance = b.coreEntryBalance)

/-- States that agree on every field but the state roots, and on those, are equal. -/
theorem eq_of_stateEq {preset : Preset} {fork : Fork} {a b : BeaconState preset fork}
    (same : stateEq a b = true) (roots : a.stateRoots = b.stateRoots) : a = b := by
  cases a
  cases b
  simp_all [stateEq]

/-! ## The printer -/

/-- Values separated by commas. -/
def nums {α : Type} [ToString α] (xs : List α) : String := ", ".intercalate (xs.map toString)

/-- Bytes as a vector literal, or as `Vector.replicate` when all are equal. -/
def bytes {n : Nat} (v : Vector UInt8 n) : String :=
  match v.toList with
  | x :: rest => if rest.all (· == x) then s!"Vector.replicate {n} {x}" else s!"#v[{nums v.toList}]"
  | [] => "#v[]"

/-- A vector of roots as a vector literal. -/
def roots {n : Nat} (v : Vector (Vector UInt8 32) n) : String :=
  s!"#v[{", ".intercalate (v.toList.map bytes)}]"

/-- A checkpoint as an anonymous constructor. -/
def checkpoint (c : Checkpoint) : String := s!"⟨{c.epoch}, {bytes c.root}⟩"

/-- The indices of an attesting set as an anonymous constructor. -/
def indices (a : Array ValidatorIndex) : String := s!"⟨#[{nums a.toList}], by decide⟩"

/-- A line, as characters, cut at commas into lines of at most 100 characters.

Each later piece starts with `cont`, the indent of the line plus 4. -/
partial def wrapFrom (cont line : List Char) : List (List Char) :=
  if line.length ≤ 100 then [line] else
    -- The cut is the last ", " that keeps the first piece within 99 characters, else the next one.
    let positions := (List.range line.length).filter fun i =>
      line[i]? == some ',' && line[i + 1]? == some ' '
    match (positions.filter (· < 99)).getLast? <|> positions.head? with
    | some cut =>
      if cut ≤ cont.length then [line] else
        line.take (cut + 1) :: wrapFrom cont (cont ++ line.drop (cut + 2))
    | none => [line]

/-- A line, as characters, cut at commas into lines of at most 100 characters. -/
def wrapChars (line : List Char) : List (List Char) :=
  wrapFrom (List.replicate ((line.takeWhile (· == ' ')).length + 4) ' ') line

/-- Lean source wrapped to 100 columns. -/
def wrap (source : String) : String :=
  "\n".intercalate ((source.splitOn "\n").flatMap fun line =>
    (wrapChars line.toList).map String.ofList)

/-- The fields of a state that `render` does not print and that differ between two states.

The state roots are not among them: a caller writes them as the term that computes them. -/
def unhandled {preset : Preset} (a b : BeaconState preset .pq) : List String :=
  ([("genesisTime", decide (a.genesisTime = b.genesisTime)),
    ("genesisValidatorsRoot", decide (a.genesisValidatorsRoot = b.genesisValidatorsRoot)),
    ("forkVersions", decide (a.forkVersions = b.forkVersions)),
    ("historicalRoots", decide (a.historicalRoots = b.historicalRoots)),
    ("validators", decide (a.validators = b.validators)),
    ("slashings", decide (a.slashings = b.slashings)),
    ("latestBlockHash", decide (a.latestBlockHash = b.latestBlockHash)),
    ("nextWithdrawalIndex", decide (a.nextWithdrawalIndex = b.nextWithdrawalIndex)),
    ("nextWithdrawalValidatorIndex",
      decide (a.nextWithdrawalValidatorIndex = b.nextWithdrawalValidatorIndex)),
    ("historicalSummaries", decide (a.historicalSummaries = b.historicalSummaries)),
    ("depositBalanceToConsume", decide (a.depositBalanceToConsume = b.depositBalanceToConsume)),
    ("exitBalanceToConsume", decide (a.exitBalanceToConsume = b.exitBalanceToConsume)),
    ("earliestExitEpoch", decide (a.earliestExitEpoch = b.earliestExitEpoch)),
    ("consolidationBalanceToConsume",
      decide (a.consolidationBalanceToConsume = b.consolidationBalanceToConsume)),
    ("earliestConsolidationEpoch",
      decide (a.earliestConsolidationEpoch = b.earliestConsolidationEpoch)),
    ("pendingDeposits", decide (a.pendingDeposits = b.pendingDeposits)),
    ("pendingPartialWithdrawals",
      decide (a.pendingPartialWithdrawals = b.pendingPartialWithdrawals)),
    ("pendingConsolidations", decide (a.pendingConsolidations = b.pendingConsolidations)),
    ("builders", decide (a.builders = b.builders)),
    ("nextWithdrawalBuilderIndex",
      decide (a.nextWithdrawalBuilderIndex = b.nextWithdrawalBuilderIndex)),
    ("executionPayloadAvailability",
      decide (a.executionPayloadAvailability = b.executionPayloadAvailability)),
    ("builderPendingPayments", decide (a.builderPendingPayments = b.builderPendingPayments)),
    ("builderPendingWithdrawals",
      decide (a.builderPendingWithdrawals = b.builderPendingWithdrawals)),
    ("payloadExpectedWithdrawals",
      decide (a.payloadExpectedWithdrawals = b.payloadExpectedWithdrawals)),
    ("validatorPreregistrations",
      decide (a.validatorPreregistrations = b.validatorPreregistrations)),
    ("builderPreregistrations", decide (a.builderPreregistrations = b.builderPreregistrations)),
    ("coreEntryBalance", decide (a.coreEntryBalance = b.coreEntryBalance))] :
      List (String × Bool)).filterMap fun (name, same) => if same then none else some name

/-- The PQ state `s` as the definition `name`: `{ base with ... }`, `base` being the state `prev`.

It prints the fields that differ from `prev`, except the state roots, wrapped to 100 columns.

`rootsLine`, when given, is printed as the first field, such as the term of the state roots.

`presetName` is the preset as written in the source. -/
def render {preset : Preset} (prev s : BeaconState preset .pq) (name base : String)
    (rootsLine : Option String := none) (presetName : String := "Preset.minimal") : String :=
  let h := s.latestBlockHeader
  let bid := s.latestExecutionPayloadBid (by decide)
  let ptc := (s.ptcWindow (by decide)).elements.toList.map fun c => s!"#v[{nums c.toList}]"
  let sets := (s.attestingSets (by decide)).toList.map fun a =>
    s!"⟨{a.epoch}, {indices a.core.data}, {indices a.orbit.data}, {a.orbitCandidateCount}⟩"
  let fields : List (Bool × String) := [
    (rootsLine.isSome, s!"stateRoots := {rootsLine.getD ""}"),
    (prev.slot != s.slot, s!"slot := {s.slot}"),
    (decide (prev.latestBlockHeader ≠ h), s!"latestBlockHeader := ⟨{h.slot}, {h.proposerIndex}, " ++
      s!"{bytes h.parentRoot}, {bytes h.stateRoot}, {bytes h.bodyRoot}⟩"),
    (decide (prev.blockRoots ≠ s.blockRoots),
      s!"blockRoots := .ofVector {roots s.blockRoots.elements}"),
    (decide (prev.balances ≠ s.balances),
      s!"balances := ⟨#[{nums s.balances.data.toList}], fun h => absurd h (by decide)⟩"),
    (decide (prev.randaoMixes ≠ s.randaoMixes),
      s!"randaoMixes := .ofVector {roots s.randaoMixes.elements}"),
    (decide (prev.previousEpochParticipation ≠ s.previousEpochParticipation),
      s!"previousEpochParticipation := fun _ => " ++
      s!"⟨#[{nums (s.previousEpochParticipation (by decide)).data.toList}], " ++
      "fun h => absurd h (by decide)⟩"),
    (decide (prev.currentEpochParticipation ≠ s.currentEpochParticipation),
      s!"currentEpochParticipation := fun _ => " ++
      s!"⟨#[{nums (s.currentEpochParticipation (by decide)).data.toList}], " ++
      "fun h => absurd h (by decide)⟩"),
    (decide (prev.justificationBits ≠ s.justificationBits),
      s!"justificationBits := ⟨#v[{nums s.justificationBits.bits.toList}]⟩"),
    (decide (prev.previousJustifiedCheckpoint ≠ s.previousJustifiedCheckpoint),
      s!"previousJustifiedCheckpoint := {checkpoint s.previousJustifiedCheckpoint}"),
    (decide (prev.currentJustifiedCheckpoint ≠ s.currentJustifiedCheckpoint),
      s!"currentJustifiedCheckpoint := {checkpoint s.currentJustifiedCheckpoint}"),
    (decide (prev.finalizedCheckpoint ≠ s.finalizedCheckpoint),
      s!"finalizedCheckpoint := {checkpoint s.finalizedCheckpoint}"),
    (decide (prev.inactivityScores ≠ s.inactivityScores),
      s!"inactivityScores := fun _ => " ++
      s!"⟨#[{nums (s.inactivityScores (by decide)).data.toList}], fun h => absurd h (by decide)⟩"),
    (decide (prev.proposerLookahead ≠ s.proposerLookahead),
      s!"proposerLookahead := fun _ => #v[{nums (s.proposerLookahead (by decide)).toList}]"),
    (decide (prev.ptcWindow ≠ s.ptcWindow),
      s!"ptcWindow := fun _ => .ofVector #v[{", ".intercalate ptc}]"),
    (decide (prev.attestingSets ≠ s.attestingSets),
      s!"attestingSets := fun _ => #v[{", ".intercalate sets}]"),
    (decide (prev.latestExecutionPayloadBid ≠ s.latestExecutionPayloadBid),
      s!"latestExecutionPayloadBid := fun _ => ⟨{bytes bid.parentBlockHash}, " ++
      s!"{bytes bid.parentBlockRoot}, {bytes bid.blockHash}, {bytes bid.prevRandao}, " ++
      s!"{bytes bid.feeRecipient}, {bid.gasLimit}, {bid.builderIndex}, {bid.slot}, {bid.value}, " ++
      s!"{bid.executionPayment}, ⟨#[], by decide⟩, {bytes bid.executionRequestsRoot}⟩")]
  let body := "\n".intercalate (fields.filterMap fun (changed, line) =>
    if changed then some ("  " ++ line) else none)
  wrap s!"def {name} : BeaconState {presetName} .pq := \{ {base} with\n{body} }"

end EthLib.Consensus.StatePrinter
