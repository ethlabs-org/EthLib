module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SharedNextCore
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift

/-!
# The voters of a call pin the justification, from PQ

From PQ only the core votes, and each branch rewrites the core at every epoch boundary.

The pin reserve then holds a core term, `pinCoreReserve`.

Within depth 4 the call's voters pin the justified checkpoints of its epoch.

Otherwise core stake was slashed.

The proof takes three laws as assumptions, each the statement of a leaf of the proof plan:

- `PinCoreLedgerLaw`: what each branch's core updates admit and displace since the split;
- `PinExitTurnoverLaw`: a core member that exits on a branch is in the call's turnover;
- `PinBalanceDriftWithin`: how the effective balances move from the split to each branch.

The core ledger prices each update at the effective balances of its own input.

`pinLedgerBridge` moves those prices to the split's, and the balance law charges it.

Each set of the drift is priced at the split state, `pinPrice`.

The departures of the pin's cohort are priced at their caps instead.

So a consolidation that raises an exiting member after the split costs nothing more.

`PinCoreLedger.lean` proves `PinCoreLedgerLaw` from the run.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The sets and prices of the PQ pin -/

/-- The core members that are slashed at `state` and were not slashed at the split.

A validator that the split state does not hold yet counts as not slashed there. -/
def pinNewlySlashed (pq : .pq ≤ fork) (split state : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (heldCoreSets split pq ∪ heldCoreSets state pq).filter fun v =>
    (slashedFlagAt split v.toNat).getD false = false ∧
      (slashedFlagAt state v.toNat).getD false = true

/-- What the new slashings of both branches can add to a rise or a fall at one epoch end.

Each costs its initial penalty at the largest balance, and two increments for the rounding.

On mainnet that is 4 ETH for each member and branch. -/
def pinSlashSlack (pq : .pq ≤ fork) (split pulled counted : BeaconState preset fork) : ℕ :=
  ((pinNewlySlashed pq split pulled).card + (pinNewlySlashed pq split counted).card) *
    (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
      2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The price of a validator in the drift of the PQ pin.

It is the effective balance at the split state.

A member of the call's near-exit cohort is priced at its cap at the call's state, at least. -/
def pinPrice (split pulled finalizedState : BeaconState preset fork) (v : ValidatorIndex) : ℕ :=
  if pinCohortMember pulled finalizedState v.toNat then
    max (PinTerms.capAt ⟨fork, pulled⟩ v.toNat) (balanceAt split v.toNat)
  else balanceAt split v.toNat

/-- A validator that leaves the core unslashed on a branch after the split's next core.

It is in a core of the split state or of the branch's last state.

At the last state it is not slashed.

Its exit is after the split's next epoch, and by the last state's epoch. -/
def PinDeparted (pq : .pq ≤ fork) (split last : BeaconState preset fork) (v : ValidatorIndex) :
    Prop :=
  v ∈ heldCoreSets split pq ∪ heldCoreSets last pq ∧
    ∃ w, last.validators.data[v.toNat]? = some w ∧ w.slashed = false ∧
      (getCurrentEpoch split).toNat + 1 < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch last).toNat

/-- A core member of a branch, slashed or not, that exits after the split's next core.

It is in a core of the split state or of the branch's last state.

Its exit is after the split's next epoch, and by the last state's epoch. -/
def PinExited (pq : .pq ≤ fork) (split last : BeaconState preset fork) (v : ValidatorIndex) :
    Prop :=
  v ∈ heldCoreSets split pq ∪ heldCoreSets last pq ∧
    ∃ w, last.validators.data[v.toNat]? = some w ∧
      (getCurrentEpoch split).toNat + 1 < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch last).toNat

/-- The validators that a list of updates admits: each update's written core outside its read core.
-/
def coreAdmittedSet (config : Config) (pq : .pq ≤ fork) :
    List (BeaconState preset fork) → Finset ValidatorIndex
  | [] => ∅
  | u :: rest => (updateWritten config pq u \ updateRead pq u) ∪ coreAdmittedSet config pq rest

/-- The validators that a list of updates displaces while they are still candidates. -/
def coreDisplacedSet (config : Config) (pq : .pq ≤ fork) :
    List (BeaconState preset fork) → Finset ValidatorIndex
  | [] => ∅
  | u :: rest => updateDisplaced config pq u ∪ coreDisplacedSet config pq rest

/-- The validators that a list of updates pops: members dropped while they are still active.

A slashed member can be among them, since it keeps its seat until its exit epoch. -/
noncomputable def corePoppedSet (config : Config) (pq : .pq ≤ fork) :
    List (BeaconState preset fork) → Finset ValidatorIndex
  | [] => ∅
  | u :: rest => updatePopped config pq u ∪ corePoppedSet config pq rest

/-- The core stake that left the cores a list of updates reads, slashed or not.

These are the departure credits of the updates, each at the effective balances of its input. -/
abbrev coreDepartedSum (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) : ℕ :=
  coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates

/-- The core updates of a branch from the split state whose written cores its last state reads.

They are the run's updates up to a state `mid` that the run passes, in the run's order.

`mid` is in the epoch before the last state's, or is in the split's epoch.

So the last update writes the last state's current core, and none writes its next core. -/
def PinBranchUpdates (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (split last : BeaconState preset fork) (updates : List (BeaconState preset fork)) : Prop :=
  ∃ (mid : BeaconState preset fork) (run : Run config checks ⟨fork, split⟩ ⟨fork, mid⟩)
    (churn : ℕ), Run.CoreLedger pq run mid churn updates ∧
    Nonempty (Run config checks ⟨fork, mid⟩ ⟨fork, last⟩) ∧
    (getCurrentEpoch mid).toNat =
      max (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1)

/-- The members that left the cores a list of updates reads, classified at the branch's last state.

Each member that left the candidates at its update is in `departed` or in `slashedOut`.

The departures are unslashed, and the slashed removals are core members slashed by `last`. -/
def PinCreditsClassified (pq : .pq ≤ fork) (split last : BeaconState preset fork)
    (updates : List (BeaconState preset fork)) (departed slashedOut : Finset ValidatorIndex) :
    Prop :=
  (∀ u ∈ updates, ∀ v ∈ updateRead pq u, leftCandidates u (getCurrentEpoch u + 2) v = true →
    v ∈ departed ∨ v ∈ slashedOut) ∧
  (∀ v ∈ departed, PinDeparted pq split last v) ∧
  (∀ v ∈ slashedOut, v ∈ heldCoreSets split pq ∪ heldCoreSets last pq ∧
    (slashedFlagAt last v.toNat).getD false = true)

/-- The core updates of one branch, from the split state to its last state, at their own prices.

Take a core of `last` from the split's epoch plus two to the epoch of `last`.

Each of its members is in the split's next core, or one of the updates admitted it.

A member of the split's next core, or of one such core, missing from a later such core was removed.

It was displaced by an update, or it left the candidates there: then it departed or was slashed.

The admitted stake and the displaced stake are each at most `budget` and the departure credits.

The last three parts follow the core update more closely, and they count slashed members too.

A member leaves only when an update pops it or at its exit, and no departure funds an entrant.

So the admitted stake and twice the popped stake together are at most `budget`.

Each stake is at the effective balances of its own update's input, as `Run.CoreLedger` sums it. -/
def PinBranchLedger (config : Config) (pq : .pq ≤ fork) (split last : BeaconState preset fork)
    (updates : List (BeaconState preset fork)) (budget : ℕ) : Prop :=
  ∃ departed slashedOut : Finset ValidatorIndex,
    -- The cores written on the branch hold the split's next core and the admitted validators.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → ∀ v ∈ coreSetAt last pq t,
        v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨
          v ∈ coreAdmittedSet config pq updates) ∧
    -- A member of the split's next core that a held core lacks was removed.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → (∃ set, getAttestingSet last pq t = .ok set) →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt last pq t →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut) ∧
    -- A member of a written core that the next written core lacks was removed.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 3 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → (∃ set, getAttestingSet last pq t = .ok set) →
      ∀ v ∈ coreSetAt last pq (t - 1), v ∉ coreSetAt last pq t →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut) ∧
    -- Every departure credit is a departure or a slashed removal at `last`.
    PinCreditsClassified pq split last updates departed slashedOut ∧
    -- The bank, the churn and the credits fund the admissions, and bound the displacements.
    coreAdmittedSum config pq updates ≤ budget + coreDepartedSum pq updates ∧
    coreDisplacedSum config pq updates ≤ budget + coreDepartedSum pq updates ∧
    -- A member of the split's next core that a held core lacks was popped or exited.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt last pq t →
        v ∈ corePoppedSet config pq updates ∨ PinExited pq split last v) ∧
    -- A member of a written core that the next written core lacks was popped or exited.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 3 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat →
      ∀ v ∈ coreSetAt last pq (t - 1), v ∉ coreSetAt last pq t →
        v ∈ corePoppedSet config pq updates ∨ PinExited pq split last v) ∧
    -- The bank and the churn alone pay for the admissions and, twice, for the popped members.
    coreAdmittedSum config pq updates + 2 * corePoppedSum config pq updates ≤ budget

/-- A branch ledger holds at a larger budget. -/
theorem PinBranchLedger.mono {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} {small large : ℕ}
    (ledger : PinBranchLedger config pq split last updates small) (le : small ≤ large) :
    PinBranchLedger config pq split last updates large := by
  unfold PinBranchLedger at ledger ⊢
  obtain ⟨departed, slashedOut, cover, removed, step, credits, admitted, displaced, kept, stepped,
    spend⟩ := ledger
  exact ⟨departed, slashedOut, cover, removed, step, credits,
    admitted.trans (Nat.add_le_add_right le _), displaced.trans (Nat.add_le_add_right le _), kept,
    stepped, spend.trans le⟩

/-- Leaf L8(i′): each branch's core updates since the split, at depth 4.

Take a split state between the call's finalized state and its pulled-up head state.

A branch from the split that ends by the epoch after the call's has updates with a ledger.

Its budget is the finalized state's `core_entry_balance` and the largest churn per epoch.

It counts the epochs from the finalized state to the split, and the branch's updates.

The prices are those of each update's input; `pinLedgerBridge` moves them to the pin's prices.

`pinCoreLedgerLaw_of_genesis` (`PinCoreLedger.lean`) proves it. -/
def PinCoreLedgerLaw (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset) :
    Prop :=
  ∀ (pq : .pq ≤ fork) (fin split pulled last : BeaconState preset fork),
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, last⟩) →
    pinDepth pulled fin ≤ 4 →
    (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    ∃ updates, PinBranchUpdates config checks pq split last updates ∧
      PinBranchLedger config pq split last updates
        ((fin.coreEntryBalance pq).toNat +
          ((getCurrentEpoch split).toNat - (getCurrentEpoch fin).toNat + updates.length) *
            pinCoreChurn config preset)

/-- The ledger bridge: from the event prices of the two branch ledgers to the pin's prices.

Branch `A` ends at the call's state, and branch `B` at the counted state.

It is the spend that the pin charges, at `price` less at the update inputs.

That spend is `B`'s admissions, twice `A`'s, and twice the members that `B` popped.

No departure funds an entrant, so departures don't enter.

It is signed: a branch whose balances rose pays back what one whose balances fell takes. -/
noncomputable def pinLedgerBridge (config : Config) (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork)) : ℤ :=
  ((stake price (coreAdmittedSet config pq updatesB) : ℕ) : ℤ) +
      2 * ((stake price (coreAdmittedSet config pq updatesA) : ℕ) : ℤ) +
      2 * ((stake price (corePoppedSet config pq updatesB) : ℕ) : ℤ) -
    (((coreAdmittedSum config pq updatesB : ℕ) : ℤ) +
      2 * ((coreAdmittedSum config pq updatesA : ℕ) : ℤ) +
      2 * ((corePoppedSum config pq updatesB : ℕ) : ℤ))

/-- Leaf L8(iii): a core member that exits on a branch costs the core charge nothing, at depth 4.

An exit booked after the split takes effect after the branch's end.

So the exit is booked before the split, and it has the same epoch on both branches.

The member is then outside the call's next core.

If the call's current core holds it, the call's turnover pays for it.

The branch did not admit it either, since only validators without a booked exit enter a core.

`pinExitTurnoverLaw_of_run` (`CoreExitEnvelope.lean`) proves it. -/
def PinExitTurnoverLaw (config : Config) (checks : SignatureChecks)
    (g : ForkedBeaconState preset) : Prop :=
  ∀ (pq : .pq ≤ fork) (fin split pulled last : BeaconState preset fork),
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, last⟩) →
    pinDepth pulled fin ≤ 4 →
    (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    ∀ v, PinExited pq split last v →
      v ∉ coreSetAt pulled pq (getCurrentEpoch pulled + 1) ∧
        ∀ updates, PinBranchUpdates config checks pq split last updates →
          v ∉ coreAdmittedSet config pq updates

/-! ## The sets of the PQ pin past depth 4

Past depth 4 a branch's core update can read a core that neither end of the branch still holds.

So the deep sets take their support from the states of the branch's run. -/

/-- A validator in a core that some state on a run from the split to `last` holds. -/
def PinRunHeld (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (split last : BeaconState preset fork) (v : ValidatorIndex) : Prop :=
  ∃ mid : BeaconState preset fork, Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, mid⟩) ∧
    Nonempty (Run config checks ⟨fork, mid⟩ ⟨fork, last⟩) ∧ v ∈ heldCoreSets mid pq

/-- A validator that leaves the core unslashed on a branch, with support along the run.

It is `PinDeparted` with `PinRunHeld` in place of the cores of the branch's two ends. -/
def PinRunDeparted (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (split last : BeaconState preset fork) (v : ValidatorIndex) : Prop :=
  PinRunHeld config checks pq split last v ∧
    ∃ w, last.validators.data[v.toNat]? = some w ∧ w.slashed = false ∧
      (getCurrentEpoch split).toNat + 1 < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch last).toNat

/-- The members that left the cores a list of updates reads, classified with support along the run.

It is `PinCreditsClassified` with `PinRunHeld` in place of the cores of the branch's two ends. -/
def PinRunCreditsClassified (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (split last : BeaconState preset fork) (updates : List (BeaconState preset fork))
    (departed slashedOut : Finset ValidatorIndex) : Prop :=
  (∀ u ∈ updates, ∀ v ∈ updateRead pq u, leftCandidates u (getCurrentEpoch u + 2) v = true →
    v ∈ departed ∨ v ∈ slashedOut) ∧
  (∀ v ∈ departed, PinRunDeparted config checks pq split last v) ∧
  (∀ v ∈ slashedOut, PinRunHeld config checks pq split last v ∧
    (slashedFlagAt last v.toNat).getD false = true)

/-- The core updates of one branch at their own prices, with credits supported along the run.

It is `PinBranchLedger` with `PinRunCreditsClassified` in place of `PinCreditsClassified`. -/
def PinRunBranchLedger (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (split last : BeaconState preset fork) (updates : List (BeaconState preset fork))
    (budget : ℕ) : Prop :=
  ∃ departed slashedOut : Finset ValidatorIndex,
    -- The cores written on the branch hold the split's next core and the admitted validators.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → ∀ v ∈ coreSetAt last pq t,
        v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨
          v ∈ coreAdmittedSet config pq updates) ∧
    -- A member of the split's next core that a held core lacks was removed.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → (∃ set, getAttestingSet last pq t = .ok set) →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt last pq t →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut) ∧
    -- A member of a written core that the next written core lacks was removed.
    (∀ t : Epoch, (getCurrentEpoch split).toNat + 3 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch last).toNat → (∃ set, getAttestingSet last pq t = .ok set) →
      ∀ v ∈ coreSetAt last pq (t - 1), v ∉ coreSetAt last pq t →
        v ∈ coreDisplacedSet config pq updates ∨ v ∈ departed ∨ v ∈ slashedOut) ∧
    -- Every departure credit is a departure or a slashed removal, supported along the run.
    PinRunCreditsClassified config checks pq split last updates departed slashedOut ∧
    -- The bank, the churn and the credits fund the admissions, and bound the displacements.
    coreAdmittedSum config pq updates ≤ budget + coreDepartedSum pq updates ∧
    coreDisplacedSum config pq updates ≤ budget + coreDepartedSum pq updates

/-- The core updates of each branch since the split, at every depth, with run-supported credits.

It is `PinCoreLedgerLaw` without the depth bound, and with `PinRunBranchLedger`.

`pinRunLedgerLaw_of_genesis` (`PinCoreLedger.lean`) proves it. -/
def PinRunLedgerLaw (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset) :
    Prop :=
  ∀ (pq : .pq ≤ fork) (fin split pulled last : BeaconState preset fork),
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, last⟩) →
    (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    ∃ updates, PinBranchUpdates config checks pq split last updates ∧
      PinRunBranchLedger config checks pq split last updates
        (3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          pinDepth pulled fin * pinCoreChurn config preset)

/-- Keys whose exits a branch booked after the split, each at the price it booked.

Each has a departure charge on the given run from the split to the branch's end.

Its booked price is the charge's amount: the effective balance before the booking step.

The run is given, so the repricing reads the falls of the same run's epoch ends. -/
def PinPostBooked (config : Config) (checks : SignatureChecks)
    {split last : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ) : Prop :=
  ∀ v ∈ post, ∃ charge ∈ run.departureCharges, charge.index = v.toNat ∧ charge.amount = booked v

/-- What leaves the core unslashed on a branch past depth 4, up to `pinDeepLimit`.

The departures are supported along the run.

The cohort charge pays all but the bookings after the split, at `pinPrice`.

Those bookings, `post`, fit `pinPostEnvelope` at their booked prices; the call's branch has none.

That envelope adds, once, what `fin`'s queues carry above the PQ churns, `pinCarryExcess fin`.

No key of `post` is in the call's near-exit cohort: the cohort charge pays those.

`pinRunExitLaw_of_run` (`CoreExitEnvelope.lean`) proves it. -/
def PinRunExitLaw (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset) :
    Prop :=
  ∀ (pq : .pq ≤ fork) (fin split pulled last : BeaconState preset fork),
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    ∀ toLast : Run config checks ⟨fork, split⟩ ⟨fork, last⟩,
    pinDepth pulled fin ≤ pinDeepLimit preset →
    (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    ∀ departed : Finset ValidatorIndex,
      (∀ v ∈ departed, PinRunDeparted config checks pq split last v) →
      ∃ post ⊆ departed, ∃ booked : ValidatorIndex → ℕ,
        PinPostBooked config checks toLast post booked ∧
        (∀ v ∈ post, pinCohortMember pulled fin v.toNat = false) ∧ (last = pulled → post = ∅) ∧
        stake booked post ≤
          pinPostEnvelope config preset (pinDepth pulled fin)
            (pinCarryExcess (config := config) fin) ∧
        stake (pinPrice split pulled fin) (departed \ post) ≤ pinCohort pulled fin

/-- The ledger bridge past depth 4, from the event prices of the two ledgers to the pin's prices.

Past depth 4 the call's branch also pays its displacements once.

The spend is `B`'s admissions, twice `A`'s, twice `B`'s displacements and `A`'s displacements.

So each branch's credits and removals count three times. -/
def pinDeepLedgerBridge (config : Config) (pq : .pq ≤ fork) (price : ValidatorIndex → ℕ)
    (updatesA updatesB : List (BeaconState preset fork))
    (removedA removedB : Finset ValidatorIndex) : ℤ :=
  ((stake price (coreAdmittedSet config pq updatesB) : ℕ) : ℤ) +
      2 * ((stake price (coreAdmittedSet config pq updatesA) : ℕ) : ℤ) +
      2 * ((stake price (coreDisplacedSet config pq updatesB) : ℕ) : ℤ) +
      ((stake price (coreDisplacedSet config pq updatesA) : ℕ) : ℤ) -
    (((coreAdmittedSum config pq updatesB : ℕ) : ℤ) +
      2 * ((coreAdmittedSum config pq updatesA : ℕ) : ℤ) +
      2 * ((coreDisplacedSum config pq updatesB : ℕ) : ℤ) +
      ((coreDisplacedSum config pq updatesA : ℕ) : ℤ)) +
    (3 * ((coreDepartedSum pq updatesA : ℕ) : ℤ) + 3 * ((coreDepartedSum pq updatesB : ℕ) : ℤ) -
      (3 * ((stake price removedA : ℕ) : ℤ) + 3 * ((stake price removedB : ℕ) : ℤ)))

/-! ## The drift of the core, set by set -/

namespace PinPq

variable {ν : Type} [DecidableEq ν]

/-- The stake of a set is the sum over a larger set of the weights of its members. -/
theorem stake_eq_sum_ite (weight : ν → ℕ) {U X : Finset ν} (sub : X ⊆ U) :
    stake weight X = ∑ v ∈ U, if v ∈ X then weight v else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]
  rfl

/-- The pin's quorum inequality, at one weight, splits into the change of the cores.

A receiver's quorum lies in its current and previous cores.

The call's voters lie in the call's current core.

Then the quorum outside the voters and the voters weigh three times at most:

```text
    2 * current_C + current_P + |current_C \ current_P| + 2 * |current_P \ current_C|
      + 3 * |previous_C \ current_C \ current_P|
```
-/
theorem quorum_le_turnover (weight : ν → ℕ) {curC prevC curP V Q : Finset ν}
    (voters : V ⊆ curP) (quorum : Q ⊆ curC ∪ prevC) :
    3 * stake weight (Q \ V) + 3 * stake weight V ≤
      2 * stake weight curC + stake weight curP +
        (stake weight (curC \ curP) + 2 * stake weight (curP \ curC) +
          3 * stake weight ((prevC \ curC) \ curP)) := by
  set U := curC ∪ prevC ∪ curP
  have hQV : Q \ V ⊆ U := fun v hv => by
    have := quorum (Finset.mem_sdiff.mp hv).1
    simp only [U, Finset.mem_union] at this ⊢
    tauto
  have hV : V ⊆ U := fun v hv => by
    simp only [U, Finset.mem_union]
    exact .inr (voters hv)
  have hC : curC ⊆ U := fun v hv => by
    simp only [U, Finset.mem_union]
    tauto
  have hP : curP ⊆ U := fun v hv => by
    simp only [U, Finset.mem_union]
    tauto
  have h1 : curC \ curP ⊆ U := fun v hv => hC (Finset.mem_sdiff.mp hv).1
  have h2 : curP \ curC ⊆ U := fun v hv => hP (Finset.mem_sdiff.mp hv).1
  have h3 : (prevC \ curC) \ curP ⊆ U := fun v hv => by
    simp only [U, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    tauto
  rw [stake_eq_sum_ite weight hQV, stake_eq_sum_ite weight hV, stake_eq_sum_ite weight hC,
    stake_eq_sum_ite weight hP, stake_eq_sum_ite weight h1, stake_eq_sum_ite weight h2,
    stake_eq_sum_ite weight h3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have vq := @quorum v
  have vv := @voters v
  simp only [Finset.mem_union, Finset.mem_sdiff] at vq ⊢
  -- Each validator is checked on its own, by the sets it belongs to.
  by_cases a : v ∈ Q <;> by_cases b : v ∈ V <;> by_cases c : v ∈ curC <;>
    by_cases d : v ∈ prevC <;> by_cases f : v ∈ curP <;> simp_all <;> omega

/-- The change of the cores is at most what the two branches admitted and removed.

A validator that joins the receiver's core was admitted on its branch, or is in the call's turnover.

A validator that leaves the call's core was admitted on the call's branch, or removed on the other.

A validator counted only through the receiver's previous core is in the call's turnover.

Otherwise the receiver's branch admitted and removed it.

The call's own turnover, read at its state, covers the cores that the split state already held.

The three regions are disjoint, so each validator pays for one of them. -/
theorem turnover_le_ledgers (weight : ν → ℕ)
    {curC prevC curP admA admB remB T1 T2 T3 : Finset ν}
    (joined : ∀ v ∈ curC, v ∉ curP → v ∈ admB ∨ v ∈ T1 ∨ v ∈ T3)
    (lost : ∀ v ∈ curP, v ∉ curC → v ∈ admA ∨ v ∈ remB ∨ v ∈ T2)
    (left : ∀ v ∈ prevC, v ∉ curC → v ∉ curP → (v ∈ admB ∧ v ∈ remB) ∨ v ∈ T3) :
    stake weight (curC \ curP) + 2 * stake weight (curP \ curC) +
        3 * stake weight ((prevC \ curC) \ curP) ≤
      stake weight admB + 2 * stake weight admA + 2 * stake weight remB +
        (3 * stake weight T3 + 2 * stake weight T2 + stake weight T1) := by
  set U := curC ∪ prevC ∪ curP ∪ admA ∪ admB ∪ remB ∪ T1 ∪ T2 ∪ T3
  have sub : ∀ {X : Finset ν}, (∀ v ∈ X, v ∈ curC ∨ v ∈ prevC ∨ v ∈ curP ∨ v ∈ admA ∨
      v ∈ admB ∨ v ∈ remB ∨ v ∈ T1 ∨ v ∈ T2 ∨ v ∈ T3) → X ⊆ U := fun h v hv => by
    simp only [U, Finset.mem_union]
    have := h v hv
    tauto
  rw [stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (U := U) (X := admB) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := admA) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := remB) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T3) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T2) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T1) (sub fun v hv => by tauto)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  simp only [Finset.mem_sdiff]
  -- Each validator lies in at most one region.
  by_cases a : v ∈ curC <;> by_cases c : v ∈ curP
  · simp only [a, c, not_true_eq_false, and_false, ite_false]
    omega
  · rcases joined v a c with h | h | h <;>
      simp only [a, c, h, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false] <;> omega
  · rcases lost v c a with h | h | h <;>
      simp only [a, c, h, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false] <;> omega
  · by_cases b : v ∈ prevC
    · -- A validator counted three times was admitted and removed on the receiver's branch.
      rcases left v b a c with ⟨h, h'⟩ | h
      · simp only [a, b, c, h, h', not_false_eq_true, and_true, ite_true, ite_false]
        omega
      · simp only [a, b, c, h, not_false_eq_true, and_true, ite_true, ite_false]
        omega
    · simp only [a, b, c, false_and, ite_false]
      omega

/-- Past depth 4 the change of the cores is also paid by what the call's branch removed, once.

A validator that joins the receiver's core can be one that the call's branch removed.

A validator counted only through the receiver's previous core can be one both branches removed.

`PinDeepCoefficients.regions_deep` checks the same bound on every membership by `decide`. -/
theorem turnover_le_ledgers_deep (weight : ν → ℕ)
    {curC prevC curP admA admB remA remB T1 T2 T3 : Finset ν}
    (joined : ∀ v ∈ curC, v ∉ curP → v ∈ admB ∨ v ∈ remA ∨ v ∈ T1 ∨ v ∈ T3)
    (lost : ∀ v ∈ curP, v ∉ curC → v ∈ admA ∨ v ∈ remB ∨ v ∈ T2)
    (left : ∀ v ∈ prevC, v ∉ curC → v ∉ curP →
      (v ∈ admB ∧ v ∈ remB) ∨ (v ∈ remA ∧ v ∈ remB) ∨ v ∈ T3) :
    stake weight (curC \ curP) + 2 * stake weight (curP \ curC) +
        3 * stake weight ((prevC \ curC) \ curP) ≤
      stake weight admB + 2 * stake weight admA + 2 * stake weight remB + stake weight remA +
        (3 * stake weight T3 + 2 * stake weight T2 + stake weight T1) := by
  set U := curC ∪ prevC ∪ curP ∪ admA ∪ admB ∪ remA ∪ remB ∪ T1 ∪ T2 ∪ T3
  have sub : ∀ {X : Finset ν}, (∀ v ∈ X, v ∈ curC ∨ v ∈ prevC ∨ v ∈ curP ∨ v ∈ admA ∨
      v ∈ admB ∨ v ∈ remA ∨ v ∈ remB ∨ v ∈ T1 ∨ v ∈ T2 ∨ v ∈ T3) → X ⊆ U := fun h v hv => by
    simp only [U, Finset.mem_union]
    have := h v hv
    tauto
  rw [stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (sub fun v hv => by simp only [Finset.mem_sdiff] at hv; tauto),
    stake_eq_sum_ite weight (U := U) (X := admB) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := admA) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := remB) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := remA) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T3) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T2) (sub fun v hv => by tauto),
    stake_eq_sum_ite weight (U := U) (X := T1) (sub fun v hv => by tauto)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  simp only [Finset.mem_sdiff]
  -- Each validator lies in at most one region.
  by_cases a : v ∈ curC <;> by_cases c : v ∈ curP
  · simp only [a, c, not_true_eq_false, and_false, ite_false]
    omega
  · rcases joined v a c with h | h | h | h <;>
      simp only [a, c, h, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false] <;> omega
  · rcases lost v c a with h | h | h <;>
      simp only [a, c, h, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true,
        ite_false] <;> omega
  · by_cases b : v ∈ prevC
    · rcases left v b a c with ⟨h, h'⟩ | ⟨h, h'⟩ | h
      · simp only [a, b, c, h, h', not_false_eq_true, and_true, ite_true, ite_false]
        omega
      · simp only [a, b, c, h, h', not_false_eq_true, and_true, ite_true, ite_false]
        omega
      · simp only [a, b, c, h, not_false_eq_true, and_true, ite_true, ite_false]
        omega
    · simp only [a, b, c, false_and, ite_false]
      omega

end PinPq

/-! ## Reads of the cores along a branch -/

/-- Two epochs with the same number read the same core. -/
theorem coreSetAt_congr {state : BeaconState preset fork} (pq : .pq ≤ fork) {t t' : Epoch}
    (same : t.toNat = t'.toNat) : coreSetAt state pq t = coreSetAt state pq t' := by
  rw [UInt64.toNat_inj.mp same]

/-- From PQ the voters of an epoch are its core. -/
theorem justificationVoters_toFinset_pq (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (epoch : Epoch) : (justificationVoters state epoch).toFinset = coreSetAt state pq epoch := by
  unfold justificationVoters coreSetAt
  simp only [pq, ↓reduceDIte]
  cases getAttestingSet state pq epoch <;> rfl

/-- From PQ a receiver's quorum lies in its current and previous cores. -/
theorem quorumVoters_subset_pq (pq : .pq ≤ fork) (state : BeaconState preset fork) :
    quorumVoters state ⊆ coreSetAt state pq (getCurrentEpoch state) ∪
      coreSetAt state pq (getPreviousEpoch state) := by
  intro v member
  have listed := (Finset.mem_filter.mp member).1
  rw [List.toFinset_append, justificationVoters_toFinset_pq pq,
    justificationVoters_toFinset_pq pq] at listed
  exact listed

/-- From PQ a core total is at least the stake of the current core. -/
theorem stake_core_le_total (pq : .pq ≤ fork) {state : BeaconState preset fork} {total : Gwei}
    (totalOk : getTotalCoreBalance state pq = .ok total) :
    stake (fun v => balanceAt state v.toNat) (coreSetAt state pq (getCurrentEpoch state)) ≤
      total.toNat := by
  obtain ⟨set, held, read⟩ := bind_ok_iff.mp totalOk
  obtain ⟨-, -, eq⟩ := getTotalBalance_ok_iff_stake.mp read
  have core : coreSetAt state pq (getCurrentEpoch state) = set.core.data.toList.toFinset := by
    unfold coreSetAt
    rw [held]
  rw [core, eq]
  exact Nat.le_max_right _ _

/-- A state that a run reaches from genesis holds the attesting set of its current epoch. -/
theorem currentSet_held_of_run (window : RingWindow preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {state : BeaconState preset fork} (run : Run config checks g ⟨fork, state⟩) :
    ∃ set, getAttestingSet state pq (getCurrentEpoch state) = .ok set := by
  have start := RingHolds.of_lt (by rw [genesis.phase0]; decide) g.state
    (getCurrentEpoch g.state).toNat
  exact (run.ringHolds window.lookahead window.three start).held_current pq

/-- A branch keeps a core of the split state while no update overwrites its slot.

The updates of the run write the slot of their epoch plus two, from the split's epoch on. -/
theorem coreSetAt_kept (window : RingWindow preset) (pq : .pq ≤ fork)
    {split last : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    {t : Epoch} {hi : ℕ}
    (other : ∀ E, (getCurrentEpoch split).toNat ≤ E → E + 1 ≤ hi → t.toNat % 3 ≠ (E + 2) % 3)
    (high : (getCurrentEpoch last).toNat ≤ hi) :
    coreSetAt last pq t = coreSetAt split pq t := by
  unfold coreSetAt
  rw [Run.getAttestingSet_kept window.lookahead window.three run pq pq other high]

/-- The membership facts of the PQ pin, in each of its six cases of epochs.

The split is at epoch `c`, and the call at `p` with `c ≤ p ≤ c + 2`.

The receiver is at `p` or `p + 1`.

A core of an epoch up to `c + 1` is the split state's on both branches.

A later core is a branch's, and its ledger accounts for it. -/
theorem pinMembership (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (pq : .pq ≤ fork) {split pulled counted : BeaconState preset fork}
    (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (heldB : ∃ set, getAttestingSet counted pq (getCurrentEpoch counted) = .ok set)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {admA admB remB : Finset ValidatorIndex}
    (coverA : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch pulled).toNat →
      ∀ v ∈ coreSetAt pulled pq t, v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨ v ∈ admA)
    (coverB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      ∀ v ∈ coreSetAt counted pq t, v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨ v ∈ admB)
    (removedB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      (∃ set, getAttestingSet counted pq t = .ok set) →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt counted pq t → v ∈ remB)
    (stepB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 3 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      (∃ set, getAttestingSet counted pq t = .ok set) →
      ∀ v ∈ coreSetAt counted pq (t - 1), v ∉ coreSetAt counted pq t → v ∈ remB) :
    let curC := coreSetAt counted pq (getCurrentEpoch counted)
    let prevC := coreSetAt counted pq (getPreviousEpoch counted)
    let curP := coreSetAt pulled pq (getCurrentEpoch pulled)
    let prevP := coreSetAt pulled pq (getPreviousEpoch pulled)
    let nextP := coreSetAt pulled pq (getCurrentEpoch pulled + 1)
    (∀ v ∈ curC, v ∉ curP → v ∈ admB ∨ v ∈ nextP \ curP ∨ v ∈ prevP \ curP) ∧
    (∀ v ∈ curP, v ∉ curC → v ∈ admA ∨ v ∈ remB ∨ v ∈ curP \ nextP) ∧
    (∀ v ∈ prevC, v ∉ curC → v ∉ curP → (v ∈ admB ∧ v ∈ remB) ∨ v ∈ prevP \ curP) := by
  dsimp only
  set c := (getCurrentEpoch split).toNat with hc
  have low : c ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  have nextNat (s : BeaconState preset fork) :
      (getCurrentEpoch s + 1).toNat = (getCurrentEpoch s).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt
      ((getCurrentEpoch_succ_lt_farFuture twoSlots s).trans FAR_FUTURE_EPOCH.toNat_lt)]
  have prevNat (s : BeaconState preset fork) :=
    getPreviousEpoch_toNat s
  -- The split's next core, its current core and its previous core, kept along each branch.
  set K := coreSetAt split pq (getCurrentEpoch split + 1)
  have keepNext {last : BeaconState preset fork}
      (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
      (high : (getCurrentEpoch last).toNat ≤ c + 2)
      {t : Epoch} (same : t.toNat = c + 1) : coreSetAt last pq t = K := by
    rw [coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by rw [same, nextNat])]
    exact coreSetAt_kept window pq run (hi := c + 2) (fun E lo hi => by
      rw [nextNat]
      omega) high
  have keepCur {last : BeaconState preset fork}
      (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
      (high : (getCurrentEpoch last).toNat ≤ c + 1)
      {t : Epoch} (same : t.toNat = c) :
      coreSetAt last pq t = coreSetAt split pq (getCurrentEpoch split) := by
    rw [coreSetAt_congr pq (t' := getCurrentEpoch split) same]
    exact coreSetAt_kept window pq run (hi := c + 1) (fun E lo hi => by omega) high
  have keepPrev {last : BeaconState preset fork}
      (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) (high : (getCurrentEpoch last).toNat ≤ c)
      {t : Epoch} (same : t.toNat = c - 1) :
      coreSetAt last pq t = coreSetAt split pq (getPreviousEpoch split) := by
    rw [coreSetAt_congr pq (t' := getPreviousEpoch split) (by rw [same, prevNat])]
    exact coreSetAt_kept window pq run (hi := c) (fun E lo hi => by omega) high
  have pN := nextNat pulled
  have pP := prevNat pulled
  have cP := prevNat counted
  set curC := coreSetAt counted pq (getCurrentEpoch counted) with hcurC
  set prevC := coreSetAt counted pq (getPreviousEpoch counted) with hprevC
  set curP := coreSetAt pulled pq (getCurrentEpoch pulled) with hcurP
  set prevP := coreSetAt pulled pq (getPreviousEpoch pulled) with hprevP
  set nextP := coreSetAt pulled pq (getCurrentEpoch pulled + 1) with hnextP
  -- The six cases of the call's and the receiver's epochs.
  rcases (show (getCurrentEpoch pulled).toNat = c ∨ (getCurrentEpoch pulled).toNat = c + 1 ∨
      (getCurrentEpoch pulled).toNat = c + 2 by omega) with hp | hp | hp <;>
    rcases (show (getCurrentEpoch counted).toNat = (getCurrentEpoch pulled).toNat ∨
      (getCurrentEpoch counted).toNat = (getCurrentEpoch pulled).toNat + 1 by omega) with hq | hq
  · -- Both at the split's epoch: the receiver holds the call's cores.
    have eC : curC = curP := by
      rw [hcurC, hcurP, keepCur runB (by omega) (by omega), keepCur runA (by omega) (by omega)]
    have eP : prevC = prevP := by
      rw [hprevC, hprevP, keepPrev runB (by omega) (by rw [cP]; omega),
        keepPrev runA (by omega) (by rw [pP]; omega)]
    rw [eC, eP]
    exact ⟨fun v a b => absurd a b, fun v a b => absurd a b,
      fun v a _ c => .inr (Finset.mem_sdiff.mpr ⟨a, c⟩)⟩
  · -- The receiver one epoch on: it counts the call's next core, and the call's core as previous.
    have eC : curC = nextP := by
      rw [hcurC, hnextP, keepNext runB (by omega) (by omega),
        keepNext runA (by omega) (by rw [pN]; omega)]
    have eP : prevC = curP := by
      rw [hprevC, hcurP, keepCur runB (by omega) (by rw [cP]; omega),
        keepCur runA (by omega) (by omega)]
    rw [eC, eP]
    exact ⟨fun v a b => .inr (.inl (Finset.mem_sdiff.mpr ⟨a, b⟩)),
      fun v a b => .inr (.inr (Finset.mem_sdiff.mpr ⟨a, b⟩)), fun v a _ c => absurd a c⟩
  · -- Both one epoch after the split: they hold the split's next core and current core.
    have eC : curC = curP := by
      rw [hcurC, hcurP, keepNext runB (by omega) (by omega), keepNext runA (by omega) (by omega)]
    have eP : prevC = prevP := by
      rw [hprevC, hprevP, keepCur runB (by omega) (by rw [cP]; omega),
        keepCur runA (by omega) (by rw [pP]; omega)]
    rw [eC, eP]
    exact ⟨fun v a b => absurd a b, fun v a b => absurd a b,
      fun v a _ c => .inr (Finset.mem_sdiff.mpr ⟨a, c⟩)⟩
  · -- The call holds the split's next core, which is the receiver's previous core.
    have eP : curP = K := keepNext runA (by omega) (by omega)
    have eQ : prevC = K := keepNext runB (by omega) (by rw [cP]; omega)
    refine ⟨fun v a b => ?_, fun v a b => ?_, fun v a _ c => ?_⟩
    · rcases coverB _ (by omega) (by omega) v a with k | adm
      · rw [eP] at b
        exact absurd k b
      · exact .inl adm
    · rw [eP] at a
      exact .inr (.inl (removedB _ (by omega) (by omega) heldB v a b))
    · rw [eQ] at a
      rw [eP] at c
      exact absurd a c
  · -- Both two epochs after the split, on their own branches.
    -- The call's previous core is the split's next core, so its turnover pays for that core.
    have eK : prevP = K := keepNext runA (by omega) (by rw [pP]; omega)
    have eQ : prevC = K := keepNext runB (by omega) (by rw [cP]; omega)
    refine ⟨fun v a b => ?_, fun v a b => ?_, fun v a b c => ?_⟩
    · rcases coverB _ (by omega) (by omega) v a with k | adm
      · exact .inr (.inr (Finset.mem_sdiff.mpr ⟨eK ▸ k, b⟩))
      · exact .inl adm
    · rcases coverA _ (by omega) (by omega) v a with k | adm
      · exact .inr (.inl (removedB _ (by omega) (by omega) heldB v k b))
      · exact .inl adm
    · rw [eQ] at a
      exact .inr (Finset.mem_sdiff.mpr ⟨eK ▸ a, c⟩)
  · -- The receiver three epochs after the split, the call two.
    have eK : prevP = K := keepNext runA (by omega) (by rw [pP]; omega)
    refine ⟨fun v a b => ?_, fun v a b => ?_, fun v a b c => ?_⟩
    · rcases coverB _ (by omega) (by omega) v a with k | adm
      · exact .inr (.inr (Finset.mem_sdiff.mpr ⟨eK ▸ k, b⟩))
      · exact .inl adm
    · rcases coverA _ (by omega) (by omega) v a with k | adm
      · exact .inr (.inl (removedB _ (by omega) (by omega) heldB v k b))
      · exact .inl adm
    · rcases coverB _ (by rw [cP]; omega) (by rw [cP]; omega) v a with k | adm
      · exact .inr (Finset.mem_sdiff.mpr ⟨eK ▸ k, c⟩)
      · -- An admitted member of the previous core that the current core lacks was removed there.
        have prior : getCurrentEpoch counted - 1 = getPreviousEpoch counted := by
          apply UInt64.toNat_inj.mp
          rw [cP, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
        exact .inl ⟨adm, stepB _ (by omega) (by omega) heldB v (prior ▸ a) b⟩

/-- The membership facts of the PQ pin when the call is three or more epochs after the split.

The call's cores are then all ones its branch wrote, so its turnover no longer covers the split's.

A member of the split's next core that the call's core lacks was removed on the call's branch.

So each change of the cores is an admission or a removal of one branch or both. -/
theorem pinMembership_deep (pq : .pq ≤ fork)
    {split pulled counted : BeaconState preset fork}
    (heldA : ∃ set, getAttestingSet pulled pq (getCurrentEpoch pulled) = .ok set)
    (heldB : ∃ set, getAttestingSet counted pq (getCurrentEpoch counted) = .ok set)
    (deep : (getCurrentEpoch split).toNat + 3 ≤ (getCurrentEpoch pulled).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    {admA admB remA remB : Finset ValidatorIndex}
    (coverA : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch pulled).toNat →
      ∀ v ∈ coreSetAt pulled pq t, v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨ v ∈ admA)
    (coverB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      ∀ v ∈ coreSetAt counted pq t, v ∈ coreSetAt split pq (getCurrentEpoch split + 1) ∨ v ∈ admB)
    (removedA : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch pulled).toNat →
      (∃ set, getAttestingSet pulled pq t = .ok set) →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt pulled pq t → v ∈ remA)
    (removedB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 2 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      (∃ set, getAttestingSet counted pq t = .ok set) →
      ∀ v ∈ coreSetAt split pq (getCurrentEpoch split + 1), v ∉ coreSetAt counted pq t → v ∈ remB)
    (stepB : ∀ t : Epoch, (getCurrentEpoch split).toNat + 3 ≤ t.toNat →
      t.toNat ≤ (getCurrentEpoch counted).toNat →
      (∃ set, getAttestingSet counted pq t = .ok set) →
      ∀ v ∈ coreSetAt counted pq (t - 1), v ∉ coreSetAt counted pq t → v ∈ remB) :
    let curC := coreSetAt counted pq (getCurrentEpoch counted)
    let prevC := coreSetAt counted pq (getPreviousEpoch counted)
    let curP := coreSetAt pulled pq (getCurrentEpoch pulled)
    (∀ v ∈ curC, v ∉ curP → v ∈ admB ∨ v ∈ remA) ∧
    (∀ v ∈ curP, v ∉ curC → v ∈ admA ∨ v ∈ remB) ∧
    (∀ v ∈ prevC, v ∉ curC → v ∉ curP → (v ∈ admB ∧ v ∈ remB) ∨ (v ∈ remA ∧ v ∈ remB)) := by
  dsimp only
  have cP := getPreviousEpoch_toNat counted
  have prior : getCurrentEpoch counted - 1 = getPreviousEpoch counted := by
    apply UInt64.toNat_inj.mp
    rw [cP, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
  refine ⟨fun v a b => ?_, fun v a b => ?_, fun v a b c => ?_⟩
  · rcases coverB _ (by omega) le_rfl v a with k | adm
    · exact .inr (removedA _ (by omega) le_rfl heldA v k b)
    · exact .inl adm
  · rcases coverA _ (by omega) le_rfl v a with k | adm
    · exact .inr (removedB _ (by omega) le_rfl heldB v k b)
    · exact .inl adm
  · -- The receiver's previous core is one that its branch wrote, so a member it lacks was removed.
    have gone : v ∈ remB := stepB _ (by omega) le_rfl heldB v (prior ▸ a) b
    rcases coverB _ (by rw [cP]; omega) (by rw [cP]; omega) v a with k | adm
    · exact .inr ⟨removedA _ (by omega) le_rfl heldA v k c, gone⟩
    · exact .inl ⟨adm, gone⟩

/-- The spend of both branches is within `pinCoreCharge`, from the budgets of their updates.

`k` counts the epochs from the finalized state to the split.

`a` counts the updates that the call's branch reads, and `b` those of the counted branch. -/
private theorem coreSpend_le_charge {carry churn admA popA admB popB k a b depth : ℕ}
    (spendA : admA + 2 * popA ≤ carry + (k + a) * churn)
    (spendB : admB + 2 * popB ≤ carry + (k + b) * churn)
    (noneA : a = 0 → admA = 0) (noneB : b = 0 → admB = 0 ∧ popB = 0)
    (fewA : k + a + 3 ≤ depth ∨ a = 0) (fewB : k + b + 2 ≤ depth ∨ b = 0) (shallow : depth ≤ 4) :
    admB + 2 * popB + 2 * admA ≤
      if depth ≤ 2 then 0 else if depth = 3 then carry + churn else 3 * carry + 4 * churn := by
  have countA : a = 0 ∨ a = 1 := by omega
  have countB : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have early : k = 0 ∨ k = 1 ∨ (a = 0 ∧ b = 0) := by omega
  rcases early with rfl | rfl | ⟨rfl, rfl⟩
  · rcases countA with rfl | rfl <;> rcases countB with rfl | rfl | rfl <;>
      split_ifs <;> omega
  · rcases countA with rfl | rfl <;> rcases countB with rfl | rfl | rfl <;>
      split_ifs <;> omega
  · have zeroA := noneA rfl
    obtain ⟨zeroB, zeroP⟩ := noneB rfl
    rw [zeroA, zeroB, zeroP]
    exact Nat.zero_le _

/-- From PQ, within depth 4, the voters of a call keep a count that the quorum outside them misses.

Take a split state after the call's finalized state.

Runs lead from it to the pulled-up head state and to a counted state.

Assume the core laws and the balance drift, which carries the ledger bridge `pinLedgerBridge`.

Then the counted quorum outside the voters is below two thirds of the counted core total.

A slashed core member keeps its seat until it exits, and its exit costs nothing here either. -/
theorem quorum_outside_lt_of_pin (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled anc counted : BeaconState preset fork}
    (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (later : getCurrentEpoch pulled ≤ getCurrentEpoch counted)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : pinDepth pulled fin ≤ 4)
    (ledger : PinCoreLedgerLaw (fork := fork) config checks g)
    (exits : PinExitTurnoverLaw (fork := fork) config checks g)
    {voters : Finset ValidatorIndex}
    (votersCore : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    -- The balance drift, with the bridge of the two branches' ledgers on its left.
    (drift : ∀ (updatesA updatesB : List (BeaconState preset fork)),
      PinBranchUpdates config checks pq split pulled updatesA →
      PinBranchUpdates config checks pq split counted updatesB →
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat)
            (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters +
          pinTurnover pulled pq + pinCallAllowance config pulled anc fin +
          38 * pinSlashSlack pq split pulled counted : ℕ) : ℤ))
    {total pulledTotal : Gwei} (totalOk : getTotalCoreBalance counted pq = .ok total)
    (pulledTotalOk : getTotalCoreBalance pulled pq = .ok pulledTotal) {margin : ℕ}
    (quorum : pulledTotal.toNat + (margin + pinReserve config pulled anc fin) <
      3 * stake (fun v => balanceAt pulled v.toNat) voters)
    -- The margin pays for the members that a branch newly slashed.
    (covered : 38 * pinSlashSlack pq split pulled counted ≤ margin) :
    3 * stake (fun v => balanceAt counted v.toNat) {v ∈ quorumVoters counted | ¬ v ∈ voters} <
      2 * total.toNat := by
  have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitLe : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have laterNat := UInt64.le_iff_toNat_le.mp later
  have depthNat : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2 := by
    unfold pinDepth at shallow
    omega
  -- Each branch has updates with a ledger, and the budget pays its admissions and pops.
  obtain ⟨updatesA, tieA, _, _, coverA, -, -, -, -, -, -, -, spendA⟩ :=
    ledger pq fin split pulled pulled ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toPulled⟩ shallow (by omega)
  obtain ⟨updatesB, tieB, _, _, coverB, -, -, -, -, -, keptB, stepB, spendB⟩ :=
    ledger pq fin split pulled counted ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toCounted⟩ shallow near
  have bridged := drift updatesA updatesB tieA tieB
  unfold pinLedgerBridge at bridged
  -- The core members that exit on the counted branch, slashed or not.
  classical
  set exitB := (heldCoreSets split pq ∪ heldCoreSets counted pq).filter fun v =>
    PinExited pq split counted v
  have exited {v : ValidatorIndex} (member : v ∈ exitB) :=
    exits pq fin split pulled counted ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toCounted⟩ shallow near v
      (Finset.mem_filter.mp member).2
  set price := pinPrice split pulled fin
  -- A removal is a pop or an exit.
  set popB := corePoppedSet config pq updatesB
  have intoRem {v : ValidatorIndex} (h : v ∈ popB ∨ PinExited pq split counted v) :
      v ∈ popB ∪ exitB :=
    Finset.mem_union.mpr (h.imp_right fun exited => Finset.mem_filter.mpr ⟨exited.1, exited⟩)
  have heldB := currentSet_held_of_run window pq genesis ((toFin.append fromFin).append toCounted)
  -- The membership facts, case by case of the epochs.
  obtain ⟨joined, lost, left⟩ := pinMembership window twoSlots pq toPulled toCounted heldB
    depthNat laterNat near (admA := coreAdmittedSet config pq updatesA)
    (admB := coreAdmittedSet config pq updatesB) (remB := popB ∪ exitB)
    coverA coverB (fun t ht hl _ v hv hn => intoRem (keptB t ht hl v hv hn))
    (fun t ht hl _ v hv hn => intoRem (stepB t ht hl v hv hn))
  -- The call's turnover pays for a member that exits, so only the pops count as removals.
  have lost : ∀ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled),
      v ∉ coreSetAt counted pq (getCurrentEpoch counted) →
        v ∈ coreAdmittedSet config pq updatesA ∨ v ∈ popB ∨
          v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) \
            coreSetAt pulled pq (getCurrentEpoch pulled + 1) := by
    intro v inside gone
    rcases lost v inside gone with admitted | removed | turned
    · exact .inl admitted
    · rcases Finset.mem_union.mp removed with popped | exit
      · exact .inr (.inl popped)
      · exact .inr (.inr (Finset.mem_sdiff.mpr ⟨inside, (exited exit).1⟩))
    · exact .inr (.inr turned)
  have left : ∀ v ∈ coreSetAt counted pq (getPreviousEpoch counted),
      v ∉ coreSetAt counted pq (getCurrentEpoch counted) →
        v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) →
          (v ∈ coreAdmittedSet config pq updatesB ∧ v ∈ popB) ∨
            v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) \
              coreSetAt pulled pq (getCurrentEpoch pulled) := by
    intro v inside gone outside
    rcases left v inside gone outside with ⟨admitted, removed⟩ | turned
    · rcases Finset.mem_union.mp removed with popped | exit
      · exact .inl ⟨admitted, popped⟩
      · exact absurd admitted ((exited exit).2 updatesB tieB)
    · exact .inr turned
  have moved := PinPq.turnover_le_ledgers price joined lost left
  have split3 := PinPq.quorum_le_turnover price votersCore (quorumVoters_subset_pq pq counted)
  have turnoverEq : coreTurnoverAt price pulled pq =
      3 * stake price (coreSetAt pulled pq (getPreviousEpoch pulled) \
          coreSetAt pulled pq (getCurrentEpoch pulled)) +
        2 * stake price (coreSetAt pulled pq (getCurrentEpoch pulled) \
          coreSetAt pulled pq (getCurrentEpoch pulled + 1)) +
        stake price (coreSetAt pulled pq (getCurrentEpoch pulled + 1) \
          coreSetAt pulled pq (getCurrentEpoch pulled)) := rfl
  -- The reserve at depth 4 or less holds the core charge and the call's turnover.
  have reserveEq : pinReserve config pulled anc fin = pinCallAllowance config pulled anc fin +
      (pinCoreCharge config preset (pinDepth pulled fin) (fin.coreEntryBalance pq).toNat +
        pinTurnover pulled pq) := by
    rw [pinReserve_of_pq pq config shallow]
    simp only [pinCoreReserve, pq, shallow, ↓reduceDIte, ↓reduceIte]
  -- Each branch's updates run from the split to the epoch before its last state's.
  have lengthOf {last : BeaconState preset fork} {updates : List (BeaconState preset fork)}
      (tie : PinBranchUpdates config checks pq split last updates) :
      (getCurrentEpoch split).toNat + updates.length =
        max (getCurrentEpoch split).toNat ((getCurrentEpoch last).toNat - 1) := by
    obtain ⟨_, _, _, core, -, epoch⟩ := tie
    rw [← epoch]
    exact core.length
  have lengthA := lengthOf tieA
  have lengthB := lengthOf tieB
  -- The two budgets pay the spend of both branches.
  have charged : coreAdmittedSum config pq updatesB + 2 * corePoppedSum config pq updatesB +
        2 * coreAdmittedSum config pq updatesA ≤
      pinCoreCharge config preset (pinDepth pulled fin) (fin.coreEntryBalance pq).toNat := by
    unfold pinCoreCharge
    refine coreSpend_le_charge spendA spendB (fun none => ?_) (fun none => ?_) ?_ ?_ shallow
    · rw [List.length_eq_zero_iff.mp none]
      simp [coreAdmittedSum]
    · rw [List.length_eq_zero_iff.mp none]
      simp [coreAdmittedSum, corePoppedSum]
    · unfold pinDepth
      omega
    · unfold pinDepth
      omega
  have totalC := stake_core_le_total pq totalOk
  have totalP := stake_core_le_total pq pulledTotalOk
  rw [← Finset.sdiff_eq_filter]
  rw [reserveEq] at quorum
  omega

/-- From PQ past depth 4, up to `pinDeepLimit`, the call's voters keep a count the quorum misses.

It is `quorum_outside_lt_of_pin` with the deep laws and the deep balance drift.

The call's branch also pays its removals once, and the credits are supported along the run.

No core member that a state of either branch holds is slashed at that branch's end. -/
theorem quorum_outside_lt_of_deep_pin (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {fin split pulled anc counted : BeaconState preset fork}
    (toFin : Run config checks g ⟨fork, fin⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (later : getCurrentEpoch pulled ≤ getCurrentEpoch counted)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (deep : 4 < pinDepth pulled fin) (guarded : pinDepth pulled fin ≤ pinDeepLimit preset)
    (ledger : PinRunLedgerLaw (fork := fork) config checks g)
    (exits : PinRunExitLaw (fork := fork) config checks g)
    -- No member of a core that a state of either branch holds is slashed at the branch's end.
    (cleanA : ∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false)
    {voters : Finset ValidatorIndex}
    (votersCore : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    -- The deep balance drift, with the deep bridge of the two branches' ledgers on its left.
    (drift : ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
      PinBranchUpdates config checks pq split pulled updatesA →
      PinBranchUpdates config checks pq split counted updatesB →
      PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA →
      PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB →
      -- The counted branch's bookings after the split, outside the cohort, at their booked prices.
      ∀ (postB : Finset ValidatorIndex) (bookedB : ValidatorIndex → ℕ), postB ⊆ departedB →
      (∀ v ∈ postB, pinCohortMember pulled fin v.toNat = false) →
      PinPostBooked config checks toCounted postB bookedB →
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq +
          -- Repricing those bookings to the split's prices.
          5 * (stake (pinPrice split pulled fin) postB - stake bookedB postB) : ℕ) : ℤ) +
        pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat)
            (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters +
          pinTurnover pulled pq + pinDeepAllowance config pulled anc fin : ℕ) : ℤ))
    {total pulledTotal : Gwei} (totalOk : getTotalCoreBalance counted pq = .ok total)
    (pulledTotalOk : getTotalCoreBalance pulled pq = .ok pulledTotal) {margin : ℕ}
    (quorum : pulledTotal.toNat + (margin + pinReserve config pulled anc fin) <
      3 * stake (fun v => balanceAt pulled v.toNat) voters) :
    3 * stake (fun v => balanceAt counted v.toNat) {v ∈ quorumVoters counted | ¬ v ∈ voters} <
      2 * total.toNat := by
  have laterNat := UInt64.le_iff_toNat_le.mp later
  -- Each branch has updates with a ledger, and a bound on its departures.
  obtain ⟨updatesA, tieA, depA, slA, coverA, keptA, -, creditsA, admLeA, dispLeA⟩ :=
    ledger pq fin split pulled pulled ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toPulled⟩ (by omega)
  obtain ⟨updatesB, tieB, depB, slB, coverB, keptB, stepB, creditsB, admLeB, dispLeB⟩ :=
    ledger pq fin split pulled counted ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toCounted⟩ near
  have departedA := creditsA.2.1
  have departedB := creditsB.2.1
  -- The call's branch books nothing after the split that its cohort does not pay.
  obtain ⟨postA, -, -, -, -, emptyA, -, depLeA⟩ :=
    exits pq fin split pulled pulled ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ toPulled guarded (by omega)
      depA departedA
  rw [emptyA rfl, Finset.sdiff_empty] at depLeA
  -- The counted branch's bookings after the split fit the envelope at their booked prices.
  obtain ⟨postB, postSub, bookedB, bookedOk, outsideB, -, postLe, cohortLeB⟩ :=
    exits pq fin split pulled counted ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ toCounted guarded near
      depB departedB
  have bridged := drift updatesA updatesB depA slA depB slB tieA tieB creditsA creditsB postB
    bookedB postSub outsideB bookedOk
  obtain ⟨-, -, slashedA⟩ := creditsA
  obtain ⟨-, -, slashedB⟩ := creditsB
  -- Repriced to the split, they cost their booked prices and the repricing term.
  --
  -- The rest, `depB \ postB`, holds every cohort key of `depB`, since `postB` has none.
  --
  -- The law's cohort bound `cohortLeB` charges the rest, so no stake leaves the bound.
  have depLeB : stake (pinPrice split pulled fin) depB ≤ pinCohort pulled fin +
      pinPostEnvelope config preset (pinDepth pulled fin) (pinCarryExcess (config := config) fin) +
      (stake (pinPrice split pulled fin) postB - stake bookedB postB) := by
    have parts := stake_union_le (w := pinPrice split pulled fin) (depB \ postB) postB
    rw [Finset.sdiff_union_of_subset postSub] at parts
    omega
  set price := pinPrice split pulled fin
  set budget :=
    3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      pinDepth pulled fin * pinCoreChurn config preset
  -- No slashed member is removed, since none is slashed.
  have noSlashA : slA = ∅ := Finset.eq_empty_of_forall_notMem fun v member => by
    obtain ⟨held, flag⟩ := slashedA v member
    rw [cleanA v held] at flag
    exact Bool.false_ne_true flag
  have noSlashB : slB = ∅ := Finset.eq_empty_of_forall_notMem fun v member => by
    obtain ⟨held, flag⟩ := slashedB v member
    rw [cleanB v held] at flag
    exact Bool.false_ne_true flag
  subst noSlashA noSlashB
  simp only [Finset.union_empty] at bridged
  unfold pinDeepLedgerBridge at bridged
  -- A removal is a displacement or an unslashed departure.
  set dispA := coreDisplacedSet config pq updatesA
  set dispB := coreDisplacedSet config pq updatesB
  set admA := coreAdmittedSet config pq updatesA
  set admB := coreAdmittedSet config pq updatesB
  have remLeA := stake_union_le (w := price) dispA depA
  have remLeB := stake_union_le (w := price) dispB depB
  have intoRem {disp dep : Finset ValidatorIndex} {v : ValidatorIndex}
      (h : v ∈ disp ∨ v ∈ dep ∨ v ∈ (∅ : Finset ValidatorIndex)) : v ∈ disp ∪ dep := by
    simp only [Finset.mem_union]
    simp only [Finset.notMem_empty, or_false] at h
    exact h
  have heldA := currentSet_held_of_run window pq genesis ((toFin.append fromFin).append toPulled)
  have heldB := currentSet_held_of_run window pq genesis ((toFin.append fromFin).append toCounted)
  have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  -- The membership facts: from the landed cases up to two epochs after the split, else deep.
  have members :
      (∀ v ∈ coreSetAt counted pq (getCurrentEpoch counted),
        v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) → v ∈ admB ∨ v ∈ dispA ∪ depA ∨
          v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1) \
            coreSetAt pulled pq (getCurrentEpoch pulled) ∨
          v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) \
            coreSetAt pulled pq (getCurrentEpoch pulled)) ∧
      (∀ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled),
        v ∉ coreSetAt counted pq (getCurrentEpoch counted) → v ∈ admA ∨ v ∈ dispB ∪ depB ∨
          v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) \
            coreSetAt pulled pq (getCurrentEpoch pulled + 1)) ∧
      (∀ v ∈ coreSetAt counted pq (getPreviousEpoch counted),
        v ∉ coreSetAt counted pq (getCurrentEpoch counted) →
        v ∉ coreSetAt pulled pq (getCurrentEpoch pulled) →
        (v ∈ admB ∧ v ∈ dispB ∪ depB) ∨ (v ∈ dispA ∪ depA ∧ v ∈ dispB ∪ depB) ∨
          v ∈ coreSetAt pulled pq (getPreviousEpoch pulled) \
            coreSetAt pulled pq (getCurrentEpoch pulled)) := by
    by_cases close : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2
    · obtain ⟨joined, lost, left⟩ := pinMembership window twoSlots pq toPulled toCounted heldB
        close laterNat near (admA := admA) (admB := admB) (remB := dispB ∪ depB) coverA coverB
        (fun t ht hl hold v hv hn => intoRem (keptB t ht hl hold v hv hn))
        (fun t ht hl hold v hv hn => intoRem (stepB t ht hl hold v hv hn))
      refine ⟨fun v a b => ?_, fun v a b => lost v a b, fun v a b c => ?_⟩
      · rcases joined v a b with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · rcases left v a b c with h | h
        · exact .inl h
        · exact .inr (.inr h)
    · obtain ⟨joined, lost, left⟩ := pinMembership_deep pq heldA heldB (by omega) laterNat
        (admA := admA) (admB := admB) (remA := dispA ∪ depA) (remB := dispB ∪ depB) coverA coverB
        (fun t ht hl hold v hv hn => intoRem (keptA t ht hl hold v hv hn))
        (fun t ht hl hold v hv hn => intoRem (keptB t ht hl hold v hv hn))
        (fun t ht hl hold v hv hn => intoRem (stepB t ht hl hold v hv hn))
      refine ⟨fun v a b => ?_, fun v a b => ?_, fun v a b c => ?_⟩
      · rcases joined v a b with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · rcases lost v a b with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · rcases left v a b c with h | h
        · exact .inl h
        · exact .inr (.inl h)
  have moved := PinPq.turnover_le_ledgers_deep price members.1 members.2.1 members.2.2
  have split3 := PinPq.quorum_le_turnover price votersCore (quorumVoters_subset_pq pq counted)
  have turnoverEq : coreTurnoverAt price pulled pq =
      3 * stake price (coreSetAt pulled pq (getPreviousEpoch pulled) \
          coreSetAt pulled pq (getCurrentEpoch pulled)) +
        2 * stake price (coreSetAt pulled pq (getCurrentEpoch pulled) \
          coreSetAt pulled pq (getCurrentEpoch pulled + 1)) +
        stake price (coreSetAt pulled pq (getCurrentEpoch pulled + 1) \
          coreSetAt pulled pq (getCurrentEpoch pulled)) := rfl
  -- The reserve past depth 4 holds the deep allowance, the deep charge and the call's turnover.
  have reserveEq := pinReserve_of_deep pq config deep guarded anc
  have chargeEq : pinDeepCoreCharge config preset (pinDepth pulled fin) (pinCohort pulled fin)
        (pinCarryExcess (config := config) fin) =
      6 * budget + 9 * pinCohort pulled fin +
        5 * pinPostEnvelope config preset (pinDepth pulled fin)
          (pinCarryExcess (config := config) fin) :=
    rfl
  have totalC := stake_core_le_total pq totalOk
  have totalP := stake_core_le_total pq pulledTotalOk
  rw [← Finset.sdiff_eq_filter]
  rw [reserveEq, chargeEq] at quorum
  omega

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption on the run, the balance side of L8: the pin's drift moves little with balances.

Take a call, a state that a receiver counts in, and a split state.

Runs lead from the call's finalized state to the split state, and from it to both states.

Price the call's voters, the counted quorum, both current cores and the call's turnover.

The prices are those of the split, `pinPrice`.

Repricing at the counted and pulled-up states' effective balances costs at most the named terms.

The same terms also pay the ledger bridge, `pinLedgerBridge`, which is signed.

It moves the two branches' core ledgers from the prices of their update inputs to `pinPrice`.

The ledgers are those of any core updates of the branches.

It covers every pair of branches, including those that part before the target's epoch.

The named terms are the call's allowance `pinCallAllowance`.

It is the larger of the quorum reserve and the weighted epoch ends, plus separate terms.

Core members can be slashed: `pinSlashSlack` pays for those that a branch newly slashed. -/
def PinBalanceDriftWithin (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) →
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    pinDepth pulled fin ≤ 4 →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ updatesA updatesB : List (BeaconState preset fork),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
        3 * stake (fun v => balanceAt pulled v.toNat) voters +
        2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
      pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB ≤
    ((2 * stake (fun v => balanceAt counted v.toNat)
          (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
        3 * stake (pinPrice split pulled fin) voters +
        pinTurnover pulled pq + pinCallAllowance config pulled anc fin +
        38 * pinSlashSlack pq split pulled counted : ℕ) : ℤ)

/-- An assumption on the run, the balance side of the PQ pin past depth 4, up to `pinDeepLimit`.

It is `PinBalanceDriftWithin` for those depths, with four changes.

The credits are supported along the run, and so is the absence of slashing.

The bridge is the deep one, `pinDeepLedgerBridge`.

The named terms are the deep allowance, `pinDeepAllowance`.

The left side adds five times the repricing of the counted branch's bookings after the split.

`pinDeepLimit` is 4, so no call is at such a depth and every run meets it.

It would be open for a higher limit. -/
def PinDeepBalanceDriftWithin (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    ∀ (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    4 < pinDepth pulled fin → pinDepth pulled fin ≤ pinDeepLimit preset →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA →
    PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB →
    -- The counted branch's bookings after the split, outside the cohort, at their booked prices.
    ∀ (postB : Finset ValidatorIndex) (bookedB : ValidatorIndex → ℕ), postB ⊆ departedB →
    (∀ v ∈ postB, pinCohortMember pulled fin v.toNat = false) →
    PinPostBooked config checks toCounted postB bookedB →
    ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
        3 * stake (fun v => balanceAt pulled v.toNat) voters +
        2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        coreTurnoverAt (pinPrice split pulled fin) pulled pq +
        -- Repricing those bookings to the split's prices, at the counted branch's weight `5`.
        5 * (stake (pinPrice split pulled fin) postB - stake bookedB postB) : ℕ) : ℤ) +
      pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
        (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
    ((2 * stake (fun v => balanceAt counted v.toNat)
          (coreSetAt counted pq (getCurrentEpoch counted)) +
        stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
        3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
        3 * stake (pinPrice split pulled fin) voters +
        pinTurnover pulled pq + pinDeepAllowance config pulled anc fin : ℕ) : ℤ)

/-- From PQ, core stake was slashed near a state that an honest store reads by the limit.

The state is a call's pulled-up head state or a state that a store counts in.

A split state reached from genesis runs to it within three epochs.

A member of a core of the split state or of the state is slashed in the state.

The member can have been slashed long before the split, and even before the anchor.

It stays in the core until its exit epoch, and every state that still holds it gives a witness.

The slashing is accountable: the slashed validator signed two conflicting messages. -/
def PinCoreSlashed (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∃ (pq : .pq ≤ fork) (split state : BeaconState preset fork) (v : ValidatorIndex),
    Nonempty (Run config checks g ⟨fork, split⟩) ∧
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch split).toNat + 3 ∧
    (∃ w ∈ J, ∃ k, (e.world k).time ≤ last ∧
      ((∃ head, ((e.world k).state w).getPulledUpHeadState config head = .ok state) ∨
        ∃ (root : Root) (base : BeaconState preset fork),
          ((e.world k).state w).blockStates[root]? = some base ∧
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state))) ∧
    v ∈ heldCoreSets split pq ∪ heldCoreSets state pq ∧
    (slashedFlagAt state v.toNat).getD false = true

/-- A state where the branches of a call and of a counted state can part.

It is after the finalized state, from the finalized epoch on, and both branches extend it. -/
def PinCommonSplit (config : Config) (checks : SignatureChecks) (finalizedEpoch : Epoch)
    (fin pulled counted split : BeaconState preset fork) : Prop :=
  finalizedEpoch ≤ getCurrentEpoch split ∧
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) ∧
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) ∧
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)

/-- From PQ within depth 4, the new slashings near call `n` of `u` cost more than its margin.

The call is read as in `PinDeepCoreSlashedAt`: its pulled-up head with its finalized state.

The other branch ends in a state that an honest store counts, in the call's epoch or the next.

The cost is that of the core members that either branch slashed after the split.

It has to exceed the margin at every state where the branches can part.

So a slashing that both branches share costs nothing: they can part after it.

Older slashings don't count: the call's reserve charges them where they matter.

The evidence is the flag that a slashing sets, not the two messages behind it. -/
def PinSlashOverAt (g : ForkedBeaconState preset) (last margin : ℕ) (u : ValidatorIndex)
    (n : ℕ) : Prop :=
  ∃ (pq : .pq ≤ fork) (node : ForkChoiceNode)
    (pulled anc fin counted base : BeaconState preset fork) (target : Checkpoint),
    -- The call, by the limit: its pulled-up head state and the finalized state it reads.
    (e.world n).time ≤ last ∧
    ((e.world n).state u).getHead config = .ok node ∧
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled ∧
    ((e.world n).state u).getCurrentTarget config node.root = .ok target ∧
    ((e.world n).state u).blockStates[target.root]? = some anc ∧
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) ∧
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) ∧
    pinDepth pulled fin ≤ 4 ∧
    -- A state that an honest store counts, as in `CountedState`, in the call's epoch or the next.
    (∃ w ∈ J, ∃ k, ∃ root : Root, (e.world k).time ≤ last ∧
      ((e.world k).state w).blockStates[root]? = some base ∧
      (counted = base ∨ ∃ (slot : Slot) (childRoot : Root) (child : BeaconBlock preset fork),
        ((e.world k).state w).blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
          slot ≤ child.slot ∧ processSlots config checks base slot = .ok counted)) ∧
    getCurrentEpoch pulled ≤ getCurrentEpoch counted ∧
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 ∧
    Nonempty (Run config checks g ⟨fork, fin⟩) ∧
    -- The two branches part somewhere.
    (∃ split, PinCommonSplit config checks anc.finalizedCheckpoint.epoch fin pulled counted split) ∧
    -- Wherever they can part, the new slashings cost more than the margin.
    ∀ split, PinCommonSplit config checks anc.finalizedCheckpoint.epoch fin pulled counted split →
      margin < 38 * pinSlashSlack pq split pulled counted

/-- `PinSlashOverAt` at a call of `u`'s list of calls, up to the one at `index`. -/
def PinSlashOver (g : ForkedBeaconState preset) (last margin : ℕ) (u : ValidatorIndex)
    (events : List ℕ) (index : ℕ) : Prop :=
  ∃ j ≤ index, ∃ n, events[j]? = some n ∧ PinSlashOverAt (e := e) g last margin u n

/-- The window of `PinDeepCoreSlashed` for a call at depth `d`, at least the stage-1 window.

The stage-1 window is `min 5 (MAX_SEED_LOOKAHEAD + 1)`.

Past it the window is the depth `d`. -/
def pinSlashWindow (preset : Preset) (depth : ℕ) : ℕ :=
  max (min 5 (preset.MAX_SEED_LOOKAHEAD.toNat + 1)) depth

/-- At depth 4 the window is 5, not `pinDeepLimit`; at depth 40 it would be 40.

Both hold on mainnet and on minimal. -/
theorem pinSlashWindow_values :
    pinSlashWindow Preset.mainnet 4 = 5 ∧
      pinSlashWindow Preset.mainnet 4 ≠ pinDeepLimit Preset.mainnet ∧
      pinSlashWindow Preset.mainnet 40 = 40 ∧
    pinSlashWindow Preset.minimal 4 = 5 ∧
      pinSlashWindow Preset.minimal 4 ≠ pinDeepLimit Preset.minimal ∧
      pinSlashWindow Preset.minimal 40 = 40 := by
  decide

/-- From PQ past depth 4, core stake was slashed near a state that an honest store reads.

It is `PinCoreSlashed` with support along the run and the window of a call's depth.

The call is call `n` of the caller `u`: its pulled-up head with its finalized state.

Its depth sets the window.

The slashed validator is in a core that a state on the run from the split to the state holds.

The slashing is accountable: the slashed validator signed two conflicting messages.

It does not state `u ∈ J`: a reader of it alone gets no honesty of `u`; the headlines supply it.
-/
def PinDeepCoreSlashedAt (g : ForkedBeaconState preset) (last : ℕ) (u : ValidatorIndex) (n : ℕ) :
    Prop :=
  ∃ (pq : .pq ≤ fork) (split state : BeaconState preset fork) (v : ValidatorIndex),
    Nonempty (Run config checks g ⟨fork, split⟩) ∧
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, state⟩) ∧
    -- The call, by the limit: its pulled-up head state and the finalized state it reads.
    (∃ (node : ForkChoiceNode) (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
      (e.world n).time ≤ last ∧
      ((e.world n).state u).getHead config = .ok node ∧
      ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled ∧
      ((e.world n).state u).getCurrentTarget config node.root = .ok target ∧
      ((e.world n).state u).blockStates[target.root]? = some anc ∧
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) ∧
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) ∧
      -- The call branches at the split, within the deep guard.
      Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) ∧
      Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) ∧
      4 < pinDepth pulled fin ∧ pinDepth pulled fin ≤ pinDeepLimit preset ∧
      -- The state is within the call's window of the split.
      (getCurrentEpoch state).toNat + 1 ≤
        (getCurrentEpoch split).toNat + pinSlashWindow preset (pinDepth pulled fin)) ∧
    (∃ w ∈ J, ∃ k, (e.world k).time ≤ last ∧
      ((∃ head, ((e.world k).state w).getPulledUpHeadState config head = .ok state) ∨
        ∃ (root : Root) (base : BeaconState preset fork),
          ((e.world k).state w).blockStates[root]? = some base ∧
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state))) ∧
    PinRunHeld config checks pq split state v ∧
    (slashedFlagAt state v.toNat).getD false = true

/-- `PinDeepCoreSlashedAt` at a call of `u`'s list of calls, up to the one at `index`.

A walk of calls up to that call reads the pins of only these calls (pq-orbit-swarm task 340). -/
def PinDeepCoreSlashed (g : ForkedBeaconState preset) (last : ℕ) (u : ValidatorIndex)
    (events : List ℕ) (index : ℕ) : Prop :=
  ∃ j ≤ index, ∃ n, events[j]? = some n ∧ PinDeepCoreSlashedAt (e := e) g last u n

/-- The deep slashing alternative holds at a call of `u`'s list, at an index up to `index`.

The caller is `u` itself, so a witness with another caller or a later index does not satisfy it. -/
theorem PinDeepCoreSlashed.call {g : ForkedBeaconState preset} {last : ℕ} {u : ValidatorIndex}
    {events : List ℕ} {index : ℕ} (slashed : PinDeepCoreSlashed (e := e) g last u events index) :
    ∃ j ≤ index, ∃ n, events[j]? = some n ∧ PinDeepCoreSlashedAt (e := e) g last u n :=
  slashed

/-- Index bound: at index 0 only the first call of the list can witness the alternative. -/
theorem PinDeepCoreSlashed.not_second {g : ForkedBeaconState preset} {last : ℕ}
    {u : ValidatorIndex} {a b : ℕ} (first : ¬ PinDeepCoreSlashedAt (e := e) g last u a) :
    ¬ PinDeepCoreSlashed (e := e) g last u [a, b] 0 := by
  rintro ⟨j, within, n, listed, slashed⟩
  obtain rfl : j = 0 := Nat.le_zero.mp within
  simp only [List.getElem?_cons_zero, Option.some.injEq] at listed
  exact first (listed ▸ slashed)

/-- Caller: the witness call is a call of `u` itself, whose store reads a head. -/
theorem PinDeepCoreSlashed.caller_head {g : ForkedBeaconState preset} {last : ℕ}
    {u : ValidatorIndex} {events : List ℕ} {index : ℕ}
    (slashed : PinDeepCoreSlashed (e := e) g last u events index) :
    ∃ j ≤ index, ∃ n node, events[j]? = some n ∧
      ((e.world n).state u).getHead config = .ok node := by
  obtain ⟨j, within, n, listed, -, -, -, -, -, -, ⟨node, -, -, -, -, -, nodeOk, -⟩, -⟩ := slashed
  exact ⟨j, within, n, node, listed, nodeOk⟩

/-- With no call in the caller's list, no deep slashing alternative holds.

Before pq-orbit-swarm task 340 any honest call at the split could witness it. -/
theorem PinDeepCoreSlashed.not_nil {g : ForkedBeaconState preset} {last : ℕ} {u : ValidatorIndex}
    {index : ℕ} : ¬ PinDeepCoreSlashed (e := e) g last u [] index := by
  rintro ⟨j, -, n, listed, -⟩
  simp at listed

/-- From PQ, the voters of call `n` of an honest caller `u` pin the call's justified checkpoints.

Otherwise the new slashings near a call cost more than the margin.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

Otherwise core stake on a run past depth 4 was slashed near such a state, `PinDeepCoreSlashedAt`.

The window of that slashing is the depth of this call.

Within depth 4 it assumes the core laws `PinCoreLedgerLaw` and `PinExitTurnoverLaw`.

It also assumes the balance drift `PinBalanceDriftWithin`.

Past depth 4, up to `pinDeepLimit`, it assumes `PinRunLedgerLaw` and `PinRunExitLaw`.

There it also assumes the open balance drift `PinDeepBalanceDriftWithin`.

Past `pinDeepLimit` the reserve holds three times the call's core, so no voter set meets the count.
-/
theorem justifiedPinnedAt_of_pq_setting [DecidablePred (· ∈ J)] {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch} {margin first last : ℕ}
    (bls : checks = .bls) (pq : .pq ≤ fork) (window : RingWindow preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      Serialization.Ssz.SszType.hashTreeRoot anchorBlock.body =
        .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (parameters : DirectSafety.Parameters preset) (delay : preset.InclusionDelayPositive)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    (unslashed : HonestCountedStatesUnslashed (e := e) last)
    -- The receiver's justified chain agrees with the caller's finalized checkpoint at its epoch.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The core laws of the two branches, and their balance drift.
    (ledger : PinCoreLedgerLaw (fork := fork) config checks g)
    (exits : PinExitTurnoverLaw (fork := fork) config checks g)
    (balance : PinBalanceDriftWithin (e := e) g last)
    -- Past depth 4: the run-supported core laws, and the open deep balance drift.
    (deepLedger : PinRunLedgerLaw (fork := fork) config checks g)
    (deepExits : PinRunExitLaw (fork := fork) config checks g)
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g last)
    {u : ValidatorIndex} (caller : u ∈ J) (n : ℕ) :
    (JustifiedPinnedAt (e := e) anchorEpoch margin first last u n ∨
        PinSlashOverAt (e := e) g last margin u n ∨
        PinDeepCoreSlashedAt (e := e) g last u n) ∨
      LegacyKeyCollision pre.legacyKeys := by
  subst bls
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  refine .inl ?_
  by_cases over : PinSlashOverAt (e := e) g last margin u n
  · exact .inr (.inl over)
  by_cases deepSlashed : PinDeepCoreSlashedAt (e := e) g last u n
  · exact .inr (.inr deepSlashed)
  refine .inl ?_
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  intro head pulled total epoch voters callTime headRead pulledOk totalOk epochOk
    target anc fin targetOk ancOk finHeld finAnchor votersOk quorum w receiver k slot _ high
    _ slotOk justifiedEpoch afterAnchorEpoch
  -- From PQ the pin counts the call's core and its total.
  simp only [pq, ↓reduceDIte] at totalOk
  simp only [justificationVoters_toFinset_pq pq] at votersOk
  have votersCore : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled) :=
    fun v member => (votersOk v member).2
  have slots := Store.slotDuration_pos slotOk
  have heldEarly := Execution.heldStatesBeforeUpgrade_of_bounded (e := e) anchored start
    anchorSlot slots positive forkWindow bounded
  obtain agree | collision := Execution.blocksAgree_or_collision (e := e) last
  swap
  · exact .inr collision
  left
  obtain ⟨node, nodeOk, rfl⟩ := headRead
  by_cases covered : pinDepth pulled fin ≤ 4 ∨ pinDepth pulled fin ≤ pinDeepLimit preset
  swap
  · -- Past `pinDeepLimit` the reserve holds three times the call's core, which holds the voters.
    exfalso
    obtain ⟨shallow, guarded⟩ := not_or.mp covered
    have deep : pinCoreReserve config pulled fin = 3 * stake (fun v => balanceAt pulled v.toNat)
        (coreSetAt pulled pq (getCurrentEpoch pulled)) := by
      simp only [pinCoreReserve, pq, shallow, guarded, ↓reduceDIte, ↓reduceIte]
    have inside := stake_mono (w := fun v => balanceAt pulled v.toNat) votersCore
    unfold pinReserve at quorum
    omega
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  have anchorEpochEq : getCurrentEpoch anchorState = anchorEpoch := by
    rw [← anchorEpochOk, anchorRun.justifiedCheckpointOk]
  have later : getCurrentEpoch anchorState <
      ((e.world k).state w).justifiedCheckpoint.epoch := by
    rw [anchorEpochEq, justifiedEpoch]
    exact afterAnchorEpoch
  have reachedA := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have reachedB := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  have nonzeroA := roots u caller n callTime
  have targetEpoch : target.epoch = epoch := Store.epoch_eq_of_getCurrentTarget epochOk targetOk
  -- The caller's finalized epoch is at most its store's epoch, which is the receiver's justified.
  have finalizedLe : ((e.world n).state u).finalizedCheckpoint.epoch ≤ epoch :=
    UInt64.le_trans (reachedA.reachable.finalized_le_justified sound)
      (reachedA.forwardReachable.justified_epoch_le_current sound slots
        (UInt64.le_of_eq anchorSlot) epochOk).1
  have justifiedLe : ((e.world n).state u).finalizedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := justifiedEpoch ▸ finalizedLe
  have ancLe : anc.finalizedCheckpoint.epoch ≤ ((e.world n).state u).finalizedCheckpoint.epoch :=
    ((reachedA.reachable.ordered_finalized sound).2) ancOk
  obtain ⟨-, -, -, ancReads⟩ :=
    Store.Reachable.finalizedState_of_blockState reachedA.reachable sound anchorSlot parameters
      nonzeroA ancOk
  have signed := (Execution.justifiedSigned_at (epoch := getCurrentEpoch anchorState) anchored
    start anchorSlot anchorHeader anchorZero slots parameters (fun _ => window) delay genesis
    pre possessed roots absent heldEarly bounded enough terminal (UInt64.le_refl _) receiver high
    slotOk later (· ∈ voters)
    fun root base state totalC held shape rootRead _ justifiedLe' near inside totalOkC => by
    -- The receiver's chain at the counting root passes the finalized block of the target state.
    have finReadRoot : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world k).state w).getCheckpointBlock root anc.finalizedCheckpoint.epoch =
          .ok anc.finalizedCheckpoint.root := by
      intro laterAnc
      have justifiedRead := pin_finRead reachedA.reachable reachedB.reachable anchorSlot
        (absent u caller n callTime) (agree u caller w receiver n k callTime high)
        (finality u caller u caller n n callTime callTime
          (reachedA.reachable.finalized_le_justified sound))
        (finality u caller w receiver n k callTime high justifiedLe) nodeOk epochOk targetOk ancLe
        (ancReads laterAnc) finalizedLe
      rw [Store.getCheckpointBlock_trans rootRead (UInt64.le_trans ancLe justifiedLe)]
      exact justifiedRead
    have counts : CountedState ((e.world k).state w) config state :=
      ⟨root, base, held, shape.imp id fun ⟨slot', childRoot, child, found, parent, le, ok⟩ =>
        ⟨.bls, slot', childRoot, child, found, parent, le, ok⟩⟩
    have reach : state = base ∨ ∃ slot, processSlots config .bls base slot = .ok state :=
      shape.imp id fun ⟨slot', _, _, _, _, _, ok⟩ => ⟨slot', ok⟩
    -- The split state of the call and the counting state.
    obtain ⟨pulledEpoch, -, split, ⟨toFin⟩, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩, finalizedS,
        laterS⟩ :=
      setting_runs_of_call anchored start anchorSlot positive genesis pre
        forkWindow bounded caller callTime pulledOk targetOk
        ancOk finHeld finAnchor ancReads receiver high (agree u caller w receiver n k callTime high)
        held reach finReadRoot
        (by rw [targetEpoch, ← justifiedEpoch]; exact justifiedLe')
        (UInt64.le_iff_toNat_le.mpr inside)
    have nearPulled : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
      rw [pulledEpoch, targetEpoch]
      rw [justifiedEpoch] at near
      exact near
    simp only [pq, ↓reduceDIte] at totalOkC
    have finLe : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    have voterFacts : ∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
        (slashedFlagAt state v.toNat).getD false = false := fun v member =>
      ⟨(votersOk v member).1, (votersOk v member).2,
        unslashed w receiver k state high counts v (votersOk v member).1⟩
    by_cases shallow : pinDepth pulled fin ≤ 4
    swap
    · -- Past depth 4, up to `pinDeepLimit`: both states are within the call's window.
      have deep : 4 < pinDepth pulled fin := Nat.lt_of_not_le shallow
      have guarded : pinDepth pulled fin ≤ pinDeepLimit preset := covered.resolve_left shallow
      have widest : pinDepth pulled fin ≤ pinSlashWindow preset (pinDepth pulled fin) :=
        le_max_right _ _
      have recentP : (getCurrentEpoch pulled).toNat + 1 ≤
          (getCurrentEpoch split).toNat + pinSlashWindow preset (pinDepth pulled fin) := by
        have bound : (getCurrentEpoch pulled).toNat + 1 ≤
            (getCurrentEpoch split).toNat + pinDepth pulled fin := by
          unfold pinDepth
          omega
        omega
      have recentC : (getCurrentEpoch state).toNat + 1 ≤
          (getCurrentEpoch split).toNat + pinSlashWindow preset (pinDepth pulled fin) := by
        have bound : (getCurrentEpoch state).toNat + 1 ≤
            (getCurrentEpoch split).toNat + pinDepth pulled fin := by
          unfold pinDepth
          omega
        omega
      -- Without slashed core stake on either run, no core member a state there holds is slashed.
      have cleanA : ∀ v, PinRunHeld config .bls pq split pulled v →
          (slashedFlagAt pulled v.toNat).getD false = false := by
        intro v member
        by_contra flagged
        exact deepSlashed ⟨pq, split, pulled, v, ⟨toFin.append fromFin⟩, ⟨toPulled⟩,
          ⟨node, pulled, anc, fin, target, callTime, nodeOk, pulledOk, targetOk,
            ancOk, finHeld, finAnchor, ⟨fromFin⟩, ⟨toPulled⟩, deep, guarded, recentP⟩,
          ⟨u, caller, n, callTime, .inl ⟨node.root, pulledOk⟩⟩, member, by simpa using flagged⟩
      have cleanB : ∀ v, PinRunHeld config .bls pq split state v →
          (slashedFlagAt state v.toNat).getD false = false := by
        intro v member
        by_contra flagged
        exact deepSlashed ⟨pq, split, state, v, ⟨toFin.append fromFin⟩, ⟨toCounted⟩,
          ⟨node, pulled, anc, fin, target, callTime, nodeOk, pulledOk, targetOk,
            ancOk, finHeld, finAnchor, ⟨fromFin⟩, ⟨toPulled⟩, deep, guarded, recentC⟩,
          ⟨w, receiver, k, high, .inr ⟨root, base, held, reach⟩⟩, member, by simpa using flagged⟩
      have drift := deepBalance pq u caller n node pulled anc fin target callTime nodeOk pulledOk
        targetOk ancOk finHeld finAnchor w receiver k root base state split high held reach
        ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ toCounted finalizedS laterS nearPulled deep guarded voters
        voterFacts cleanA cleanB
      exact quorum_outside_lt_of_deep_pin window twoSlots pq genesis toFin fromFin toPulled
        toCounted laterS nearPulled deep guarded deepLedger deepExits cleanA cleanB votersCore
        drift totalOkC totalOk quorum
    -- At some state where the two branches can part, the margin pays for their new slashings.
    obtain ⟨split, ⟨finalizedS, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩⟩, covered⟩ :
        ∃ split, PinCommonSplit config .bls anc.finalizedCheckpoint.epoch fin pulled state split ∧
          38 * pinSlashSlack pq split pulled state ≤ margin := by
      by_contra none
      exact over ⟨pq, node, pulled, anc, fin, state, base, target, callTime, nodeOk, pulledOk,
        targetOk, ancOk, finHeld, finAnchor, shallow, ⟨w, receiver, k, root, high, held, shape⟩,
        laterS, nearPulled, ⟨toFin⟩, ⟨split, finalizedS, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩⟩,
        fun other parts => Nat.lt_of_not_le fun small => none ⟨other, parts, small⟩⟩
    have drift := balance pq u caller n node pulled anc fin target callTime nodeOk pulledOk
      targetOk ancOk finHeld finAnchor w receiver k root base state split high held reach
      ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ ⟨toCounted⟩ finalizedS laterS nearPulled shallow voters
      voterFacts
    exact quorum_outside_lt_of_pin window twoSlots pq genesis toFin fromFin toPulled toCounted
      laterS nearPulled shallow ledger exits votersCore drift totalOkC totalOk
      quorum covered).resolve_right collision
  obtain ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩ := signed
  exact ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩


/-- From PQ, the voters of each call of an honest caller's walk pin its justified checkpoints.

The walk is `u`'s list of calls up to the one at `index`.

Otherwise the new slashings near a call cost more than the margin.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

Otherwise core stake on a run past depth 4 was slashed, within the window of a call of the walk.

The assumptions are those of `justifiedPinnedAt_of_pq_setting`. -/
theorem walkPinned_of_pq_setting [DecidablePred (· ∈ J)] {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch} {margin first last : ℕ}
    (bls : checks = .bls) (pq : .pq ≤ fork) (window : RingWindow preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      Serialization.Ssz.SszType.hashTreeRoot anchorBlock.body =
        .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (parameters : DirectSafety.Parameters preset) (delay : preset.InclusionDelayPositive)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    (unslashed : HonestCountedStatesUnslashed (e := e) last)
    -- The receiver's justified chain agrees with the caller's finalized checkpoint at its epoch.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The core laws of the two branches, and their balance drift.
    (ledger : PinCoreLedgerLaw (fork := fork) config checks g)
    (exits : PinExitTurnoverLaw (fork := fork) config checks g)
    (balance : PinBalanceDriftWithin (e := e) g last)
    -- Past depth 4: the run-supported core laws, and the open deep balance drift.
    (deepLedger : PinRunLedgerLaw (fork := fork) config checks g)
    (deepExits : PinRunExitLaw (fork := fork) config checks g)
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g last)
    {u : ValidatorIndex} (caller : u ∈ J) (events : List ℕ) (index : ℕ) :
    (WalkPinned (e := e) anchorEpoch margin first last u events index ∨
        PinSlashOver (e := e) g last margin u events index ∨
        PinDeepCoreSlashed (e := e) g last u events index) ∨
      LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  refine .inl ?_
  by_cases over : PinSlashOver (e := e) g last margin u events index
  · exact .inr (.inl over)
  by_cases deepSlashed : PinDeepCoreSlashed (e := e) g last u events index
  · exact .inr (.inr deepSlashed)
  refine .inl fun j within n listed => ?_
  -- Each call of the walk is pinned, since neither slashing alternative holds for it.
  rcases justifiedPinnedAt_of_pq_setting bls pq window anchored start anchorSlot anchorEpochOk
      anchorHeader anchorZero parameters delay long genesis pre possessed roots absent bounded
      enough terminal
      unslashed finality forkWindow ledger exits balance deepLedger deepExits deepBalance caller n
    with (pinned | core | deep) | legacy
  · exact pinned
  · exact absurd ⟨j, within, n, listed, core⟩ over
  · exact absurd ⟨j, within, n, listed, deep⟩ deepSlashed
  · exact absurd legacy collision
end Execution

/-! ## The core charge on mainnet

An ETH is `10 ^ 9` Gwei.

A call meets its count only if the charge is below the vote margin `(3 * p - 2) * C0`.

Here `C0` is the core's stake and `p` the voters' share; at `p = 0.8` the margin is `0.4 * C0`.
-/

/-- The reserve's churn is the core entry churn cap that the L9 producer proves. -/
theorem pinCoreChurn_eq_coreEntryChurnCap (config : Config) (preset : Preset) :
    pinCoreChurn config preset = coreEntryChurnCap config preset :=
  rfl

/-- From PQ, the reserve's envelope is the exit reserve bound at the largest PQ total. -/
theorem pinExitEnvelope_eq_exitReserveBoundWithin (pq : .pq ≤ fork) (config : Config)
    (preset : Preset) (epochs : ℕ) :
    pinExitEnvelope config preset epochs =
      exitReserveBoundWithin config preset fork (pinCoreTotal config preset) epochs := by
  simp only [pinExitEnvelope, exitReserveBoundWithin, capMaxAt_of_pq pq]

/-- On mainnet the core entry churn is 2,048 ETH per epoch.

It is the exit churn of 67,108,864 ETH, the largest PQ total: 8,192 members at 8,192 ETH. -/
theorem pinCoreChurn_mainnet : pinCoreChurn Config.mainnet Preset.mainnet = 2048 * 10 ^ 9 := by
  decide

/-- On mainnet the envelope over four epochs is 28,672 ETH.

Each epoch lands 2,048 ETH of exits and 1,024 ETH of consolidations.

Two overshoots add 16,384 ETH.
-/
theorem pinExitEnvelope_mainnet_four :
    pinExitEnvelope Config.mainnet Preset.mainnet 4 = 28672 * 10 ^ 9 := by
  decide

/-- On mainnet at depth 4, with no carry, the core charge is 8,192 ETH.

That is four churns of 2,048 ETH, before the call's turnover. -/
theorem pinCoreCharge_mainnet_four :
    pinCoreCharge Config.mainnet Preset.mainnet 4 0 = 8192 * 10 ^ 9 := by
  decide

/-- On mainnet at depth 4, the core charge at a carry of 24,576 ETH is 81,920 ETH.

The carry stays strictly below three times 8,192 ETH, so no run reaches that value.

So 81,920 ETH is a conservative upper bound on the charge. -/
theorem pinCoreCharge_mainnet_four_carry :
    pinCoreCharge Config.mainnet Preset.mainnet 4 (3 * 8192 * 10 ^ 9) = 81920 * 10 ^ 9 := by
  decide

/-- For a core of 7,168 members at 32 ETH, that upper bound is below the margin.

The margin at 80% participation is 91,750.4 ETH.

It bounds the core charge alone, not the rest of the reserve. -/
theorem pinCoreCharge_mainnet_small_core :
    5 * pinCoreCharge Config.mainnet Preset.mainnet 4 (3 * 8192 * 10 ^ 9) <
      2 * (7168 * 32 * 10 ^ 9) := by
  decide

end EthLib.Consensus.Models.Network
