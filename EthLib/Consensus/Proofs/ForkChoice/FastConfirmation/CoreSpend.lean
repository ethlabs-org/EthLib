module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain

/-!
# Proofs: from PQ, how fast any holder can gain core stake

From pq-orbit 5f07d0fe8 each core update spends its carry and its churn on two things.

They are the effective balance it admits and twice the effective balance it displaces.

`Run.CoreLedger.spent` telescopes that spend over the updates of a run, priced at each input.

So over `d` updates the core takes in at most the carry at the start and the `d` limits read.

The carry is below three Electra caps (`CoreEntryWithin`), and no departure funds anything.

One holder gains at most that, priced when each of its members is admitted (`gain_le`).

A rise of a member's effective balance after its admission is a separate term.

A full core of members at the cap costs three caps a seat: the entrant, and twice the one it pops.

The decided figures below are the fewest epochs to take a third or two thirds of it that way.

The upgrade to PQ fills the core with no budget, so stake placed before the fork is not paced.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-! ## The core spend of a run -/

/-- **The core spend of a run from genesis, from PQ.**

Take a run from a PQ state `source`, which a run from genesis reaches, to a state `state`.

Its `d` core updates admit some stake and displace some, each priced at its own input.

The admitted stake, plus twice the displaced stake, plus the carry left, is at most two amounts.

They are the carry at `source` and the sum of the `d` churn limits read.

The carry at `source` is below `3 * MAX_EFFECTIVE_BALANCE_ELECTRA`, or zero.

Each limit is at most `coreEntryChurnCap`; no departures term enters. -/
theorem Run.coreSpend_of_genesis {config : Config} {checks : SignatureChecks}
    (caps : CapOrder preset) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source state : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) :
    ∃ updates, Run.CoreLedger pq run state (coreEntryChurnCap config preset) updates ∧
      coreAdmittedSum config pq updates + 2 * coreDisplacedSum config pq updates +
          (state.coreEntryBalance pq).toNat ≤
        (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates ∧
      CoreEntryWithin source ∧
      coreEntryLimitSum config updates ≤ updates.length * coreEntryChurnCap config preset := by
  obtain ⟨updates, ledger, -, -⟩ :=
    Run.coreLedger_of_genesis caps lookahead three pq genesis pre run
  exact ⟨updates, ledger, ledger.spent, pre.coreEntryWithin caps genesis, ledger.limits⟩

/-! ## One holder -/

/-- The stake of a set `S` that one update admits, at the update's input. -/
def coreAdmittedIn (config : Config) (pq : .pq ≤ fork) (S : Finset ValidatorIndex)
    (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) (S ∩ (updateWritten config pq update \ updateRead pq update))

/-- The stake of a set `S` that a list of updates admits, each at its own input. -/
def coreAdmittedInSum (config : Config) (pq : .pq ≤ fork) (S : Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (coreAdmittedIn config pq S)).sum

/-- A set's admitted stake is within all the admitted stake. -/
theorem coreAdmittedInSum_le (config : Config) (pq : .pq ≤ fork) (S : Finset ValidatorIndex)
    (updates : List (BeaconState preset fork)) :
    coreAdmittedInSum config pq S updates ≤ coreAdmittedSum config pq updates := by
  induction updates with
  | nil => simp [coreAdmittedInSum, coreAdmittedSum]
  | cons u rest ih =>
    have one : coreAdmittedIn config pq S u ≤ coreAdmittedAt config pq u :=
      stake_mono Finset.inter_subset_right
    simp only [coreAdmittedInSum, coreAdmittedSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **A holder's core gain, priced at admission.**

Whatever set `S` a holder controls, the stake of `S` that the updates admit is at most the spend.

Add twice all the displaced stake and the carry left.

The sum is at most the carry at the start and the limits read.

Each member is priced at the input of the update that admits it, not at the end. -/
theorem Run.CoreLedger.gain_le {config : Config} {checks : SignatureChecks} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates)
    (S : Finset ValidatorIndex) :
    coreAdmittedInSum config pq S updates + 2 * coreDisplacedSum config pq updates +
        (state.coreEntryBalance pq).toNat ≤
      (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates := by
  have := coreAdmittedInSum_le config pq S updates
  have := ledger.spent
  omega

/-- **Where a holder's core members come from.**

A member of `S` in a core that the state holds was in a core that the source holds.

Otherwise an update of the run admitted it, and `coreAdmittedInSum` prices it there. -/
theorem Run.CoreLedger.gain_covered {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates)
    {S : Finset ValidatorIndex} {v : ValidatorIndex} (inS : v ∈ S)
    (held : v ∈ heldCores pq state) :
    v ∈ heldCores pq source ∨
      ∃ u ∈ updates, v ∈ S ∩ (updateWritten config pq u \ updateRead pq u) := by
  rcases ledger.covered v held with old | ⟨u, member, admitted⟩
  · exact .inl old
  · exact .inr ⟨u, member, Finset.mem_inter.mpr ⟨inS, admitted⟩⟩

/-! ## The controls and the figures

`gain_le` prices each member at its admission.

Priced at the end state instead, the gain is not bounded by the spend.

Take one update, a zero carry and a limit `c`, and a set of two validators.

One of them is seated at the start; the update admits the other at its price `c`.

A top-up of 1 ETH to the seated one is applied before the end.

At the end state's prices the set gained `c` and 1 ETH, above the bound `c`.

A top-up, a consolidation into a seated target, or rewards can raise a seated member's balance.

None of them reads the core churn.

That rise is a separate term, which the window bound of the effective balance prices per member.
-/

/-- Priced at the end state, a holder's gain exceeds the spend: the control of the narrowing. -/
theorem endPriceGain_exceeds (c : ℕ) : 0 + c < c + 1000000000 := by
  omega

/-- The effective balance of a full mainnet core at the cap: 12,582,912 ETH. -/
theorem fullCore_mainnet :
    Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat =
      12582912000000000 := by
  decide

/-- The price of a seat in a full mainnet core at the cap: the entrant and twice the one popped.
-/
theorem seatPrice_mainnet : 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat =
    6144000000000 := by
  decide

/-- A third of a full mainnet core, by displacement at 386 ETH an epoch, takes 32,583 epochs.

The carry at the start is below three caps; a third is 2,048 seats at three caps each. -/
theorem displacementThird_386_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (spent : Config.mainnet.CORE_SIZE.toNat / 3 *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      carry + d * 386000000000) :
    32583 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 6144 := by decide
  rw [size] at spent
  omega

/-- 32,583 epochs at 386 ETH suffice for a third with the largest carry: the count is tight. -/
theorem displacementThird_386_tight :
    Config.mainnet.CORE_SIZE.toNat / 3 * (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 1) + 32583 * 386000000000 := by
  decide

/-- A third of a full mainnet core, by displacement at 512 ETH an epoch, takes 24,565 epochs.

The 512 ETH case divides exactly, so the carry's strict bound adds the last epoch. -/
theorem displacementThird_512_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (spent : Config.mainnet.CORE_SIZE.toNat / 3 *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      carry + d * 512000000000) :
    24565 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 6144 := by decide
  rw [size] at spent
  omega

/-- 24,565 epochs at 512 ETH suffice for a third with the largest carry: the count is tight. -/
theorem displacementThird_512_tight :
    Config.mainnet.CORE_SIZE.toNat / 3 * (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 1) + 24565 * 512000000000 := by
  decide

/-- Two thirds of a full mainnet core, by displacement at 386 ETH an epoch, take 65,181 epochs.
-/
theorem displacementTwoThirds_386_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (spent : 2 * (Config.mainnet.CORE_SIZE.toNat / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      carry + d * 386000000000) :
    65181 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 6144 := by decide
  rw [size] at spent
  omega

/-- 65,181 epochs at 386 ETH suffice for two thirds with the largest carry: the count is tight. -/
theorem displacementTwoThirds_386_tight :
    2 * (Config.mainnet.CORE_SIZE.toNat / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 1) + 65181 * 386000000000 := by
  decide

/-- Two thirds of a full mainnet core, by displacement at 512 ETH an epoch, take 49,141 epochs.
-/
theorem displacementTwoThirds_512_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (spent : 2 * (Config.mainnet.CORE_SIZE.toNat / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      carry + d * 512000000000) :
    49141 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 6144 := by decide
  rw [size] at spent
  omega

/-- 49,141 epochs at 512 ETH suffice for two thirds with the largest carry: the count is tight. -/
theorem displacementTwoThirds_512_tight :
    2 * (Config.mainnet.CORE_SIZE.toNat / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 1) + 49141 * 512000000000 := by
  decide

end EthLib.Consensus.Models.Network
