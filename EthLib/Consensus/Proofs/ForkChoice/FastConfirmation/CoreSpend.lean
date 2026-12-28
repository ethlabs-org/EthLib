module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain

/-!
# Proofs: from PQ, how fast any holder can gain core stake

From PQ draft 5f07d0fe8 each core update spends its carry and its churn on two things.

They are the effective balance it admits and twice the effective balance it displaces.

`Run.CoreLedger.spent` telescopes that spend over the updates of a run, priced at each input.

So over `d` updates the core takes in at most the carry at the start and the `d` limits read.

The carry is below three Electra caps (`CoreEntryWithin`), and no departure funds anything.

One holder gains at most that, priced when each of its members is admitted (`gain_le`).

A rise of a member's effective balance after its admission is a separate term.

A full core of members at the cap costs three caps a seat: the entrant, and twice the one it pops.

The decided figures below are the fewest epochs whose budget covers a third or two thirds that way.

They are tight for the inequality.

No run that realizes the largest carry, the rankings or that throughput is exhibited.

The upgrade to PQ fills the core with no budget, so stake placed before the fork is not paced.

Pacing starts with the first regular PQ update; later admissions of that stake still pay.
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

The carry at `source` is below `3 * MAX_EFFECTIVE_BALANCE_IZAR`, or zero.

The limits sum to at most `d` times `coreEntryChurnCap`; no departures term enters. -/
theorem Run.coreSpend_of_genesis {config : Config} {checks : SignatureChecks}
    (caps : CapOrder preset) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    -- The Izar balance cap covers every balance allowed at Electra.
    (order : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source state : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) :
    ∃ updates, Run.CoreLedger pq run state (coreEntryChurnCap config preset) updates ∧
      coreAdmittedSum config pq updates + 2 * coreDisplacedSum config pq updates +
          (state.coreEntryBalance pq).toNat ≤
        (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates ∧
      CoreEntryWithin source ∧
      coreEntryLimitSum config updates ≤ updates.length * coreEntryChurnCap config preset := by
  obtain ⟨updates, ledger, -, -⟩ :=
    Run.coreLedger_of_genesis caps lookahead three pq genesis order pre run
  exact ⟨updates, ledger, ledger.spent, pre.coreEntryWithin caps genesis order, ledger.limits⟩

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

`endPriceGain_exceeds` is a pricing control: it checks the two sums, not a reachable run.

Take a zero carry and a limit `c`, and a set `S` of two validators `a` and `b`.

The start core is `{a}` and the end core `{a, b}`; an update admits `b` at its price `c`.

At the end `b` weighs `c` and 1 ETH, after a top-up, a consolidation into it, or rewards.

None of those reads the core churn.

At end prices, the set's stake in the end core less that in the start core is `c` and 1 ETH.

That is above the bound `c`.

A rise of the seated `a` would cancel in that difference; the entrant's rise does not.

It is not a one-update run: effective balances update before the core update in an epoch.

So the rise lands at a later boundary, which reads another limit as well.

That rise is a separate term, which the window bound of the effective balance prices per member.
-/

/-- Priced at the end state, a holder's gain exceeds the spend: a pricing control.

`b` is admitted at `c` and weighs `c` and 1 ETH at the end; `a` is seated throughout. -/
theorem endPriceGain_exceeds (c : ℕ) :
    let S : Finset ValidatorIndex := {0, 1}
    let startCore : Finset ValidatorIndex := {0}
    let endCore : Finset ValidatorIndex := {0, 1}
    let atAdmission : ValidatorIndex → ℕ := fun v => if v = 1 then c else 32000000000
    let atEnd : ValidatorIndex → ℕ := fun v => if v = 1 then c + 1000000000 else 32000000000
    stake atAdmission (S ∩ (endCore \ startCore)) = c ∧
      stake atEnd (S ∩ endCore) - stake atEnd (S ∩ startCore) = c + 1000000000 ∧
      0 + c < stake atEnd (S ∩ endCore) - stake atEnd (S ∩ startCore) := by
  have inter : ({0, 1} : Finset ValidatorIndex) ∩ {0, 1} = {0, 1} := Finset.inter_self _
  have start : ({0, 1} : Finset ValidatorIndex) ∩ {0} = {0} := by decide
  have admitted : ({0, 1} : Finset ValidatorIndex) ∩ ({0, 1} \ {0}) = {1} := by decide
  simp only [inter, start, admitted, stake, Finset.sum_singleton,
    Finset.sum_pair (show (0 : ValidatorIndex) ≠ 1 by decide)]
  simp

/-- The effective balance of a full mainnet core at the cap: 58,720,256 ETH. -/
theorem fullCore_mainnet :
    Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat =
      58720256000000000 := by
  decide

/-- The price of a seat in a full mainnet core at the cap: the entrant and twice the one popped.
-/
theorem seatPrice_mainnet : 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat =
    24576000000000 := by
  decide

/-- The fewest epochs whose 449 ETH budget covers a third of a full mainnet core: 130,762.

The 449 and 512 ETH budgets below are assumptions, not bounds on Izar exit churn.

The carry at the start is below three caps.

A third, the smallest set whose loss blocks justification, is `CORE_SIZE / 3 + 1`: 2,390 seats. -/
theorem displacementThird_449_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (spent : (Config.mainnet.CORE_SIZE.toNat / 3 + 1) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      carry + d * 449000000000) :
    130762 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 7168 := by decide
  rw [size] at spent
  omega

/-- 130,762 epochs at 449 ETH cover a third with the largest carry: tight for the inequality. -/
theorem displacementThird_449_tight :
    (Config.mainnet.CORE_SIZE.toNat / 3 + 1) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat - 1) + 130762 * 449000000000 := by
  decide

/-- The fewest epochs whose 512 ETH budget covers a third of a full mainnet core: 114,673.

The 512 ETH case divides exactly, so the carry's strict bound adds the last epoch. -/
theorem displacementThird_512_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (spent : (Config.mainnet.CORE_SIZE.toNat / 3 + 1) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      carry + d * 512000000000) :
    114673 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 7168 := by decide
  rw [size] at spent
  omega

/-- 114,673 epochs at 512 ETH cover a third with the largest carry: tight for the inequality. -/
theorem displacementThird_512_tight :
    (Config.mainnet.CORE_SIZE.toNat / 3 + 1) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat - 1) + 114673 * 512000000000 := by
  decide

/-- The fewest epochs whose 449 ETH budget covers two thirds of a full mainnet core: 261,524.

Two thirds is the smallest set that justifies alone, `(2 * CORE_SIZE + 2) / 3`: 4,779 seats. -/
theorem displacementTwoThirds_449_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (spent : ((2 * Config.mainnet.CORE_SIZE.toNat + 2) / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      carry + d * 449000000000) :
    261524 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 7168 := by decide
  rw [size] at spent
  omega

/-- 261,524 epochs at 449 ETH cover two thirds with the largest carry: tight for the inequality.
-/
theorem displacementTwoThirds_449_tight :
    ((2 * Config.mainnet.CORE_SIZE.toNat + 2) / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat - 1) + 261524 * 449000000000 := by
  decide

/-- The fewest epochs whose 512 ETH budget covers two thirds of a full mainnet core: 229,345. -/
theorem displacementTwoThirds_512_mainnet (carry d : ℕ)
    (within : carry < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (spent : ((2 * Config.mainnet.CORE_SIZE.toNat + 2) / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      carry + d * 512000000000) :
    229345 ≤ d := by
  rw [seatPrice_mainnet] at within spent
  have size : Config.mainnet.CORE_SIZE.toNat = 7168 := by decide
  rw [size] at spent
  omega

/-- 229,345 epochs at 512 ETH cover two thirds with the largest carry: tight for the inequality.
-/
theorem displacementTwoThirds_512_tight :
    ((2 * Config.mainnet.CORE_SIZE.toNat + 2) / 3) *
        (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ≤
      (3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat - 1) + 229345 * 512000000000 := by
  decide

end EthLib.Consensus.Models.Network
