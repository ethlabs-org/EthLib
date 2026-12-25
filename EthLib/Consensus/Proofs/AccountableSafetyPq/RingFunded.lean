module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing

/-!
# Proofs: the ring's members are credited at most what the window funds

`RingFunded` bounds what the events of a tail credit the ring of a later state.

From PQ only rewards, slashings, deposits and consolidations credit a balance.

So the credits of a position split into those four sources.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The credits of a position, by source -/

/-- What the events of one source credit position `j`. -/
def creditsAtOf (source : BalanceSource) (j : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then creditAt j e else 0).sum

/-- An event credits one position at most its credits. -/
theorem creditAt_le_credits (j : Nat) (e : BalanceEvent preset) : creditAt j e ≤ e.credits := by
  simpa using sum_creditAt_le_credits {j} e

/-- **The credits of one source to a set of positions are at most that source's credits.** -/
theorem sum_creditsAtOf_le (source : BalanceSource) (Q : Finset Nat) :
    ∀ events : List (BalanceEvent preset),
      ∑ j ∈ Q, creditsAtOf source j events ≤ creditsOf source events
  | [] => by simp [creditsAtOf, creditsOf]
  | e :: rest => by
    have ih := sum_creditsAtOf_le source Q rest
    have head := sum_creditAt_le_credits Q e
    by_cases h : e.source = source
    · simp only [creditsAtOf, creditsOf, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        if_pos h] at ih ⊢
      omega
    · simp only [creditsAtOf, creditsOf, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        if_neg h, Finset.sum_const_zero, Nat.zero_add] at ih ⊢
      omega

/-- Credits of an event with credit only from four sources go to one of them. -/
theorem creditAt_le_four (j : Nat) (e : BalanceEvent preset) (bounded : e.credits ≤ e.creditLimit)
    (sources : 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations) :
    creditAt j e ≤ (if e.source = .rewards then creditAt j e else 0) +
      (if e.source = .slashings then creditAt j e else 0) +
      (if e.source = .deposits then creditAt j e else 0) +
      (if e.source = .consolidations then creditAt j e else 0) := by
  have one := creditAt_le_credits j e
  rcases Nat.eq_zero_or_pos e.creditLimit with zero | positive
  · omega
  · rcases sources positive with h | h | h | h <;> simp [h]

/-- **A position's credits are its credits from rewards, slashings, deposits and consolidations.**

It holds when every event with credit has one of these four sources. -/
theorem credits_le_four (j : Nat) :
    ∀ events : List (BalanceEvent preset), (∀ e ∈ events, e.credits ≤ e.creditLimit) →
      (∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
        e.source = .deposits ∨ e.source = .consolidations) →
      credits j events ≤ creditsAtOf .rewards j events + creditsAtOf .slashings j events +
        creditsAtOf .deposits j events + creditsAtOf .consolidations j events
  | [], _, _ => by simp [credits, creditsAtOf]
  | e :: rest, bounded, sources => by
    have ih := credits_le_four j rest (fun e member => bounded e (.tail _ member))
      (fun e member => sources e (.tail _ member))
    have head := creditAt_le_four j e (bounded e (.head _)) (sources e (.head _))
    simp only [credits, creditsAtOf, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The deposit credits of a position, as `depositCredits` reads them. -/
theorem creditsAtOf_deposits (j : Nat) (events : List (BalanceEvent preset)) :
    creditsAtOf .deposits j events = depositCredits j events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [creditsAtOf, depositCredits, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : e.source = .deposits
    · simp [h, ih]
    · simp [h, ih]

/-! ## The events of a prefix from PQ -/

/-- **From PQ, each event of a tail's replay stays within its credit limit and has one of four
sources when it has credit.** -/
theorem events_pq {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
    (∀ e ∈ events, e.credits ≤ e.creditLimit) ∧
      (∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
        e.source = .deposits ∨ e.source = .consolidations) := by
  obtain ⟨found, foundOk, bounded⟩ := shared.balanceEvents_bounded tail genesis high
  rw [replayed] at foundOk
  cases foundOk
  exact ⟨fun e member => (bounded e member).1,
    Run.creditSources_pq genesis shared tail px replayed⟩

end EthLib.Consensus.DirectSafety
