module

public import EthLib.Consensus.Proofs.Accessors.Draw

/-! Bounds for the checked comparison of a balance-weighted draw. -/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The largest effective balance that the draw of a fork compares against.

From Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`, and from Electra before Izar the compounding cap. -/
def drawCap (preset : Preset) (fork : Base.Fork) : Nat :=
  if .izar ≤ fork then preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  else if .pectra ≤ fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  else preset.MAX_EFFECTIVE_BALANCE.toNat

/-- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
structure DrawFits (preset : Preset) (fork : Base.Fork) : Prop where
  /-- The draw compares the cap times a random value with a balance times the largest such value.

  The value takes two bytes from Electra, and one before. -/
  products : if .pectra ≤ fork then drawCap preset fork * (2 ^ 16 - 1) < 2 ^ 64
    else drawCap preset fork * (2 ^ 8 - 1) < 2 ^ 64
  /-- The shuffle that orders the candidates has at most 256 rounds, numbered from 0. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- From Electra, the draw's cap is the one `drawAccepts_eq_of_pectra` reads at the fork. -/
theorem drawCap_of_pectra (electra : .pectra ≤ fork) :
    drawCap preset fork = (if .izar ≤ fork then preset.MAX_EFFECTIVE_BALANCE_IZAR
      else preset.MAX_EFFECTIVE_BALANCE_ELECTRA).toNat := by
  unfold drawCap
  split <;> simp_all

/-- From Izar, the draw's cap is `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem drawCap_of_izar (izar : .izar ≤ fork) :
    drawCap preset fork = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  simp only [drawCap, izar, ↓reduceIte]

/-- From Electra and before Izar, the draw's cap is `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem drawCap_of_pectra_of_lt_izar (electra : .pectra ≤ fork) (early : fork < .izar) :
    drawCap preset fork = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  have before : ¬ .izar ≤ fork := Nat.not_le_of_lt early
  simp only [drawCap, before, electra, ↓reduceIte]

/-- A draw of a balance at most the cap succeeds, and accepts a balance at the cap. -/
theorem drawAccepts_ok_of_le (fits : DrawFits preset fork) (random : Bytes32) (i : Nat)
    {e : Gwei} (capped : e.toNat ≤ drawCap preset fork) :
    ∃ accepted, drawAccepts preset fork random i e = .ok accepted ∧
      (e.toNat = drawCap preset fork → accepted = true) := by
  have fits := fits.products
  by_cases electra : .pectra ≤ fork
  · rw [ite_eq_left electra] at fits
    -- From Electra the cap is the one the draw reads at the fork.
    rw [drawCap_of_pectra electra] at fits capped ⊢
    refine ⟨_, drawAccepts_eq_of_pectra preset fork electra random i e fits capped, ?_⟩
    intro atCap
    rw [atCap]
    have small : i % 16 * 2 + 1 < 32 := by have := Nat.mod_lt i (by decide : 0 < 16); omega
    have low := (random[i % 16 * 2]'(by omega)).toNat_lt
    have high := random[i % 16 * 2 + 1].toNat_lt
    exact decide_eq_true (Nat.mul_le_mul_left _ (by omega))
  · have before : ¬ .izar ≤ fork := fun izar => electra (Nat.le_trans (by decide) izar)
    rw [ite_eq_right electra] at fits
    simp only [drawCap, before, electra, ↓reduceIte] at fits capped ⊢
    refine ⟨_, drawAccepts_eq_of_before_pectra preset fork electra random i e fits capped, ?_⟩
    intro atCap
    rw [atCap]
    have byte := (random[i % 32]'(Nat.mod_lt i (by decide))).toNat_lt
    exact decide_eq_true (Nat.mul_le_mul_left _ (by omega))

/-- Both sides of the Izar boundary: Heze's draw cap is `2,048` ETH on mainnet, Izar's `8,192`. -/
theorem drawCap_mainnet_hegota_izar :
    drawCap Preset.mainnet .hegota = 2048 * 10 ^ 9 ∧
      drawCap Preset.mainnet .izar = 8192 * 10 ^ 9 ∧
      DrawFits Preset.mainnet .hegota ∧ DrawFits Preset.mainnet .izar := by
  have heze : drawCap Preset.mainnet .hegota = 2048 * 10 ^ 9 := by
    rw [drawCap_of_pectra_of_lt_izar (by decide) (by decide)]
    decide
  have izar : drawCap Preset.mainnet .izar = 8192 * 10 ^ 9 := by
    rw [drawCap_of_izar (by decide)]
    decide
  refine ⟨heze, izar, ?_, ?_⟩
  · refine ⟨?_, by decide⟩
    rw [ite_eq_left (by decide), heze]
    decide
  · refine ⟨?_, by decide⟩
    rw [ite_eq_left (by decide), izar]
    decide

end EthLib.Consensus
