module

public import EthLib.Cryptography.Xmss.Ots

/-!
# Proofs: an honest one-time signature leads to its key's leaf

The WOTS+C one-time signature of leanXMSS is correct: when `otsSign` signs a message, `otsLeaf`
recovers the leaf of the one-time key from that signature.

The statements hold for every hash `H` and every source of derivations, in the identity monad.
-/

@[expose] public section

namespace EthLib.Cryptography

open EthLib.Cryptography.Xmss.Constants

/-! ## Vectors built in order -/

namespace HashSig

/-- In the identity monad, entry `i` of a vector built in order is `f i`.

The entries already built are kept. -/
private theorem getElem_ofFnInOrder_go {α : Type} {n : Nat} (f : Fin n → Id α) :
    ∀ (k : Nat) (acc : Array α) (h : acc.size + k = n) (i : Nat) (hi : i < n),
      (ofFnInOrder.go n f k acc h).run[i] =
        if lt : i < acc.size then acc[i] else (f ⟨i, hi⟩).run
  | 0, acc, h, i, hi => by
    simp only [ofFnInOrder.go, Id.run_pure, Vector.getElem_mk, show i < acc.size by omega,
      ↓reduceDIte]
  | k + 1, acc, h, i, hi => by
    simp only [ofFnInOrder.go, Id.run_bind]
    rw [getElem_ofFnInOrder_go f k _ _ i hi]
    simp only [Array.size_push]
    by_cases lt : i < acc.size
    · simp [lt, Nat.lt_succ_of_lt lt, Array.getElem_push_lt]
    · by_cases same : i = acc.size
      · subst same
        simp
      · have : ¬ i < acc.size + 1 := by omega
        simp [lt, this]

/-- In the identity monad, entry `i` of a vector built in order is `f i`. -/
theorem getElem_ofFnInOrder {α : Type} {n : Nat} (f : Fin n → Id α) (i : Nat) (hi : i < n) :
    (ofFnInOrder n f).run[i] = (f ⟨i, hi⟩).run := by
  unfold ofFnInOrder
  rw [getElem_ofFnInOrder_go]
  simp

end HashSig

/-! ## Chains and searches -/

namespace Wots

/-- A walk of `a + b` steps is a walk of `a` steps, then `b` more from where it stopped. -/
theorem chain_add {α : Type} {n : Nat} (step : Fin n → α → Id α) (start a : Nat) :
    ∀ (b : Nat) (h : start + (a + b) ≤ n) (value : α),
      (chain step start (a + b) h value).run =
        (chain step (start + a) b (by omega) (chain step start a (by omega) value).run).run
  | 0, h, value => by simp [chain]
  | b + 1, h, value => by
    have ih := chain_add step start a b (by omega) value
    simp only [chain, Id.run_bind]
    show (step ⟨start + (a + b), _⟩ (chain step start (a + b) _ value).run).run = _
    rw [ih]
    simp only [Nat.add_assoc]

/-- `chain_add`, with the start of the second walk named. -/
theorem chain_add_at {α : Type} {n : Nat} (step : Fin n → α → Id α) (start a b mid : Nat)
    (at_ : mid = start + a) (h : start + (a + b) ≤ n) (h₁ : mid + b ≤ n) (h₂ : start + a ≤ n)
    (value : α) :
    (chain step start (a + b) h value).run =
      (chain step mid b h₁ (chain step start a h₂ value).run).run := by
  subst at_
  exact chain_add step start a b h value

/-- Walks of equal lengths from one start are equal, whatever the proofs of their bounds. -/
theorem chain_steps_congr {α : Type} {n : Nat} (step : Fin n → α → Id α) (start : Nat)
    {s t : Nat} (same : s = t) (hs : start + s ≤ n) (ht : start + t ≤ n) (value : α) :
    chain step start s hs value = chain step start t ht value := by
  subst same
  rfl

/-- A search that returns a trial returns one whose test gave the codeword. -/
theorem findFirst_some {κ β : Type} (trial : Nat → κ) (test : κ → Id (Option β)) :
    ∀ (fuel c : Nat) {k : κ} {x : β},
      (findFirst trial test c fuel).run = some (k, x) → (test k).run = some x
  | 0, c, k, x, found => by simp [findFirst] at found
  | fuel + 1, c, k, x, found => by
    simp only [findFirst, Id.run_bind] at found
    split at found
    · rename_i y tested
      simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact tested
    · exact findFirst_some trial test fuel (c + 1) found

end Wots

/-! ## The one-time signature -/

namespace Xmss

variable (H : Array UInt64 → Id Lanes4)

/-- The trials of the search test exactly the digest that `otsLeaf` recomputes. -/
private theorem hashTrials_codeword (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (msg : Array UInt64) (rho : Randomizer) :
    ((hashTrials H (thInput publicParam (.msg layer e) msg)).codeword rho).run =
      codeword? (messageDigest H publicParam layer e msg rho).run := by
  simp only [hashTrials, messageDigest, th, thInput, Array.append_assoc, Id.run_map,
    Id.run_bind, Id.run_pure]

/-- A chain revealed at position `x` and walked on to the end gives the chain's end. -/
private theorem chain_reveal_end (publicParam : PublicParam) (layer : Layer) (e : UInt32)
    (i : Fin V) (x : Fin CHAIN_LENGTH) (start : Digest) :
    (chain H publicParam layer e i x (CHAIN_LENGTH - 1 - x) (by have := x.isLt; omega)
        (chain H publicParam layer e i 0 x (by simp) start).run).run =
      (chain H publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide) start).run := by
  unfold chain
  rw [← Wots.chain_add_at (chainStep H publicParam layer e i) 0 x.val (CHAIN_LENGTH - 1 - x.val)
    x.val (by omega) (by have := x.isLt; omega)]
  exact congrArg Id.run (Wots.chain_steps_congr _ _ (by have := x.isLt; omega) _ _ _)

/-- Correctness of WOTS+C: an honest one-time signature leads to its key's leaf.

When `otsSign` signs a message, `otsLeaf` recomputes the same codeword from the randomizer.

It then walks each revealed chain value to the end of its chain, which the key's leaf hashes. -/
theorem otsLeaf_otsSign (publicParam : PublicParam) (prf : SeedPrf Id) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) {rho : Randomizer} {y : Vector Digest V}
    (signed : (otsSign H publicParam prf layer e msg).run = some (rho, y)) :
    (otsLeaf H publicParam layer e msg rho y).run =
      some (otsPublicLeaf H publicParam prf layer e).run := by
  unfold otsSign Internal.otsSignTrials at signed
  rw [Id.run_bind] at signed
  generalize hfound : (Internal.findCodeword H publicParam layer e msg
    (randomizerBase publicParam prf layer e msg).run 0 MAX_RANDOMIZER_TRIALS
    (hashTrials H)).run = found at signed
  rw [Id.run_bind, hfound] at signed
  rcases found with _ | ⟨rho', x⟩
  · simp at signed
  rw [Id.run_bind] at signed
  simp only [Id.run_bind, Id.run_pure, Option.some.injEq, Prod.mk.injEq] at signed
  obtain ⟨rfl, rfl⟩ := signed
  -- The search found a randomizer whose digest is the codeword `x`.
  have digest := Wots.findFirst_some _ _ _ _ hfound
  rw [hashTrials_codeword] at digest
  unfold otsLeaf otsPublicLeaf
  simp only [Id.run_bind, digest, Id.run_pure]
  -- Each chain continues from the revealed value to the end of the chain.
  have ends : (ofFnInOrder V fun i =>
      chain H publicParam layer e i x[i] (CHAIN_LENGTH - 1 - x[i]) (by have := x[i].isLt; omega)
        (ofFnInOrder V fun i => chain H publicParam layer e i 0 x[i] (by simp)
          (chainStarts publicParam prf layer e).run[i]).run[i]).run =
      (ofFnInOrder V fun i => chain H publicParam layer e i 0 (CHAIN_LENGTH - 1) (by decide)
        (chainStarts publicParam prf layer e).run[i]).run := by
    apply Vector.ext
    intro i hi
    rw [HashSig.getElem_ofFnInOrder, HashSig.getElem_ofFnInOrder]
    simp only [Fin.getElem_fin, HashSig.getElem_ofFnInOrder]
    exact chain_reveal_end H publicParam layer e ⟨i, hi⟩ x[i] _
  rw [ends]

end Xmss

end EthLib.Cryptography
