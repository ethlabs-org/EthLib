module

public import EthLib.Cryptography.Proofs.Bls.Security.PopGame
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKey

/-!
# Proofs: BLS aggregates with proofs of possession against several honest keys

Against `n` honest keys, each with its proof, a forger must leave out of its aggregate one key.

The game draws the keys, hashes them in order for their proofs, and signs under any of them.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal

variable {F G₁ G₂ M : Type} {n : ℕ}

/-- The oracles against `n` keys: coins, the message hash, signing by a chosen key, the key hash.
-/
abbrev MultiSpec (n : ℕ) (M G₁ G₂ : Type) :=
  unifSpec + (((M →ₒ G₂) + ((Fin n × M) →ₒ G₂)) + (G₁ →ₒ G₂))

/-- An adversary against `n` honest keys.

It receives the honest keys and their proofs, and asks for signatures under any honest key.

It returns pairs of a key and a proof, a message, and an aggregate signature. -/
structure MultiAdversary (n : ℕ) (G₁ G₂ M : Type) where
  /-- The adversary's run, with access to the oracles. -/
  main : (Fin n → G₁) → (Fin n → G₂) →
    OracleComp (MultiSpec n M G₁ G₂) (List (G₁ × G₂) × M × G₂)

/-- The state of the game against `n` keys. -/
structure MultiState (n : ℕ) (F G₁ M : Type) where
  /-- The state of the message hash and of signing, with the key of each request. -/
  msg : Security.MultiState n F M
  /-- The state of the key hash, as in the game for one key. -/
  key : Security.State F G₁

/-- The empty state, at the start of the game. -/
def MultiState.init : MultiState n F G₁ M := ⟨Security.MultiState.init, Security.State.init⟩

variable [DecidableEq M] [DecidableEq G₁] [CommRing F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- The key hash on the key part of the state. -/
def multiKeyHash (g₂ : G₂) (x : G₁) : StateT (MultiState n F G₁ M) ProbComp G₂ := fun st =>
  (fun z => (z.1, { st with key := z.2 })) <$> hash g₂ x st.key

/-- Run one oracle of the message part on the message part of the state. -/
def onMultiMsg {α : Type} (step : StateT (Security.MultiState n F M) ProbComp α) :
    StateT (MultiState n F G₁ M) ProbComp α := fun st =>
  (fun z => (z.1, { st with msg := z.2 })) <$> step st.msg

/-- The oracles of the game under the secret keys `a`. -/
def multiImpl (g₂ : G₂) (a : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ G₂) (StateT (MultiState n F G₁ M) ProbComp)
  -- Coins pass through, and the state is unchanged by them.
  | .inl k => fun st => (·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
  | .inr (.inl (.inl m)) =>
    (onMultiMsg (multiHash g₂ m) : StateT (MultiState n F G₁ M) ProbComp G₂)
  | .inr (.inl (.inr request)) =>
    (onMultiMsg (multiSign g₂ a request) : StateT (MultiState n F G₁ M) ProbComp G₂)
  | .inr (.inr x) => (multiKeyHash g₂ x : StateT (MultiState n F G₁ M) ProbComp G₂)

/-- The adversary's run, then the hash calls that verification makes.

It returns the output, the hash of the message, and the key hash of each key in order. -/
def multiRun (adversary : MultiAdversary n G₁ G₂ M) (pks : Fin n → G₁) (proofs : Fin n → G₂) :
    OracleComp (MultiSpec n M G₁ G₂) ((List (G₁ × G₂) × M × G₂) × G₂ × List G₂) := do
  let out ← adversary.main pks proofs
  let h ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inl (.inl out.2.1)))
  let hs ← out.1.mapM fun k => query (spec := MultiSpec n M G₁ G₂) (.inr (.inr k.1))
  return (out, h, hs)

/-- The proofs of the honest keys, from the key hash called on each key in order. -/
def honestProofs (g₁ : G₁) (g₂ : G₂) (a : Fin n → F) :
    StateT (MultiState n F G₁ M) ProbComp (Fin n → G₂) :=
  -- A proof of possession of the key `a j • g1` is `a j • H'(a j • g1)`.
  (fun hs (j : Fin n) => a j • hs[j.val]?.getD 0) <$>
    (List.finRange n).mapM fun j => multiKeyHash g₂ (a j • g₁)

/-- The run of the game under the secret keys `a`, from the empty state.

It hashes the honest keys in order for their proofs, then runs the adversary and verification. -/
def multiRunAt (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M) (a : Fin n → F) :
    ProbComp (((List (G₁ × G₂) × M × G₂) × G₂ × List G₂) × MultiState n F G₁ M) :=
  (do
    let proofs ← honestProofs scheme.g₁ scheme.g₂ a
    simulateQ (multiImpl scheme.g₂ a)
      (multiRun adversary (fun j => a j • scheme.g₁) proofs)).run MultiState.init

/-- The messages that key `j` was asked to sign. -/
def MultiState.signedBy (st : MultiState n F G₁ M) (j : Fin n) : List M :=
  (st.msg.signed.filter (·.1 = j)).map Prod.snd

/-- Whether the output wins against some honest key: the one-key condition for that key. -/
def multiWins (scheme : Scheme G₁ G₂) (a : Fin n → F) (st : MultiState n F G₁ M)
    (z : (List (G₁ × G₂) × M × G₂) × G₂ × List G₂) : Prop :=
  ∃ j, wins scheme (a j • scheme.g₁) (st.signedBy j) z = true

variable (F)

/-- The probability that the adversary forges against one of the `n` honest keys. -/
noncomputable def multiForgeAdvantage (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M) : ℝ≥0∞ :=
  Pr{let a ← $ᵗ (Fin n → F); let w ← multiRunAt scheme adversary a}[multiWins scheme a w.2 w.1]

/-- Every run makes at most `q` message hash calls and `qK` key hash calls.

The counts include signing, the honest proofs and verification. -/
def MultiHashCallBound (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M)
    (q qK : ℕ) : Prop :=
  ∀ a, ∀ w ∈ support (multiRunAt (F := F) scheme adversary a),
    w.2.msg.calls ≤ q ∧ w.2.key.calls ≤ qK

/-! ## The guess of the key -/

variable {F}

/-- The state of the game against key `i` alone: the same hashes, and the requests to `i`. -/
def MultiState.toState (i : Fin n) (st : MultiState n F G₁ M) : State F G₁ M :=
  ⟨st.msg.toState i, st.key⟩

/-- Answer the oracles against `n` keys with those of key `i` alone and known keys `b`. -/
def guessImpl (i : Fin n) (b : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ G₂) (OracleComp (Spec M G₁ G₂))
  | .inl k => query (spec := Spec M G₁ G₂) (.inl k)
  | .inr (.inl (.inl m)) => query (spec := Spec M G₁ G₂) (.inr (.inl (.inl m)))
  | .inr (.inl (.inr (j, m))) =>
    -- Key `i` asks the signing oracle; another key `j` signs as `b j • H(m)`, from one hash call.
    if j = i then query (spec := Spec M G₁ G₂) (.inr (.inl (.inr m)))
    else (b j • · : G₂ → G₂) <$> query (spec := Spec M G₁ G₂) (.inr (.inl (.inl m)))
  | .inr (.inr x) => query (spec := Spec M G₁ G₂) (.inr (.inr x))

variable (F) [NeZero n]

/-- The forger against one key: it guesses the honest key that the aggregate leaves unsigned.

It draws the other keys, and makes their proofs from the key hash in the order of the keys. -/
def MultiAdversary.guess (g₁ : G₁) (adversary : MultiAdversary n G₁ G₂ M) :
    Adversary G₁ G₂ M where
  main pk proof := do
    -- The guess `i` is uniform and independent of the adversary's view.
    let i ← (liftM ($ᵗ (Fin n)) : OracleComp (Spec M G₁ G₂) (Fin n))
    let b ← (liftM ($ᵗ (Fin n → F)) : OracleComp (Spec M G₁ G₂) (Fin n → F))
    -- Key `i` keeps the game's proof; each other key `j` proves with `b j`, as the game would.
    let hs ← (List.finRange n).mapM fun j =>
      if j = i then pure proof
      else (b j • · : G₂ → G₂) <$> query (spec := Spec M G₁ G₂) (.inr (.inr (b j • g₁)))
    simulateQ (guessImpl i b)
      (adversary.main (Function.update (fun j => b j • g₁) i pk) fun j => hs[j.val]?.getD 0)

variable {F}

omit [NeZero n] [AddCommGroup G₁] [Module F G₁] in
/-- Each oracle against `n` keys, read for key `i`, is the guess's oracle against key `i`. -/
private theorem map_toState_multiImpl (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    (q : (MultiSpec n M G₁ G₂).Domain) (st : MultiState n F G₁ M) :
    Prod.map id (MultiState.toState i) <$>
        (multiImpl g₂ (Function.update b i a) q).run st =
      (simulateQ (impl g₂ a) (guessImpl i b q)).run (st.toState i) := by
  rcases q with k | ((m | ⟨j, m⟩) | x)
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) =
      (·, st.toState i) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    rw [Functor.map_map]
    rfl
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((fun z => (z.1, { st with msg := z.2 })) <$>
          ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
            hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M))) =
      (fun z => (z.1, { st.toState i with msg := z.2 })) <$>
        hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = i)).map Prod.snd, st.msg.calls⟩
    conv_rhs => rw [Security.hash_mk]
    simp only [Functor.map_map]
    rfl
  · by_cases hj : j = i
    · subst hj
      simp only [guessImpl, ↓reduceIte, simulateQ_HasQuery_query]
      change Prod.map id (MultiState.toState j) <$>
          ((fun z => (z.1, { st with msg := z.2 })) <$>
            ((fun z => (Function.update b j a j • z.1,
                { z.2 with signed := z.2.signed ++ [(j, m)] })) <$>
              ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
                hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M)))) =
        (fun z => (z.1, { st.toState j with msg := z.2 })) <$>
          ((fun z => (a • z.1, { z.2 with signed := z.2.signed ++ [m] })) <$>
            hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = j)).map Prod.snd, st.msg.calls⟩)
      conv_rhs => rw [Security.hash_mk]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      simp [MultiState.toState, Security.MultiState.toState]
    · simp only [guessImpl, hj, ↓reduceIte, simulateQ_map, simulateQ_HasQuery_query, StateT.run_map]
      change Prod.map id (MultiState.toState i) <$>
          ((fun z => (z.1, { st with msg := z.2 })) <$>
            ((fun z => (Function.update b i a j • z.1,
                { z.2 with signed := z.2.signed ++ [(j, m)] })) <$>
              ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
                hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M)))) =
        (fun p => (b j • p.1, p.2)) <$>
          ((fun z => (z.1, { st.toState i with msg := z.2 })) <$>
            hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = i)).map Prod.snd, st.msg.calls⟩)
      conv_rhs => rw [Security.hash_mk]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      simp [MultiState.toState, Security.MultiState.toState, hj]
  · -- The key hash runs on the key part, which the reading for key `i` keeps.
    simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((fun z => (z.1, { st with key := z.2 })) <$> hash g₂ x st.key) =
      (fun z => (z.1, { st.toState i with key := z.2 })) <$> hash g₂ x st.key
    rw [Functor.map_map]
    rfl

omit [NeZero n] [AddCommGroup G₁] [Module F G₁] in
/-- A run against `n` keys, read for key `i`, is the guess's run against key `i`. -/
private theorem map_toState_run (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    {α : Type} (oa : OracleComp (MultiSpec n M G₁ G₂) α) (st : MultiState n F G₁ M) :
    Prod.map id (MultiState.toState i) <$>
        (simulateQ (multiImpl g₂ (Function.update b i a)) oa).run st =
      (simulateQ (impl g₂ a) (simulateQ (guessImpl i b) oa)).run (st.toState i) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (map_toState_multiImpl g₂ a i b) oa st

end EthLib.Cryptography.Bls.Security.Pop
