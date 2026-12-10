module

public import EthLib.Consensus.Proofs.DirectSafety.CoreStateBound
public import EthLib.Consensus.Proofs.DirectSafety.Safety

/-!
# Direct accountable safety from PQ, with the drift in closed form

From PQ the FFG voters are the core (r1015 §4c, step 3).

`accountable_safety` bounds the FFG voter stake at `x` by the accountable stake and the drift.

That drift is the largest drift of a tail state, which `Run.stateDrift_le_driftPq` bounds.

So when `x` is at PQ and the window's reserves hold, the bound holds with `driftPq`, read at `x`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The reserves of a PQ window from `x` up to `high`, and the reads that the bound takes.

`x` holds its cores of `c - 1`, `c` and `c + 1`, and its entry budget is at most `opening`.

The reserves bound the openings, churns and departed shares of the window's updates.

Each departed share of the window, at the epochs `c` to `high`, is at most `dmax`.

The falls and rises are caps per key, with masses `fall` and `rise`. -/
structure CoreWindowReserves (config : Config) (checks : SignatureChecks)
    {fork : Fork} (pq : .pq ≤ fork) (x : BeaconState preset fork)
    (high opening churn dmax fall rise : ℕ) (departed : ℕ → ℕ) : Prop where
  /-- `x` reads its sets of `c - 1`, `c` and `c + 1`. -/
  holds : ∃ before now next : AttestingSet preset,
    getAttestingSet x pq (getPreviousEpoch x) = .ok before ∧
    getAttestingSet x pq (getCurrentEpoch x) = .ok now ∧
    getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next
  /-- The entry budget of `x`. -/
  opened : (x.coreEntryBalance pq).toNat ≤ opening
  /-- The entry budget of each update input. -/
  openings : RunCoreOpeningUpTo config checks x high opening
  /-- The core entry churn of each update input. -/
  churns : RunCoreChurnUpTo config checks x high churn
  /-- The departed core stake of each update input. -/
  departs : RunCoreDepartedUpTo config checks x high departed
  /-- Each departed share. -/
  bounded : ∀ e, (getCurrentEpoch x).toNat ≤ e → e ≤ high → departed e ≤ dmax
  /-- The fall caps, at the update inputs. -/
  fallsIn : ∃ fallOf, RunKeyFallUpTo config checks x high fallOf ∧
    RunKeyFallReachedUpTo config checks x high fallOf ∧
    KeyMassOn (· ∈ sourceCore x) fallOf fall
  /-- The rise caps. -/
  rises : ∃ riseOf, RunKeyRiseUpTo config checks x high riseOf ∧
    KeyMassOn (fun v => ∃ y, ReachedUpTo config checks x y high ∧ CoreKeyAt y v) riseOf rise

/-- From PQ, the observed drift of a tail is at most `driftPq`.

The tail starts at `x` by `high + 1`, and the window's reserves hold.

The keys of `x` are distinct, and its sets lie in its registry. -/
theorem derivedDrift_le_driftPq (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) {x a : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (unique : PubkeysDistinct x.state)
    (inRange : AttestingSetsInRange x.state) {high opening churn dmax fall rise : ℕ}
    {departed : ℕ → ℕ}
    (reserves : CoreWindowReserves config checks pq x.state high opening churn dmax fall rise
      departed)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) (tail : Run config checks x a) :
    derivedDrift high tail ≤ driftPq x.state high opening churn dmax fall rise departed := by
  obtain ⟨⟨before, now, next, beforeOk, nowOk, nextOk⟩, opened, openings, churns, departs,
    bounded, ⟨fallOf, fallsIn, falls, fallMass⟩, ⟨riseOf, rises, riseMass⟩⟩ := reserves
  refine derivedDrift_le_of_prefixes high start (fun _ => _) (fun _ _ _ => le_rfl)
    (fun {u} pre _ within => ?_) tail
  obtain ⟨xf, xs⟩ := x
  obtain ⟨uf, us⟩ := u
  have same : uf = xf := Run.fork_eq_of_pq pre pq
  subst same
  exact Run.stateDrift_le_driftPq lookahead three pq pre unique inRange beforeOk nowOk nextOk
    opened openings churns departs bounded fallsIn falls fallMass rises riseMass within

/-- **Direct accountable safety from PQ, in closed form (r1015 §4c, step 3).**

Two runs from one genesis share a prefix to `x`, at PQ.

They end in conflicting finalized checkpoints.

Let `high` be the later finalized epoch, with `x` by `high + 1`.

The seed lookahead is one epoch, and the ring holds three sets.

Take the window's reserves.

Then the FFG voter stake at `x` is at most three times the accountable stake plus twice `driftPq`.

Otherwise the runs hold hash evidence. -/
theorem accountable_safety_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ x.fork)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    {opening churn dmax fall rise : ℕ} {departed : ℕ → ℕ}
    (reserves : CoreWindowReserves config checks pq x.state
      b.state.finalizedCheckpoint.epoch.toNat opening churn dmax fall rise departed) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * driftPq x.state b.state.finalizedCheckpoint.epoch.toNat opening churn dmax fall
            rise departed ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have ⟨_, _, _, _, initialized⟩ := genesis
  have unique := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    shared.chainSteps).2
  have inRange := shared.attestingSetsInRange
    (AttestingSetsInRange.of_lt (Nat.lt_of_lt_of_le genesis.before (by decide)) g.state)
  rcases accountable_safety shared left right parameters genesis enoughA enoughB ordered
    conflict with bound | hashes
  · have one := derivedDrift_le_driftPq lookahead three pq unique inRange reserves start left
    have two := derivedDrift_le_driftPq lookahead three pq unique inRange reserves start right
    exact .inl (by omega)
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
