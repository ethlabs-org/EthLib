module

public import EthLib.Consensus.Proofs.DirectSafety.Drift
public import Mathlib.Data.Finset.Powerset

/-!
# Direct accountable safety of two executions

Two runs from one genesis share a prefix up to `x`.

Each then runs a tail of its own, and the two end in conflicting finalized checkpoints.

Then the accountable keys hold at least a third of the unslashed FFG voter stake at `x`.

The FFG voters are the current core at PQ and the active validators before PQ.

Two thirds of the larger drift of the two tails are subtracted from that third.

Otherwise the hashes of the two runs show a collision or a zero root.

[Casper FFG] §2.1, Theorem 1, proves accountable safety for one set of validators.

[Gasper] §8.6, Theorem 8.3, proves it for changing sets.

These proofs do not go through those models.

[Casper FFG]: https://arxiv.org/abs/1710.09437
[Gasper]: https://arxiv.org/abs/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The unslashed FFG voter keys at `x` that are accountable on the two tails. -/
noncomputable def accountableKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) : Finset BLSPubkey := by
  classical
  -- A key is accountable when the runs accepted two of its votes that a slashing would punish.
  --
  -- It is also accountable when a block of either tail applied a slashing that names it.
  --
  -- That slashing may be a proposer slashing.
  --
  -- The votes are the attestations that the blocks of the runs applied, read by public key.
  --
  -- A slashing in the shared prefix does not make a key accountable by itself.
  --
  -- A key slashed by `x` is outside the reference set and outside the accountable keys.
  --
  -- A prefix slashing can name a key without slashing it, so it can stay in the reference set.
  --
  -- Such a key is accountable only through double votes or through evidence in a tail.
  exact (refKeys x.state).filter (Accountable shared left right)

/-- The direct-safety bound on two tails, or hash evidence on the two runs. -/
def AccountableOrHashEvidence {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (epoch : Nat) : Prop :=
  -- The unslashed FFG voter stake at `x` is at most three times the accountable stake.
  --
  -- The weights are the effective balances at the states of the runs.
  Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      -- Twice the larger drift of the two tails is added, each up to one epoch past `epoch`.
      --
      -- The drift charges twice the stake that leaves or loses balance after `x`.
      --
      -- It charges once the stake that joins or gains balance.
      --
      -- It also charges twice the stake of FFG voters only at the previous epoch.
      --
      -- It is zero when the FFG voters and their effective balances stay the same.
      --
      -- They must stay so from the epoch before `x` to one epoch past `epoch`.
      --
      -- It is the largest drift that the tails observe, not a bound in closed form.
      --
      -- A key slashed by `x` stays out of the later drift only while its slashed flag stays set.
      --
      -- The proofs do not need that fact, because the drift is observed, not bounded.
      2 * max (derivedDrift epoch left) (derivedDrift epoch right) ∨
    -- Otherwise SHA-256 collides in the root of a header of the runs.
    --
    -- Or a header or state of the runs has root zero.
    HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)

/-- The direct-safety evidence up to an epoch holds up to any later epoch.

A later epoch reads more states, so each drift can only grow. -/
theorem AccountableOrHashEvidence.mono {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {epoch later : Nat}
    (evidence : AccountableOrHashEvidence shared left right epoch) (le : epoch ≤ later) :
    AccountableOrHashEvidence shared left right later := by
  refine evidence.imp (fun bound => bound.trans ?_) id
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (max_le_max (derivedDrift_mono le left) (derivedDrift_mono le right))) _

open Classical in
/-- What a quorum `Q` at `y` credits against the drift from `x`.

It is three times the fall of its reference keys outside `excluded`, and once of those inside. -/
noncomputable def voterCredit (excluded Q : Finset BLSPubkey) (x y : ForkedBeaconState preset) :
    Nat :=
  3 * (∑ k ∈ (refKeys x.state ∩ Q).filter (· ∉ excluded),
      (effectiveWeight x.state k - effectiveWeight y.state k)) +
    ∑ k ∈ (refKeys x.state ∩ Q).filter (· ∈ excluded),
      (effectiveWeight x.state k - effectiveWeight y.state k)

/-- The sets of recent keys at `y` that hold two thirds of its FFG voter stake. -/
noncomputable def quorumsAt (y : ForkedBeaconState preset) : Finset (Finset BLSPubkey) := by
  classical
  exact (recentRefKeys y.state).powerset.filter fun Q =>
    2 * Models.stake (effectiveWeight y.state) (refKeys y.state) ≤
      3 * Models.stake (effectiveWeight y.state) Q

/-- The drift from `x` at `y`, less the credit of the quorum at `y` that credits least.

A quorum test at `y` counts one such quorum, so its own credited drift is at most this. -/
noncomputable def creditedStateDrift (excluded : Finset BLSPubkey)
    (x y : ForkedBeaconState preset) : Nat :=
  (quorumsAt y).sup fun Q => stateDrift x y - voterCredit excluded Q x y

/-- The largest credited drift over the states of a tail, up to epoch `high + 1`. -/
noncomputable def derivedCreditedDrift (excluded : Finset BLSPubkey)
    {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => creditedStateDrift excluded x x
  | y, .snoc pre _ =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedCreditedDrift excluded high pre) (creditedStateDrift excluded x y)
    else derivedCreditedDrift excluded high pre

/-- `AccountableOrHashEvidence`, with each tail's drift credited by its quorums' own voters.

The credit excludes the accountable keys, which take credit once, not three times. -/
def CreditedAccountableOrHashEvidence {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (epoch : Nat) : Prop :=
  Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      2 * max (derivedCreditedDrift (accountableKeys shared left right) epoch left)
        (derivedCreditedDrift (accountableKeys shared left right) epoch right) ∨
    HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)

open Classical in
/-- Loss, gain and boundary drift measured against an unslashed reference subset. -/
noncomputable def stateDriftOn (reference : Finset BLSPubkey)
    (x y : ForkedBeaconState preset) : Nat :=
  2 * (∑ k ∈ reference.filter (¬ SlashedAt y.state ·),
    (effectiveWeight x.state k -
      Models.supported (recentRefKeys y.state) (effectiveWeight y.state) k)) +
    (∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k -
      Models.supported reference (effectiveWeight x.state) k)) + 2 * boundaryStake y

open Classical in
/-- `view_pair_reference_bound`, crediting the fall of each quorum's own voters in the reference.

Each quorum's voters are recent keys at its state, and hold two thirds of its FFG voter stake.

A non-accountable voter takes three times its fall, and an accountable voter once. -/
private theorem view_pair_reference_bound_credited {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The state `x` is no later than the first slot of epoch `low`.
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughA : EnoughStake (shared.append left) high)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughB : EnoughStake (shared.append right) high)
    -- The view of `a` has the stake floor that its step needs.
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    -- The view of `b` has the stake floor that its step needs.
    (terminalB : vb.enough high)
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    -- The first quorum is in the tails: it targets epoch `low` or later.
    (lowerOne : low ≤ one.target.epoch.toNat)
    -- The second quorum is in the tails: it targets epoch `low` or later.
    (lowerTwo : low ≤ two.target.epoch.toNat)
    -- The first quorum targets epoch `high` or earlier.
    (withinOne : one.target.epoch.toNat ≤ high)
    -- The second quorum targets epoch `high` or earlier.
    (withinTwo : two.target.epoch.toNat ≤ high)
    -- The runs accepted two slashable votes from each key that both quorums counted.
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key)
    -- Neither tail crosses into PQ, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    -- The reference keys are unslashed FFG voters at `x`.
    (reference : Finset BLSPubkey) (referenceSubset : reference ⊆ refKeys x.state) :
    -- The voters of the first quorum are recent, and hold two thirds of its FFG voter stake.
    one.voters ⊆ recentRefKeys one.state.state ∧
    2 * Models.stake (effectiveWeight one.state.state) (refKeys one.state.state) ≤
      3 * Models.stake (effectiveWeight one.state.state) one.voters ∧
    -- So do the voters of the second quorum.
    two.voters ⊆ recentRefKeys two.state.state ∧
    2 * Models.stake (effectiveWeight two.state.state) (refKeys two.state.state) ≤
      3 * Models.stake (effectiveWeight two.state.state) two.voters ∧
    -- The stake of the reference set and the credits are at most the sum below.
    Models.stake (effectiveWeight x.state) reference +
        3 * ((∑ k ∈ (reference ∩ one.voters).filter (¬ Accountable shared left right ·),
            (effectiveWeight x.state k - effectiveWeight one.state.state k)) +
          ∑ k ∈ (reference ∩ two.voters).filter (¬ Accountable shared left right ·),
            (effectiveWeight x.state k - effectiveWeight two.state.state k)) +
        ((∑ k ∈ (reference ∩ one.voters).filter (Accountable shared left right),
            (effectiveWeight x.state k - effectiveWeight one.state.state k)) +
          ∑ k ∈ (reference ∩ two.voters).filter (Accountable shared left right),
            (effectiveWeight x.state k - effectiveWeight two.state.state k)) ≤
      -- The sum is three times the accountable stake of the reference set plus two drifts.
      3 * Models.stake (effectiveWeight x.state)
          (reference.filter (Accountable shared left right)) +
      -- Each drift is that of the reference set, from `x` to the state of a quorum.
      stateDriftOn reference x one.state + stateDriftOn reference x two.state := by
  classical
  -- A key slashed at a quorum and unslashed at `x` has slashing evidence in the tail of the quorum.
  let bad := reference.filter (Accountable shared left right)
  have facts {z : ForkedBeaconState preset} {tail : Run config checks x z}
      {view : TerminalView z}
      (enough : EnoughStake (shared.append tail) high) (terminal : view.enough high)
      (uncrossed : IzarUncrossed x.fork z.fork)
      (included : ∀ k, tail.SlashingEvidence k → Accountable shared left right k)
      (call : ViewQuorum (shared.append tail) view) (lower : low ≤ call.target.epoch.toNat)
      (within : call.target.epoch.toNat ≤ high) :
      call.voters ⊆ recentRefKeys call.state.state ∧
      2 * Models.stake (effectiveWeight call.state.state) (refKeys call.state.state) ≤
        3 * Models.stake (effectiveWeight call.state.state) call.voters ∧
      (∑ k ∈ reference \ bad,
        (effectiveWeight x.state k - Models.supported (recentRefKeys call.state.state)
          (effectiveWeight call.state.state) k)) ≤
      ∑ k ∈ reference.filter (¬ SlashedAt call.state.state ·),
        (effectiveWeight x.state k - Models.supported (recentRefKeys call.state.state)
          (effectiveWeight call.state.state) k) := by
    -- Removing slashed keys from the denominator keeps a quorum.
    have tailKeys := keys.append tail uncrossed
    have tailPossessed := possessed.append (tail.registrationsPossessed_of_uncrossed uncrossed)
    refine ⟨view_voters_recent _ parameters genesis call tailPossessed tailKeys,
      (Nat.mul_le_mul_left 2 (Models.stake_mono (refKeys_subset_justificationKeys _))).trans
        (view_quorum_count _ genesis enough terminal call within tailPossessed tailKeys), ?_⟩
    -- A slashed validator at the state of the quorum was slashed at `x`, or the tail has evidence.
    have slashed : ∀ v ∈ call.state.state.validators.data.toList, v.slashed = true →
        SlashedAt x.state v.pubkey ∨ tail.SlashingEvidence v.pubkey := by
      cases call with
      | inr c => exact fun v member flag => tail.slashed_evidence v member flag uncrossed
      | inl c =>
        intro v found flag
        -- The call is in the tail, so the run up to it starts at `x`.
        obtain ⟨pre, post, split⟩ := tail.contains_split (.slot c.advanced)
          (call_after_reference shared tail parameters low starts c lower)
        obtain ⟨_, _, _, _, validators, _⟩ := c.toEpochCall.selected_prefix
        refine (pre.slashed_evidence v
          (by simpa only [ViewQuorum.state, validators] using found) flag
          (((Run.nil.snoc (.slot c.advanced)).append post).izarUncrossed_prefix
            uncrossed)).imp_right
          ?_
        rintro ⟨u, w, step, inside, evidence⟩
        refine ⟨u, w, step, ?_, evidence⟩
        rw [split]
        exact (Run.contains_append _ post step).mpr (.inl (.earlier inside _))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp hk
      refine Finset.mem_filter.mpr ⟨fresh, ?_⟩
      rintro ⟨v, found, key, flag⟩
      rcases slashed v found flag with early | evidence
      · exact (Finset.mem_filter.mp (referenceSubset fresh)).2 (key ▸ early)
      · exact absent (Finset.mem_filter.mpr ⟨fresh, key ▸ included _ evidence⟩)
    · intros; exact Nat.zero_le _
  obtain ⟨recentOne, quorumOne, lossOne⟩ :=
    facts enoughA terminalA withinA (fun _ h => .inr (.inl h)) one lowerOne withinOne
  obtain ⟨recentTwo, quorumTwo, lossTwo⟩ :=
    facts enoughB terminalB withinB (fun _ h => .inr (.inr h)) two lowerTwo withinTwo
  -- Include overlap outside the reference set; it contributes no reference weight.
  let accountable := bad ∪ (one.voters ∩ two.voters)
  have outsideLoss (s : ForkedBeaconState preset)
      (bound : (∑ k ∈ reference \ bad,
        (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
          (effectiveWeight s.state) k)) ≤
        ∑ k ∈ reference.filter (¬ SlashedAt s.state ·),
          (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
            (effectiveWeight s.state) k)) :
      (∑ k ∈ reference \ accountable,
        (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
          (effectiveWeight s.state) k)) ≤
        ∑ k ∈ reference.filter (¬ SlashedAt s.state ·),
          (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
            (effectiveWeight s.state) k) := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; omega)) bound
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have same : reference ∩ accountable = bad := by
    ext k
    simp only [accountable, bad, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨fresh, h | h⟩
      · exact h
      · exact ⟨fresh, .inl (overlap k (Finset.mem_inter.mpr h))⟩
    · intro h; exact ⟨h.1, .inl h⟩
  -- The current FFG voters are recent.
  have inside (y : ForkedBeaconState preset) : refKeys y.state ⊆ recentRefKeys y.state :=
    refKeys_subset_recentRefKeys y.state
  -- The boundary stake is the recent stake outside the current FFG voters.
  have outside (y : ForkedBeaconState preset) :
      Models.stake (effectiveWeight y.state) (recentRefKeys y.state \ refKeys y.state) ≤
        boundaryStake y :=
    Nat.le_refl _
  have bound := Models.stake_le_accountable_add_change_credited reference
    (refKeys one.state.state) (refKeys two.state.state)
    (recentRefKeys one.state.state) (recentRefKeys two.state.state) one.voters two.voters
    accountable (effectiveWeight x.state) (effectiveWeight one.state.state)
    (effectiveWeight two.state.state)
    (∑ k ∈ reference.filter (¬ SlashedAt one.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentRefKeys one.state.state)
        (effectiveWeight one.state.state) k))
    (∑ k ∈ reference.filter (¬ SlashedAt two.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentRefKeys two.state.state)
        (effectiveWeight two.state.state) k))
    (∑ k ∈ recentRefKeys one.state.state, (effectiveWeight one.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (∑ k ∈ recentRefKeys two.state.state, (effectiveWeight two.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (boundaryStake one.state) (boundaryStake two.state)
    (inside one.state) (inside two.state) recentOne recentTwo quorumOne quorumTwo
    Finset.subset_union_right (outsideLoss one.state lossOne) (outsideLoss two.state lossTwo)
    (Nat.le_refl _) (Nat.le_refl _) (outside one.state) (outside two.state)
  rw [same] at bound
  -- A common voter of the two quorums is accountable, so it takes the accountable credit.
  have plain (q : Finset BLSPubkey) :
      (reference ∩ q) \ accountable = (reference ∩ q).filter (¬ Accountable shared left right ·)
    := by
    ext k
    simp only [accountable, bad, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_inter]
    constructor
    · rintro ⟨⟨fresh, inQ⟩, outside⟩
      exact ⟨⟨fresh, inQ⟩, fun h => outside (.inl ⟨fresh, h⟩)⟩
    · rintro ⟨⟨fresh, inQ⟩, notAcc⟩
      exact ⟨⟨fresh, inQ⟩, fun h => h.elim (fun h => notAcc h.2)
        (fun h => notAcc (.inl (overlap k (Finset.mem_inter.mpr h))))⟩
  have charged (q : Finset BLSPubkey) :
      reference ∩ q ∩ accountable = (reference ∩ q).filter (Accountable shared left right) := by
    ext k
    simp only [accountable, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨fresh, inQ⟩, h | h⟩
      · exact ⟨⟨fresh, inQ⟩, h.2⟩
      · exact ⟨⟨fresh, inQ⟩, .inl (overlap k (Finset.mem_inter.mpr h))⟩
    · rintro ⟨⟨fresh, inQ⟩, acc⟩
      exact ⟨⟨fresh, inQ⟩, .inl ⟨fresh, acc⟩⟩
  rw [plain one.voters, plain two.voters, charged, charged] at bound
  dsimp only [bad] at bound
  refine ⟨recentOne, quorumOne, recentTwo, quorumTwo, ?_⟩
  unfold stateDriftOn
  omega

open Classical in
/-- Two quorums with slashable common voters bound a subset of the unslashed FFG voters at `x`.

The bound is three times the accountable stake, plus the drift at the state of each quorum.

A key slashed at a quorum and unslashed at `x` has slashing evidence in the tail of the quorum. -/
private theorem view_pair_reference_bound {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (enoughA : EnoughStake (shared.append left) high)
    (enoughB : EnoughStake (shared.append right) high)
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    (terminalB : vb.enough high)
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    (lowerOne : low ≤ one.target.epoch.toNat) (lowerTwo : low ≤ two.target.epoch.toNat)
    (withinOne : one.target.epoch.toNat ≤ high) (withinTwo : two.target.epoch.toNat ≤ high)
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key)
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    (reference : Finset BLSPubkey) (referenceSubset : reference ⊆ refKeys x.state) :
    Models.stake (effectiveWeight x.state) reference ≤
      3 * Models.stake (effectiveWeight x.state)
          (reference.filter (Accountable shared left right)) +
      stateDriftOn reference x one.state + stateDriftOn reference x two.state := by
  have bound := (view_pair_reference_bound_credited shared left right parameters genesis starts
    enoughA enoughB terminalA terminalB one two lowerOne lowerTwo withinOne withinTwo overlap
    withinA withinB possessed keys reference referenceSubset).2.2.2.2
  omega

/-- The original reference set is one instance of the shared quorum transfer. -/
private theorem view_pair_bound {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The state `x` is no later than the first slot of epoch `low`.
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughA : EnoughStake (shared.append left) high)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughB : EnoughStake (shared.append right) high)
    -- The view of `a` has the stake floor that its step needs.
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    -- The view of `b` has the stake floor that its step needs.
    (terminalB : vb.enough high)
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    -- The first quorum targets epoch `low` or later.
    (lowerOne : low ≤ one.target.epoch.toNat)
    -- The second quorum targets epoch `low` or later.
    (lowerTwo : low ≤ two.target.epoch.toNat)
    -- The first quorum targets epoch `high` or earlier.
    (withinOne : one.target.epoch.toNat ≤ high)
    -- The second quorum targets epoch `high` or earlier.
    (withinTwo : two.target.epoch.toNat ≤ high)
    -- Each key that voted in both quorums is slashable on the two runs.
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key)
    -- Neither tail crosses into PQ, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared) :
    -- The unslashed stake at `x` is at most three times the accountable stake plus two drifts.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      -- Each drift runs from `x` to the state of a quorum.
      stateDrift x one.state + stateDrift x two.state := by
  exact view_pair_reference_bound shared left right parameters genesis starts enoughA enoughB
    terminalA terminalB one two lowerOne lowerTwo withinOne withinTwo overlap withinA withinB
    possessed keys
    (refKeys x.state) (Finset.Subset.refl _)

/-- A conflict between two checkpoints puts `x` no later than the first slot of the earlier epoch.

The first checkpoint has the earlier epoch. -/
theorem conflict_starts {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (f j : Checkpoint) (ordered : f.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) f j) :
    x.state.slot.toNat ≤ f.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  apply shared.slot_le_of_checkpointPath_ne left right
  simpa only [Conflict, UInt64.min_def, ite_eq_left ordered] using conflict

namespace Internal

open Classical in
/-- The conflict's selected calls transfer a reference chosen from their target epochs. -/
theorem accountable_safety_at_calls_reference {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field or the finalized field of `b`.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    -- It is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    -- Neither tail crosses into PQ.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    -- The registrations of the prefix are held, and it derives no colliding legacy keys.
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    -- A reference set for each pair of target epochs.
    (reference : Nat → Nat → Finset BLSPubkey)
    -- Each reference set is inside the unslashed FFG voters at `x`.
    (inside : ∀ e f, reference e f ⊆ refKeys x.state) :
    -- Either two quorum calls of the runs bound the reference set of their target epochs.
    (∃ one two : EitherCall (shared.append left) (shared.append right),
      -- The first targets an epoch from the finalized epoch of `a` through the epoch of `j`.
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      -- The second targets an epoch in that range too.
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The set `r` is the reference set of the two target epochs.
      let r := reference one.targetEpoch two.targetEpoch
      -- The stake of `r` at `x` is at most three times its accountable stake plus two drifts.
      Models.stake (effectiveWeight x.state) r ≤
        3 * Models.stake (effectiveWeight x.state) (r.filter (Accountable shared left right)) +
          -- Each drift is that of `r`, from `x` to the state of a call.
          stateDriftOn r x one.state + stateDriftOn r x two.state) ∨
      -- Or the hash objects of the two runs hold hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have starts := conflict_starts shared left right _ j ordered conflict
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis .realized .realized j field ordered conflict
      (PqSettledFrom.of_append shared left withinA starts)
      (PqSettledFrom.of_append shared right withinB starts) with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have bound := view_pair_reference_bound shared left right parameters genesis starts enoughA
      enoughB
      (va := .realized) (vb := .realized) trivial trivial one two lowerOne lowerTwo
      upperOne upperTwo overlap withinA withinB possessed keys
      (reference one.target.epoch.toNat two.target.epoch.toNat) (inside _ _)
    obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨.inl one, .inr two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩
  · exact .inr hashes

/-- Conflicting fields of the runs give two quorum calls that bound the stake, or hash evidence. -/
theorem accountable_safety_at_calls {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    -- It is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    -- Neither tail crosses into PQ, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared) :
    -- Either two quorum calls of the runs bound the unslashed stake at `x`.
    (∃ one two : EitherCall (shared.append left) (shared.append right),
      -- The first targets an epoch from the finalized epoch of `a` through the epoch of `j`.
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      -- The second targets an epoch in that range too.
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The unslashed voter stake at `x` is at most three times the accountable stake plus drifts.
      Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        -- Each drift runs from `x` to the state of a call.
        stateDrift x one.state + stateDrift x two.state) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  exact accountable_safety_at_calls_reference shared left right parameters genesis j enoughA enoughB
    field ordered conflict withinA withinB possessed keys (fun _ _ => refKeys x.state)
    (fun _ _ => Finset.Subset.refl _)

end Internal

/-- The drift of a tail observes its last state when that state is within the horizon. -/
private theorem stateDrift_le_derivedDrift {x z : ForkedBeaconState preset} {high : Nat}
    (run : Run config checks x z) (bounded : (getCurrentEpoch z.state).toNat ≤ high + 1) :
    stateDrift x z ≤ derivedDrift high run := by
  cases run with
  | nil => exact Nat.le_refl _
  | snoc pre step =>
    simp only [derivedDrift, ite_eq_left bounded]; exact Nat.le_max_right _ _

/-- Caching the slot keeps the slot and validators.

So a quorum call's cached state keeps the epoch, slashed flags, recent keys and drift. -/
theorem QuorumCall.cached_frame {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (x : ForkedBeaconState preset) :
    getCurrentEpoch call.cached = getCurrentEpoch call.before.state ∧
    SlashedAt call.cached = SlashedAt call.before.state ∧
    recentRefKeys call.cached = recentRefKeys call.before.state ∧
    stateDrift x ⟨call.before.fork, call.cached⟩ = stateDrift x call.before := by
  obtain ⟨_, _, _, frame, validators, _⟩ := call.toEpochCall.selected_prefix
  have sameEpoch : getCurrentEpoch call.cached = getCurrentEpoch call.before.state := frame.epochs.1
  have weight : effectiveWeight call.cached = effectiveWeight call.before.state := by
    funext k
    simp only [effectiveWeight, validators]
  have slashed : SlashedAt call.cached = SlashedAt call.before.state := by
    funext k
    simp only [SlashedAt, validators]
  have keys : keysAt call.cached = keysAt call.before.state := by
    funext indices
    unfold keysAt
    rw [validators]
  -- Caching the slot writes neither the registry nor, from PQ, the attester records.
  have voters : justificationVoters call.cached = justificationVoters call.before.state := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok call.cachedOk
    funext epoch
    rw [cachedEq]
    rfl
  have current : refKeys call.cached = refKeys call.before.state := by
    unfold refKeys justificationKeys
    rw [slashed, keys, voters, sameEpoch]
  have recent : recentRefKeys call.cached = recentRefKeys call.before.state := by
    unfold recentRefKeys justificationKeys getPreviousEpoch
    rw [slashed, keys, voters, sameEpoch]
  refine ⟨sameEpoch, slashed, recent, ?_⟩
  simp only [stateDrift, referenceLoss, referenceGain, boundaryStake]
  rw [weight, slashed, recent, current]

private theorem selected_call_drift_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail))
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    stateDrift x ⟨call.before.fork, call.cached⟩ ≤ derivedDrift high tail := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  let before := call.before
  have cached := call.cached_frame x
  have epoch : (getCurrentEpoch before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [cached.1] at target
    dsimp only [before]
    omega
  have mono {u v : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u v) :
      derivedDrift high pre ≤ derivedDrift high (pre.append post) := by
    induction post with
    | nil => exact Nat.le_refl _
    | snoc post step ih =>
      simp only [Run.append, derivedDrift]
      split
      · exact ih.trans (Nat.le_max_left _ _)
      · exact ih
  have next : derivedDrift high pre ≤ derivedDrift high (pre.snoc (.slot call.advanced)) := by
    simp only [derivedDrift]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  rw [cached.2.2.2]
  have result := (stateDrift_le_derivedDrift pre epoch).trans (next.trans (mono _ post))
  simpa only [← split] using result

/-- The drift at the state of a call of either run is at most the larger drift of the tails.

The call targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`. -/
private theorem either_call_drift_le {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (c : EitherCall (shared.append left) (shared.append right))
    (lower : low ≤ c.targetEpoch) (upper : c.targetEpoch ≤ high) :
    stateDrift x c.state ≤ max (derivedDrift high left) (derivedDrift high right) := by
  cases c with
  | inl c => exact (selected_call_drift_le shared left parameters low high starts c lower
      upper).trans (Nat.le_max_left _ _)
  | inr c => exact (selected_call_drift_le shared right parameters low high starts c lower
      upper).trans (Nat.le_max_right _ _)

/-- Conflicting finalized fields of the two runs give the direct-safety bound or hash evidence.

It assumes that a run that reaches PQ reaches it in the shared prefix (`PqInSharedPrefix`).

The upgrade rewrites every key from the registrations of its own branch.

No applied registration names the key that the upgrade derives for another validator.

The transition does not check this (`Run.RegistrationsPossessed`).

The proof of possession of the registration contract justifies it.

Otherwise two keys of the prefix derive one legacy key at that upgrade: SHAKE256 collides. -/
theorem accountable_safety {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The registrations of the shared prefix are held by their owners.
    (possessed : shared.RegistrationsPossessed)
    -- The left run has FFG stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has FFG stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The conflict puts `x` no later than the first slot of the earlier finalized epoch.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    -- The direct-safety bound holds to one past the right finalized epoch, or hashes show evidence.
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      -- Otherwise two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases Internal.accountable_safety_at_calls shared left right parameters genesis
    b.state.finalizedCheckpoint enoughA enoughB (.inr (.inr rfl)) ordered conflict
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) possessed keys with
    witnesses | hashes
  · obtain ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩ := witnesses
    have start := conflict_starts shared left right _ _ ordered conflict
    have first := either_call_drift_le shared left right parameters _ _ start one lowerOne upperOne
    have second := either_call_drift_le shared left right parameters _ _ start two lowerTwo upperTwo
    exact .inl (.inl (by omega))
  · exact .inl (.inr hashes)

/-- A credited drift is at most the drift. -/
theorem creditedStateDrift_le (excluded : Finset BLSPubkey) (x y : ForkedBeaconState preset) :
    creditedStateDrift excluded x y ≤ stateDrift x y :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

/-- A tail's credited drift is at most its drift. -/
theorem derivedCreditedDrift_le (excluded : Finset BLSPubkey) {x y : ForkedBeaconState preset}
    (high : Nat) (tail : Run config checks x y) :
    derivedCreditedDrift excluded high tail ≤ derivedDrift high tail := by
  induction tail with
  | nil => exact creditedStateDrift_le excluded x x
  | snoc pre step ih =>
    simp only [derivedCreditedDrift, derivedDrift]
    split
    · exact max_le_max ih (creditedStateDrift_le excluded _ _)
    · exact ih

/-- The credited evidence implies the uncredited evidence. -/
theorem CreditedAccountableOrHashEvidence.accountableOrHashEvidence
    {g x a b : ForkedBeaconState preset} {shared : Run config checks g x}
    {left : Run config checks x a} {right : Run config checks x b} {epoch : Nat}
    (credited : CreditedAccountableOrHashEvidence shared left right epoch) :
    AccountableOrHashEvidence shared left right epoch := by
  rcases credited with bound | hashes
  · have l := derivedCreditedDrift_le (accountableKeys shared left right) epoch left
    have r := derivedCreditedDrift_le (accountableKeys shared left right) epoch right
    exact .inl (bound.trans (by have := max_le_max l r; omega))
  · exact .inr hashes

/-- The credited drift of a tail observes its last state when that state is within the horizon. -/
private theorem creditedStateDrift_le_derived (excluded : Finset BLSPubkey)
    {x z : ForkedBeaconState preset} {high : Nat}
    (run : Run config checks x z) (bounded : (getCurrentEpoch z.state).toNat ≤ high + 1) :
    creditedStateDrift excluded x z ≤ derivedCreditedDrift excluded high run := by
  cases run with
  | nil => exact Nat.le_refl _
  | snoc pre step =>
    simp only [derivedCreditedDrift, ite_eq_left bounded]; exact Nat.le_max_right _ _

/-- Caching the slot keeps the credited drift. -/
private theorem QuorumCall.cached_credited {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (excluded : Finset BLSPubkey)
    (x : ForkedBeaconState preset) :
    creditedStateDrift excluded x ⟨call.before.fork, call.cached⟩ =
      creditedStateDrift excluded x call.before := by
  obtain ⟨_, _, _, frame, validators, _⟩ := call.toEpochCall.selected_prefix
  have frameFacts := call.cached_frame x
  have sameEpoch : getCurrentEpoch call.cached = getCurrentEpoch call.before.state :=
    frameFacts.1
  have weight : effectiveWeight call.cached = effectiveWeight call.before.state := by
    funext k
    simp only [effectiveWeight, validators]
  have keys : keysAt call.cached = keysAt call.before.state := by
    funext indices
    unfold keysAt
    rw [validators]
  have voters : justificationVoters call.cached = justificationVoters call.before.state := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok call.cachedOk
    funext epoch
    rw [cachedEq]
    rfl
  have current : refKeys call.cached = refKeys call.before.state := by
    unfold refKeys justificationKeys
    rw [frameFacts.2.1, keys, voters, sameEpoch]
  unfold creditedStateDrift quorumsAt voterCredit
  change ((recentRefKeys call.cached).powerset.filter fun Q =>
      2 * Models.stake (effectiveWeight call.cached) (refKeys call.cached) ≤
        3 * Models.stake (effectiveWeight call.cached) Q).sup (fun Q =>
      stateDrift x ⟨call.before.fork, call.cached⟩ -
        (3 * (∑ k ∈ (refKeys x.state ∩ Q).filter (· ∉ excluded),
          (effectiveWeight x.state k - effectiveWeight call.cached k)) +
        ∑ k ∈ (refKeys x.state ∩ Q).filter (· ∈ excluded),
          (effectiveWeight x.state k - effectiveWeight call.cached k))) = _
  rw [frameFacts.2.2.1, frameFacts.2.2.2, weight, current]

private theorem selected_call_credited_le {g x y : ForkedBeaconState preset}
    (excluded : Finset BLSPubkey)
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail))
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    creditedStateDrift excluded x ⟨call.before.fork, call.cached⟩ ≤
      derivedCreditedDrift excluded high tail := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  have cached := call.cached_frame x
  have epoch : (getCurrentEpoch call.before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [cached.1] at target
    omega
  have mono {u v : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u v) :
      derivedCreditedDrift excluded high pre ≤
        derivedCreditedDrift excluded high (pre.append post) := by
    induction post with
    | nil => exact Nat.le_refl _
    | snoc post step ih =>
      simp only [Run.append, derivedCreditedDrift]
      split
      · exact ih.trans (Nat.le_max_left _ _)
      · exact ih
  have last := creditedStateDrift_le_derived excluded pre epoch
  have next : derivedCreditedDrift excluded high pre ≤
      derivedCreditedDrift excluded high (pre.snoc (.slot call.advanced)) := by
    simp only [derivedCreditedDrift]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  rw [call.cached_credited excluded x]
  have result := last.trans (next.trans (mono _ post))
  simpa only [← split] using result

/-- The credited drift at the state of a call of either run is at most the larger of the tails'. -/
private theorem either_call_credited_le {g x a b : ForkedBeaconState preset}
    (excluded : Finset BLSPubkey)
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (c : EitherCall (shared.append left) (shared.append right))
    (lower : low ≤ c.targetEpoch) (upper : c.targetEpoch ≤ high) :
    creditedStateDrift excluded x c.state ≤
      max (derivedCreditedDrift excluded high left) (derivedCreditedDrift excluded high right) := by
  cases c with
  | inl c => exact (selected_call_credited_le excluded shared left parameters low high starts c
      lower upper).trans (Nat.le_max_left _ _)
  | inr c => exact (selected_call_credited_le excluded shared right parameters low high starts c
      lower upper).trans (Nat.le_max_right _ _)

open Classical in
/-- The credited bound at two calls between the conflicting epochs, or hash evidence. -/
private theorem accountable_safety_at_calls_credited {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (j : Checkpoint)
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared) :
    (∃ one two : EitherCall (shared.append left) (shared.append right),
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        creditedStateDrift (accountableKeys shared left right) x one.state +
        creditedStateDrift (accountableKeys shared left right) x two.state) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have starts := conflict_starts shared left right _ j ordered conflict
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis .realized .realized j field ordered conflict
      (PqSettledFrom.of_append shared left withinA starts)
      (PqSettledFrom.of_append shared right withinB starts) with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · obtain ⟨recentOne, quorumOne, recentTwo, quorumTwo, bound⟩ :=
      view_pair_reference_bound_credited shared left right parameters genesis
        starts enoughA enoughB (va := .realized) (vb := .realized) trivial trivial one two
        lowerOne lowerTwo upperOne upperTwo overlap withinA withinB possessed keys
        (refKeys x.state) (Finset.Subset.refl _)
    -- For a reference key, being outside the accountable keys is not being accountable.
    have outside (q : Finset BLSPubkey) :
        (refKeys x.state ∩ q).filter (¬ Accountable shared left right ·) =
          (refKeys x.state ∩ q).filter (· ∉ accountableKeys shared left right) := by
      ext k
      simp only [accountableKeys, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨fresh, inQ⟩, notAcc⟩
        exact ⟨⟨fresh, inQ⟩, fun h => notAcc h.2⟩
      · rintro ⟨⟨fresh, inQ⟩, notAcc⟩
        exact ⟨⟨fresh, inQ⟩, fun h => notAcc ⟨fresh, h⟩⟩
    have inside (q : Finset BLSPubkey) :
        (refKeys x.state ∩ q).filter (Accountable shared left right) =
          (refKeys x.state ∩ q).filter (· ∈ accountableKeys shared left right) := by
      ext k
      simp only [accountableKeys, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨fresh, inQ⟩, acc⟩
        exact ⟨⟨fresh, inQ⟩, fresh, acc⟩
      · rintro ⟨⟨fresh, inQ⟩, -, acc⟩
        exact ⟨⟨fresh, inQ⟩, acc⟩
    rw [outside one.voters, outside two.voters, inside one.voters, inside two.voters] at bound
    -- Each call's voters are one of the quorums that its credited drift ranges over.
    have credited {z : ForkedBeaconState preset} {view : TerminalView z}
        {run : Run config checks g z} (q : ViewQuorum run view)
        (recent : q.voters ⊆ recentRefKeys q.state.state)
        (quorum : 2 * Models.stake (effectiveWeight q.state.state) (refKeys q.state.state) ≤
          3 * Models.stake (effectiveWeight q.state.state) q.voters) :
        stateDrift x q.state - voterCredit (accountableKeys shared left right) q.voters x q.state ≤
          creditedStateDrift (accountableKeys shared left right) x q.state := by
      unfold creditedStateDrift
      refine Finset.le_sup (f := fun Q => stateDrift x q.state -
        voterCredit (accountableKeys shared left right) Q x q.state) ?_
      unfold quorumsAt
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr recent, quorum⟩
    have c₁ := credited one recentOne quorumOne
    have c₂ := credited two recentTwo quorumTwo
    -- The reference is `x`'s FFG voters, so the drift on it is the drift.
    have drift (y : ForkedBeaconState preset) :
        stateDriftOn (refKeys x.state) x y = stateDrift x y := rfl
    rw [drift, drift] at bound
    have credits : Models.stake (effectiveWeight x.state) (refKeys x.state) +
        voterCredit (accountableKeys shared left right) one.voters x one.state +
        voterCredit (accountableKeys shared left right) two.voters x two.state ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        stateDrift x one.state + stateDrift x two.state := by
      have accountable :
          Models.stake (effectiveWeight x.state) (accountableKeys shared left right) =
          Models.stake (effectiveWeight x.state)
            ((refKeys x.state).filter (Accountable shared left right)) := rfl
      rw [accountable]
      unfold voterCredit
      omega
    have total : Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        creditedStateDrift (accountableKeys shared left right) x one.state +
        creditedStateDrift (accountableKeys shared left right) x two.state := by
      omega
    obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨.inl one, .inr two, lowerOne, upperOne, lowerTwo, upperTwo, total⟩
  · exact .inr hashes

/-- `accountable_safety`, with each tail's drift credited by its quorums' own voters.

A key that votes in its branch's quorum takes credit for its fall, three times if not accountable.

It implies `accountable_safety` (`CreditedAccountableOrHashEvidence.accountableOrHashEvidence`).

The registrations of the shared prefix are held by their owners, as for `accountable_safety`. -/
theorem accountable_safety_credited {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- If either branch reaches Izar, the common prefix already includes the upgrade.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    (possessed : shared.RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    CreditedAccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety_at_calls_credited shared left right parameters genesis
    b.state.finalizedCheckpoint enoughA enoughB (.inr (.inr rfl)) ordered conflict
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) possessed keys with
    witnesses | hashes
  · obtain ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩ := witnesses
    have start := conflict_starts shared left right _ _ ordered conflict
    have first := either_call_credited_le (accountableKeys shared left right) shared left right
      parameters _ _ start one lowerOne upperOne
    have second := either_call_credited_le (accountableKeys shared left right) shared left right
      parameters _ _ start two lowerTwo upperTwo
    exact .inl (.inl (by omega))
  · exact .inl (.inr hashes)

/-- Conflicting finalized fields of the two runs give the direct-safety bound or hash evidence.

A tail's drift is the largest over its states up to one epoch past the right finalized epoch.

Both runs end before Izar, so no legacy key is derived. -/
theorem accountable_safety_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of direct accountable safety, with both runs before Izar.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- Both branches end before the Izar upgrade.
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat :=
  have sharedEarly : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA
  (accountable_safety shared left right parameters genesis
    (pqInSharedPrefix_of_lt_izar earlyA earlyB)
    (shared.registrationsPossessed_of_uncrossed (.inl sharedEarly))
    enoughA enoughB ordered conflict).resolve_right
    (NoLegacyKeyCollision.of_lt_pq shared sharedEarly)

/-- Two conflicting finalized checkpoints put the epoch of `x` at or before the earlier one.

The first checkpoint has the earlier epoch. -/
theorem epoch_le_of_conflict {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    (getCurrentEpoch x.state).toNat ≤ a.state.finalizedCheckpoint.epoch.toNat := by
  have start := conflict_starts shared left right _ _ ordered conflict
  rw [getCurrentEpoch_toNat]
  -- The slot of `x` is at most the first slot of the earlier epoch.
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact start)

/-- Direct accountable safety in its one-third form, for a stable set of unslashed FFG voter keys.

Otherwise the hashes of the runs show evidence.

Or two keys of the prefix derive one legacy key at the upgrade to PQ: SHAKE256 collides.

It assumes, as direct accountable safety does, that a run reaching PQ reaches it in the prefix. -/
theorem accountable_safety_third {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The registrations of the shared prefix are held by their owners.
    (possessed : shared.RegistrationsPossessed)
    -- The left run has FFG stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has FFG stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the two runs conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- Each state `u` of the left tail, `x` included, keeps the keys, and its recent keys vote.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed voter keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u)
    -- Each state `u` of the right tail, `x` included, keeps the keys, and its recent keys vote.
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed voter keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u) :
    -- The accountable keys hold at least a third of the unslashed FFG voter stake at `x`.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  -- The epoch of `x` is at or before the earlier finalized epoch, so within the window.
  have startEpoch : (getCurrentEpoch x.state).toNat ≤
      b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have earlier := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  have zeroA := derivedDrift_eq_zero_of_stableKeys _ left startEpoch stableA
  have zeroB := derivedDrift_eq_zero_of_stableKeys _ right startEpoch stableB
  rcases accountable_safety shared left right parameters genesis upgraded possessed enoughA enoughB
    ordered conflict with (bound | hashes) | keys
  · rw [zeroA, zeroB] at bound
    exact .inl (by simpa using bound)
  · exact .inr (.inl hashes)
  · exact .inr (.inr keys)

/-- Direct accountable safety in its one-third form, for a stable set of unslashed FFG voter keys.

The accountable keys hold at least a third of the unslashed FFG voter stake at `x`.

Otherwise SHA-256 collides in the root of a header of the runs, or a header or state has root zero.

Both runs end before Izar, so no legacy key is derived. -/
theorem accountable_safety_third_of_lt_pq {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the one-third form, with both runs before Izar.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- Both branches end before the Izar upgrade.
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  have sharedEarly : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA
  (accountable_safety_third shared left right parameters genesis
    (pqInSharedPrefix_of_lt_izar earlyA earlyB)
    (shared.registrationsPossessed_of_uncrossed (.inl sharedEarly)) enoughA enoughB ordered
    conflict stableA stableB).imp_right fun result =>
      result.resolve_right (NoLegacyKeyCollision.of_lt_pq shared sharedEarly)

/-- The drift at the state of a quorum of the view is at most the drift of the tail.

The quorum targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`.

The test of the step counts at the last state, at most one epoch past `high`. -/
private theorem view_drift {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x a)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    {view : TerminalView a} (call : ViewQuorum (shared.append tail) view)
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    stateDrift x call.state ≤ derivedDrift high tail := by
  cases call with
  | inl c => exact selected_call_drift_le shared tail parameters low high starts c lower upper
  | inr c =>
    exact stateDrift_le_derivedDrift tail
      (c.currentEpoch_le.trans (Nat.add_le_add_right upper 1))

namespace Internal

/-- Conflicting finalized and justified fields of the views give the bound or hash evidence.

Neither tail may cross into PQ, whose upgrade rewrites the key of every validator.

No two keys of the prefix may derive one legacy key at that upgrade. -/
theorem accountable_safety_justified_terminal {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- A view is the last state of a run, or one justification step on it, as fork choice runs it.
    (va : TerminalView a) (vb : TerminalView b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- Neither tail crosses into PQ, and the shared prefix derives no colliding legacy keys.
    (uncrossedA : IzarUncrossed x.fork a.fork) (uncrossedB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    (j : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The view of `a` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalA : va.enough j.epoch.toNat)
    -- The view of `b` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalB : vb.enough j.epoch.toNat)
    -- The checkpoint `j` is a justified field of the view of `b`.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint)
    -- The justified field is at the finalized epoch of the view of `a` or later.
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of the view of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right)
      va.state.finalizedCheckpoint j) :
    -- The direct-safety bound holds through `j.epoch + 1`, or the hashes of the runs show evidence.
    AccountableOrHashEvidence shared left right j.epoch.toNat := by
  have starts := conflict_starts shared left right _ _ ordered conflict
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis va vb j (field.imp_right Or.inl) ordered conflict
      (PqSettledFrom.of_append shared left uncrossedA starts)
      (PqSettledFrom.of_append shared right uncrossedB starts) with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have bound := view_pair_bound shared left right parameters genesis starts enoughA enoughB
      terminalA terminalB one two lowerOne lowerTwo upperOne upperTwo overlap uncrossedA
      uncrossedB possessed keys
    -- The step of a view counts at the last state, which lies within the horizon of the drift.
    have first := view_drift shared left parameters _ _ starts one lowerOne upperOne
    have second := view_drift shared right parameters _ _ starts two lowerTwo upperTwo
    exact .inl (by omega)
  · exact .inr hashes

end Internal

/-- Conflicting finalized and justified fields of the runs give the bound or hash evidence.

A run that reaches PQ has the PQ upgrade in the shared prefix (`PqInSharedPrefix`).

The upgrade rewrites every key from the registrations of its own branch.

Otherwise two keys of the prefix derive one legacy key at that upgrade: SHAKE256 collides. -/
theorem accountable_safety_justified {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The registrations of the shared prefix are held by their owners.
    (possessed : shared.RegistrationsPossessed)
    (j : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field of `b`.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint)
    -- The justified field is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- With that order, the conflict puts `x` no later than the first slot of the finalized epoch.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    -- The direct-safety bound holds through `j.epoch + 1`, or the hashes of the runs show evidence.
    AccountableOrHashEvidence shared left right j.epoch.toNat ∨
      -- Otherwise two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  by_cases collision : LegacyKeyCollision shared.legacyKeys
  · exact .inr collision
  exact .inl (Internal.accountable_safety_justified_terminal shared left right .realized .realized
    parameters genesis (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) possessed collision j
    enoughA enoughB
    trivial trivial field ordered conflict)

namespace Internal

/-- Two justified fields of the views at one epoch are equal, or bound the accountable stake.

Neither tail may cross into PQ, whose upgrade rewrites the key of every validator.

No two keys of the prefix may derive one legacy key at that upgrade. -/
theorem accountable_justified_unique_terminal {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, two tails from `x` to `a` and to `b`, and their views.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (va : TerminalView a) (vb : TerminalView b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- Neither tail crosses into PQ, and the shared prefix derives no colliding legacy keys.
    (uncrossedA : IzarUncrossed x.fork a.fork) (uncrossedB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    (j k : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The view of `a` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalA : va.enough j.epoch.toNat)
    -- The view of `b` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalB : vb.enough j.epoch.toNat)
    -- The checkpoint `j` is a justified field of the view of `a`.
    (fieldA : j = va.state.previousJustifiedCheckpoint ∨ j = va.state.currentJustifiedCheckpoint)
    -- The checkpoint `k` is a justified field of the view of `b`.
    (fieldB : k = vb.state.previousJustifiedCheckpoint ∨ k = vb.state.currentJustifiedCheckpoint)
    -- The two checkpoints have one epoch.
    (epoch : j.epoch = k.epoch)
    -- The state `x` is no later than the first slot of that epoch.
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The checkpoints are equal.
    j = k ∨
      -- Or the direct-safety bound holds through `j.epoch + 1`, or the runs' hashes show evidence.
      AccountableOrHashEvidence shared left right j.epoch.toNat := by
  classical
  by_cases same : j = k
  · exact .inl same
  -- A quorum cannot target genesis, because its current epoch is at least two.
  have positive {z : ForkedBeaconState preset} {run : Run config checks g z}
      {view : TerminalView z} (quorum : ViewQuorum run view) :
      0 < quorum.target.epoch.toNat := by
    have one := toNat_genesisEpoch_add_one
    cases quorum with
    | inl call | inr call =>
      have later := UInt64.lt_iff_toNat_lt.mp call.later
      rw [one] at later
      change 0 < call.target.epoch.toNat
      rw [call.targetEpoch]
      cases call.current <;> simp only [Bool.false_eq_true, ↓reduceIte,
        getPreviousEpoch_toNat] <;> omega
  rcases view_justified_fields (shared.append left) genesis va j fieldA with
    initialA | ⟨one, targetA⟩ <;>
  rcases view_justified_fields (shared.append right) genesis vb k fieldB with
    initialB | ⟨two, targetB⟩
  · exact .inl (initialA.trans initialB.symm)
  · have zero : j.epoch.toNat = 0 := by rw [initialA]; rfl
    have pos := positive two
    rw [targetB, ← epoch] at pos
    omega
  · have zero : k.epoch.toNat = 0 := by rw [initialB]; rfl
    have pos := positive one
    rw [targetA, epoch] at pos
    omega
  have withinA : one.target.epoch.toNat = j.epoch.toNat := by rw [targetA]
  have withinB : two.target.epoch.toNat = j.epoch.toNat := by rw [targetB, epoch]
  have overlap := view_same_epoch _ _ parameters genesis one two
    (by rw [targetA, targetB]; exact epoch) (by rw [targetA, targetB]; exact same)
    (PqSettledFrom.of_append shared left uncrossedA starts)
    (PqSettledFrom.of_append shared right uncrossedB starts) withinA.ge
  have bound := view_pair_bound shared left right parameters genesis starts enoughA enoughB
    terminalA terminalB one two withinA.ge withinB.ge withinA.le withinB.le overlap uncrossedA
    uncrossedB possessed keys
  have first := view_drift shared left parameters _ _ starts one withinA.ge withinA.le
  have second := view_drift shared right parameters _ _ starts two withinB.ge withinB.le
  exact .inr (.inl (by omega))

end Internal

/-- Two justified fields of the runs at one epoch are equal, or they bound the accountable stake.

A run that reaches PQ has the PQ upgrade in the shared prefix (`PqInSharedPrefix`).

The upgrade rewrites every key from the registrations of its own branch.

Otherwise two keys of the prefix derive one legacy key at that upgrade: SHAKE256 collides. -/
theorem accountable_justified_unique {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ has the PQ upgrade in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The registrations of the shared prefix are held by their owners.
    (possessed : shared.RegistrationsPossessed)
    (j k : Checkpoint)
    -- The left run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has FFG voter stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field of `a`.
    (fieldA : j = a.state.previousJustifiedCheckpoint ∨ j = a.state.currentJustifiedCheckpoint)
    -- The checkpoint `k` is a justified field of `b`.
    (fieldB : k = b.state.previousJustifiedCheckpoint ∨ k = b.state.currentJustifiedCheckpoint)
    -- The two checkpoints have one epoch.
    (epoch : j.epoch = k.epoch)
    -- The state `x` is no later than the first slot of that epoch.
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The checkpoints are equal.
    j = k ∨
      -- Or the direct-safety bound holds through `j.epoch + 1`, or the runs' hashes show evidence.
      AccountableOrHashEvidence shared left right j.epoch.toNat ∨
      -- Otherwise two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  by_cases collision : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr collision)
  exact (Internal.accountable_justified_unique_terminal shared left right .realized .realized
    parameters genesis (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) possessed collision j k
    enoughA enoughB
    trivial trivial fieldA fieldB epoch starts).imp id Or.inl

/-- Data that one of the two runs checked in an aggregate that names `key`. -/
def VerifiedEither {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) (data : AttestationData) : Prop :=
  (∃ c : AttestationCheck left key, c.indexed.data = data) ∨
    ∃ c : AttestationCheck right key, c.indexed.data = data

/-- Two conflicting messages that name `key`, each with a check that one of the runs executed. -/
def VerifiedConflict {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) : Prop :=
  (∃ d₁ d₂, VerifiedEither left right key d₁ ∧ VerifiedEither left right key d₂ ∧
      isSlashableAttestationData d₁ d₂ = true) ∨
    (∃ c : HeaderCheck left key, ProposerConflict c.slashing) ∨
    ∃ c : HeaderCheck right key, ProposerConflict c.slashing

/-- A slashing that a block of one run applied gives two checks of its own.

They are two checks of attestations that conflict, or two checks of conflicting headers. -/
theorem checked_of_slashingEvidence {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {key : BLSPubkey} (evidence : run.SlashingEvidence key) :
    (∃ one two : AttestationCheck run key,
      isSlashableAttestationData one.indexed.data two.indexed.data = true) ∨
    ∃ c : HeaderCheck run key, ProposerConflict c.slashing := by
  obtain ⟨x, y, step, member, evidence⟩ := evidence
  cases step with
  | slot _ => exact evidence.elim
  | block engine signed due applied =>
    rcases evidence with ⟨slashing, included, v, found, rfl⟩ |
      ⟨slashing, included, i, named, v, found, rfl⟩
    · obtain ⟨c, _, conflict⟩ := Run.headerCheck_of_proposerSlashing member included found
      exact .inr ⟨c, conflict⟩
    · obtain ⟨one, two, first, second, conflict⟩ :=
        Run.attestationChecks_of_attesterSlashing member included named found
      exact .inl ⟨one, two, by rw [first, second]; exact conflict⟩

/-- Every accountable key has two conflicting messages, each checked by one of the runs.

Each check is that of an indexed attestation or of a header, and it accepted.

It holds for any signature checks, so it says which checks accepted, not who signed.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem verifiedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (key : BLSPubkey)
    (accountable : Accountable shared left right key) :
    VerifiedConflict (shared.append left) (shared.append right) key := by
  -- Evidence in a tail is evidence in the run that the tail ends.
  have lift {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (evidence : tail.SlashingEvidence key) : (shared.append tail).SlashingEvidence key := by
    obtain ⟨u, w, step, member, evidence⟩ := evidence
    exact ⟨u, w, step, (shared.contains_append tail step).mpr (.inr member), evidence⟩
  rcases accountable with ⟨d₁, d₂, first, second, conflict⟩ | evidence | evidence
  · have verified {data : AttestationData}
        (accepted : AcceptedEither (shared.append left) (shared.append right) key data) :
        VerifiedEither (shared.append left) (shared.append right) key data :=
      accepted.imp (Run.attestationCheck_of_accepted lookahead)
        (Run.attestationCheck_of_accepted lookahead)
    exact .inl ⟨d₁, d₂, verified first, verified second, conflict⟩
  · rcases checked_of_slashingEvidence (lift left evidence) with
      ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · exact .inl ⟨_, _, .inl ⟨one, rfl⟩, .inl ⟨two, rfl⟩, conflict⟩
    · exact .inr (.inl ⟨c, conflict⟩)
  · rcases checked_of_slashingEvidence (lift right evidence) with
      ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · exact .inl ⟨_, _, .inr ⟨one, rfl⟩, .inr ⟨two, rfl⟩, conflict⟩
    · exact .inr (.inr ⟨c, conflict⟩)

/-! ## The pair form with accountable losses and non-voter boundaries left out (task 490) -/

open Classical in
/-- The drift from `x` at `y` that the voting form of accountable safety charges.

The losses of the keys in `acc` are left out.

So is the boundary charge of the keys of `acc` outside `V`, the quorum's voters at `y`.

It is at most `stateDrift x y`. -/
noncomputable def votingDrift (acc V : Finset BLSPubkey) (x y : ForkedBeaconState preset) : Nat :=
  2 * (∑ k ∈ (refKeys x.state \ acc).filter (¬ SlashedAt y.state ·),
    (effectiveWeight x.state k -
      Models.supported (recentRefKeys y.state) (effectiveWeight y.state) k)) +
    (∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k -
      Models.supported (refKeys x.state) (effectiveWeight x.state) k)) +
    2 * Models.stake (effectiveWeight y.state)
      ((recentRefKeys y.state \ refKeys y.state) \ (acc \ V))

open Classical in
/-- Two quorums with slashable common voters bound the unslashed FFG voters at `x`.

The bound is three times the accountable stake and the voting drift at each quorum's state. -/
private theorem view_pair_voting {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (enoughA : EnoughStake (shared.append left) high)
    (enoughB : EnoughStake (shared.append right) high)
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    (terminalB : vb.enough high)
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    (lowerOne : low ≤ one.target.epoch.toNat) (lowerTwo : low ≤ two.target.epoch.toNat)
    (withinOne : one.target.epoch.toNat ≤ high) (withinTwo : two.target.epoch.toNat ≤ high)
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key)
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      votingDrift (accountableKeys shared left right) one.voters x one.state +
      votingDrift (accountableKeys shared left right) two.voters x two.state := by
  classical
  let reference := refKeys x.state
  let bad := accountableKeys shared left right
  have facts {z : ForkedBeaconState preset} {tail : Run config checks x z}
      {view : TerminalView z}
      (enough : EnoughStake (shared.append tail) high) (terminal : view.enough high)
      (uncrossed : IzarUncrossed x.fork z.fork)
      (included : ∀ k, tail.SlashingEvidence k → Accountable shared left right k)
      (call : ViewQuorum (shared.append tail) view) (lower : low ≤ call.target.epoch.toNat)
      (within : call.target.epoch.toNat ≤ high) :
      call.voters ⊆ recentRefKeys call.state.state ∧
      2 * Models.stake (effectiveWeight call.state.state) (refKeys call.state.state) ≤
        3 * Models.stake (effectiveWeight call.state.state) call.voters ∧
      ∀ k ∈ reference \ bad, ¬ SlashedAt call.state.state k := by
    have tailKeys := keys.append tail uncrossed
    have tailPossessed := possessed.append (tail.registrationsPossessed_of_uncrossed uncrossed)
    refine ⟨view_voters_recent _ parameters genesis call tailPossessed tailKeys,
      (Nat.mul_le_mul_left 2 (Models.stake_mono (refKeys_subset_justificationKeys _))).trans
        (view_quorum_count _ genesis enough terminal call within tailPossessed tailKeys), ?_⟩
    have slashed : ∀ v ∈ call.state.state.validators.data.toList, v.slashed = true →
        SlashedAt x.state v.pubkey ∨ tail.SlashingEvidence v.pubkey := by
      cases call with
      | inr c => exact fun v member flag => tail.slashed_evidence v member flag uncrossed
      | inl c =>
        intro v found flag
        obtain ⟨pre, post, split⟩ := tail.contains_split (.slot c.advanced)
          (call_after_reference shared tail parameters low starts c lower)
        obtain ⟨_, _, _, _, validators, _⟩ := c.toEpochCall.selected_prefix
        refine (pre.slashed_evidence v
          (by simpa only [ViewQuorum.state, validators] using found) flag
          (((Run.nil.snoc (.slot c.advanced)).append post).izarUncrossed_prefix
            uncrossed)).imp_right
          ?_
        rintro ⟨u, w, step, inside, evidence⟩
        refine ⟨u, w, step, ?_, evidence⟩
        rw [split]
        exact (Run.contains_append _ post step).mpr (.inl (.earlier inside _))
    intro k hk
    obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp hk
    rintro ⟨v, found, key, flag⟩
    rcases slashed v found flag with early | evidence
    · exact (Finset.mem_filter.mp fresh).2 (key ▸ early)
    · exact absent (Finset.mem_filter.mpr ⟨fresh, key ▸ included _ evidence⟩)
  obtain ⟨recentOne, quorumOne, cleanOne⟩ :=
    facts enoughA terminalA withinA (fun _ h => .inr (.inl h)) one lowerOne withinOne
  obtain ⟨recentTwo, quorumTwo, cleanTwo⟩ :=
    facts enoughB terminalB withinB (fun _ h => .inr (.inr h)) two lowerTwo withinTwo
  let accountable := bad ∪ (one.voters ∩ two.voters)
  have same : reference ∩ accountable = bad := by
    ext k
    simp only [accountable, bad, reference, accountableKeys, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro ⟨fresh, h | h⟩
      · exact h
      · exact ⟨fresh, .inl (overlap k (Finset.mem_inter.mpr h))⟩
    · intro h; exact ⟨h.1, .inl h⟩
  -- The losses are summed over the reference keys outside the accountable ones.
  have lossLe (s : ForkedBeaconState preset)
      (clean : ∀ k ∈ reference \ bad, ¬ SlashedAt s.state k) :
      (∑ k ∈ reference \ accountable,
        (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
          (effectiveWeight s.state) k)) ≤
      ∑ k ∈ (reference \ bad).filter (¬ SlashedAt s.state ·),
        (effectiveWeight x.state k - Models.supported (recentRefKeys s.state)
          (effectiveWeight s.state) k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (by intros; omega)
    have inside : k ∈ reference \ bad :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left hk
    exact Finset.mem_filter.mpr ⟨inside, clean k inside⟩
  -- A non-voting key of the accountable set takes no boundary charge.
  have outsideLe (s : ForkedBeaconState preset) (V : Finset BLSPubkey) :
      Models.stake (effectiveWeight s.state)
        ((recentRefKeys s.state \ refKeys s.state) \ (accountable \ V)) ≤
      Models.stake (effectiveWeight s.state)
        ((recentRefKeys s.state \ refKeys s.state) \ (bad \ V)) :=
    Models.stake_mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _)))
  have bound := Models.stake_le_accountable_add_change_credited_voting reference
    (refKeys one.state.state) (refKeys two.state.state)
    (recentRefKeys one.state.state) (recentRefKeys two.state.state) one.voters two.voters
    accountable (effectiveWeight x.state) (effectiveWeight one.state.state)
    (effectiveWeight two.state.state)
    (∑ k ∈ (reference \ bad).filter (¬ SlashedAt one.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentRefKeys one.state.state)
        (effectiveWeight one.state.state) k))
    (∑ k ∈ (reference \ bad).filter (¬ SlashedAt two.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentRefKeys two.state.state)
        (effectiveWeight two.state.state) k))
    (∑ k ∈ recentRefKeys one.state.state, (effectiveWeight one.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (∑ k ∈ recentRefKeys two.state.state, (effectiveWeight two.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (Models.stake (effectiveWeight one.state.state)
      ((recentRefKeys one.state.state \ refKeys one.state.state) \ (bad \ one.voters)))
    (Models.stake (effectiveWeight two.state.state)
      ((recentRefKeys two.state.state \ refKeys two.state.state) \ (bad \ two.voters)))
    (refKeys_subset_recentRefKeys _) (refKeys_subset_recentRefKeys _) recentOne recentTwo
    quorumOne quorumTwo Finset.subset_union_right (lossLe one.state cleanOne)
    (lossLe two.state cleanTwo) (Nat.le_refl _) (Nat.le_refl _)
    (outsideLe one.state one.voters) (outsideLe two.state two.voters)
  rw [same] at bound
  unfold votingDrift
  dsimp only [bad, reference] at bound ⊢
  omega

/-- Caching the slot keeps the voting drift. -/
theorem QuorumCall.cached_votingDrift {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (acc V : Finset BLSPubkey)
    (x : ForkedBeaconState preset) :
    votingDrift acc V x ⟨call.before.fork, call.cached⟩ = votingDrift acc V x call.before := by
  obtain ⟨_, _, _, frame, validators, _⟩ := call.toEpochCall.selected_prefix
  have frameFacts := call.cached_frame x
  have weight : effectiveWeight call.cached = effectiveWeight call.before.state := by
    funext k
    simp only [effectiveWeight, validators]
  have keys : keysAt call.cached = keysAt call.before.state := by
    funext indices
    unfold keysAt
    rw [validators]
  have voters : justificationVoters call.cached = justificationVoters call.before.state := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok call.cachedOk
    funext epoch
    rw [cachedEq]
    rfl
  have current : refKeys call.cached = refKeys call.before.state := by
    unfold refKeys justificationKeys
    rw [frameFacts.2.1, keys, voters, frameFacts.1]
  classical
  simp only [votingDrift]
  rw [frameFacts.2.1, frameFacts.2.2.1, weight, current]

/-- A selected call of a tail splits the tail at the state before its slot, within the horizon. -/
private theorem selected_call_split {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail))
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    ∃ (pre : Run config checks x call.before) (post : Run config checks call.before y),
      pre.append post = tail ∧ (getCurrentEpoch call.before.state).toNat ≤ high + 1 := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  have cached := call.cached_frame x
  have target := call.currentEpoch_le
  rw [cached.1] at target
  refine ⟨pre, (Run.nil.snoc (.slot call.advanced)).append post, ?_, by omega⟩
  rw [← Run.snoc_append_eq, ← split]

/-- **The pair form of accountable safety, with the voting drift at two states of the tails.**

Each tail splits at the state before its quorum's slot.

That state is within one epoch past the right finalized epoch.

The unslashed FFG voter stake at `x` is at most three times the accountable stake.

To it adds the voting drift at those two states, with each quorum's voters.

It is the bound of `accountable_safety` before its drift is read as twice the larger maximum.

The registrations of the shared prefix are held by their owners, as for `accountable_safety`. -/
theorem accountable_safety_voting {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- If either branch reaches Izar, the common prefix already includes the upgrade.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    (possessed : shared.RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    ((∃ (uL : ForkedBeaconState preset) (preL : Run config checks x uL)
        (postL : Run config checks uL a) (VL : Finset BLSPubkey)
        (uR : ForkedBeaconState preset) (preR : Run config checks x uR)
        (postR : Run config checks uR b) (VR : Finset BLSPubkey),
        preL.append postL = left ∧ preR.append postR = right ∧
        (getCurrentEpoch uL.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 ∧
        (getCurrentEpoch uR.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 ∧
        Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
          3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          votingDrift (accountableKeys shared left right) VL x uL +
          votingDrift (accountableKeys shared left right) VR x uR) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  have withinA := PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late)
  have withinB := PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)
  have starts := conflict_starts shared left right _ _ ordered conflict
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis .realized .realized b.state.finalizedCheckpoint (.inr (.inr rfl))
      ordered conflict
      (PqSettledFrom.of_append shared left withinA starts)
      (PqSettledFrom.of_append shared right withinB starts) with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have bound := view_pair_voting shared left right parameters genesis starts enoughA enoughB
      (va := .realized) (vb := .realized) trivial trivial one two lowerOne lowerTwo upperOne
      upperTwo overlap withinA withinB possessed keys
    obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    obtain ⟨preL, postL, splitL, epochL⟩ :=
      selected_call_split shared left parameters _ _ starts one lowerOne upperOne
    obtain ⟨preR, postR, splitR, epochR⟩ :=
      selected_call_split shared right parameters _ _ starts two lowerTwo upperTwo
    have frameL := fun V => one.cached_votingDrift (accountableKeys shared left right) V x
    have frameR := fun V => two.cached_votingDrift (accountableKeys shared left right) V x
    refine .inl (.inl ⟨_, preL, postL, one.voters, _, preR, postR, two.voters, splitL, splitR,
      epochL, epochR, ?_⟩)
    change _ ≤ _ + votingDrift _ one.voters x ⟨one.before.fork, one.cached⟩ +
      votingDrift _ two.voters x ⟨two.before.fork, two.cached⟩ at bound
    rw [frameL, frameR] at bound
    exact bound
  · exact .inl (.inr hashes)

end EthLib.Consensus.DirectSafety
