import KernelControls.LeakWitnessCross0
import KernelControls.LeakWitnessCross1
import KernelControls.LeakWitnessBlock
import KernelControls.LeakWitnessBlockHeader
import KernelControls.LeakWitnessBlockReveal
import EthLib.Consensus.Proofs.Transition.InactivityLeakCore

/-!
# A witness of the premises of `twoThirds_of_coreTarget_leakRun`

Premise witness for the core leak run, pq-orbit-swarm task 442, under pq-orbit-swarm task 438.

Consistency only: `missing` is made trivially true.

The offline members start at the threshold, 1024 ETH, so none is above it.

The run is two epoch transitions, the fewest that `long` allows at that threshold on minimal.

It starts at `s0`, a constructed leaking PQ state at slot 87 that is not a run from genesis.

It ends at `sF`, after the block of slot 98, whose online members' votes fill epoch 11.

The configuration is minimal with PQ at epoch 10, in the family of `Config.minimal`.

The checks are `.acceptAll`, the witness's choice.

- `leakRun_witness`: every premise holds, so the theorem's conclusion holds for this run.
- `twoThirds_at_end`: the run's own conclusion, the third case: 2 · 12,288 ≤ 3 · 8,192 ETH.

The run's steps are checked in the kernel in the modules this file imports, each on its own.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter Relation

/-- The state before each epoch transition, and the last state. -/
def states : Nat → BeaconState Preset.minimal .pq
  | 0 => s0
  | 1 => s95
  | _ => sF

/-- The state after each epoch transition. -/
def slotted : Nat → BeaconState Preset.minimal .pq
  | 0 => s88
  | _ => s96

/-- The online members. -/
def online : List ValidatorIndex := [0, 1, 2, 3]

/-- The offline members, as positions. -/
def offline : List Nat := [4, 5, 6, 7]

/-- The key of each position at the start. -/
def keys (j : Nat) : Cryptography.Bls.BLSPubkey :=
  match s0.validators.data[j]? with
  | some validator => validator.pubkey
  | none => ⟨Vector.replicate 48 0⟩

/-- The key of each online member at the start. -/
def voterKeys (v : ValidatorIndex) : Cryptography.Bls.BLSPubkey := keys v.toNat

/-- The stake of each online member: 2048 ETH. -/
def stake (_ : ValidatorIndex) : Nat := 2048000000000

/-- The largest effective balance of each offline member: 2048 ETH, by its credentials. -/
def largest (_ : Nat) : Gwei := 2048000000000

/-- An `Option.all` check gives the property of the value it holds. -/
theorem of_all {α : Type} {o : Option α} {p : α → Bool} (holds : o.all p = true) :
    ∀ a, o = some a → p a = true := by
  intro a same
  subst same
  simpa using holds

/-- An online member is one of the positions 0 to 3. -/
theorem online_lt {v : ValidatorIndex} (onlineAt : v ∈ online) : v.toNat < 4 := by
  simp only [online, List.mem_cons, List.not_mem_nil, or_false] at onlineAt
  rcases onlineAt with rfl | rfl | rfl | rfl <;> decide

/-- The block of slot 98 succeeds and gives `sF`. -/
theorem block98Ok : processBlock config .acceptAll (.constant true) s98 block98 = .ok sF :=
  processBlock_of_stages parent98 header98 bid98 reveal98 operations98

/-- The proposer of the block of slot 98 is validator 3, an online member. -/
theorem block98_proposer : block98.proposerIndex = 3 := by decide +kernel

/-- The block of slot 98 carries no slashing and no request of its parent. -/
theorem block98_quiet : block98.body.proposerSlashings.data = #[] ∧
    block98.body.attesterSlashings.data = #[] := by
  decide +kernel

/-- The steps of epoch 11, for an offline member. -/
theorem quiet0 (j : Nat) (key : Cryptography.Bls.BLSPubkey) :
    ReflTransGen (QuietStep config .acceptAll j key) s88 s95 :=
  .head (.slot step88 (by decide)) <| .head (.slot step89 (by decide)) <|
    .head (.slot step90 (by decide)) <| .head (.slot step91 (by decide)) <|
    .head (.slot step92 (by decide)) <| .head (.slot step93 (by decide)) <|
    .single (.slot step94 (by decide))

/-- The steps of epoch 12 up to the block, for an offline member: it does not propose. -/
theorem quiet1 (j : Nat) (key : Cryptography.Bls.BLSPubkey) (offlineAt : j ∈ offline) :
    ReflTransGen (QuietStep config .acceptAll j key) s96 sF :=
  .head (.slot step96 (by decide)) <| .head (.slot step97 (by decide)) <|
    .single (.block (.constant true) block98 block98Ok
      (by rw [block98_proposer]; revert offlineAt; decide +revert)
      (fun h => absurd h.2 (by decide)) (fun h => absurd h (by decide)))

/-- The steps of epoch 11, for an online member. -/
theorem steady0 (v : Nat) (key : Cryptography.Bls.BLSPubkey) :
    ReflTransGen (VoterStep config .acceptAll v key) s88 s95 :=
  .head (.slot step88 (by decide)) <| .head (.slot step89 (by decide)) <|
    .head (.slot step90 (by decide)) <| .head (.slot step91 (by decide)) <|
    .head (.slot step92 (by decide)) <| .head (.slot step93 (by decide)) <|
    .single (.slot step94 (by decide))

/-- The steps of epoch 12 up to the block, for an online member. -/
theorem steady1 (v : Nat) (key : Cryptography.Bls.BLSPubkey) (onlineAt : v < 4) :
    ReflTransGen (VoterStep config .acceptAll v key) s96 sF := by
  refine .head (.slot step96 (by decide)) <| .head (.slot step97 (by decide)) <|
    .single (.block (.constant true) block98 block98Ok ?_ ?_ (fun h => absurd h.2 (by decide))
      (fun h => absurd h.2 (by decide)) ?_ ?_ ?_)
  · intro slashing member
    rw [block98_quiet.1] at member
    simp at member
  · intro slashing member
    rw [block98_quiet.2] at member
    simp at member
  · intro _
    simp [ExecutionRequests.NoneFrom, block98, block, ExecutionRequests.empty]
  · intro validator read
    have all := (by decide +kernel : ∀ i < 4, (s98.validators.data[i]?).all
      (fun validator => decide (getCurrentEpoch s98 < validator.withdrawableEpoch)) = true)
    exact of_decide_eq_true (of_all (all v onlineAt) validator read)
  · intro _ pending member
    have empty : (s98.pendingPartialWithdrawals (by decide)).data = #[] := by decide +kernel
    rw [empty] at member
    simp at member

/-- The pending deposits, withdrawals and consolidations are empty at the visited states. -/
theorem queues_empty : ∀ t < 2,
    ((states t).pendingDeposits (by decide)).data = #[] ∧
      ((states t).pendingPartialWithdrawals (by decide)).data = #[] ∧
      ((states t).pendingConsolidations (by decide)).data = #[] := by
  decide +kernel

/-- Every premise of `twoThirds_of_coreTarget_leakRun` holds on this run, so its conclusion does.

Consistency only: `missing` holds because no offline member is above the threshold. -/
theorem leakRun_witness :
    (∃ t < 2, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    (∃ t < 2, ∃ (w : Epoch) (previous : AttestingSet Preset.minimal),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) (by decide) (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
      2 * (12288000000000 : Gwei).toNat ≤ 3 * (8192000000000 : Gwei).toNat := by
  refine twoThirds_of_coreTarget_leakRun (config := config) (checks := .acceptAll)
    (states := states) (slotted := slotted) (epochs := 2) (threshold := 1024000000000)
    (start := 1024000000000) (online := online) (offline := offline) (keys := keys)
    (largest := largest) (voterKeys := voterKeys) (stake := stake) (startSet := set 9)
    (total := 12288000000000) (target := 8192000000000) (by decide) (by decide) (by decide)
    (by decide) Preset.incrementWithinUpwardBand_minimal (by decide) (by decide)
    ?ends ?epochSlot ?within ?nested ?startOk ?split ?quiet ?unnamed ?untargeted ?capped
    ?missing ?started ?largestAligned ?thresholdAligned ?wide ?someOnline ?distinct ?steady
    ?unslashed ?voted ?unsourced ?voterStarted ?stays ?votes ?strong ?coreTotal ?targetOk ?long
  case ends => decide +kernel
  case epochSlot =>
    intro t during
    match t, during with
    | 0, _ => exact step87
    | 1, _ => exact step95
  case within =>
    unfold BeaconState.RegistryWithinLimit
    decide +kernel
  case nested =>
    exact ⟨set 9, set 10, set 11, by decide +kernel, by decide +kernel, by decide +kernel,
      List.Sublist.refl _, List.Sublist.refl _⟩
  case startOk => decide +kernel
  case split =>
    intro v member
    have core : (set 9).core.data.toList = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [core] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  case quiet =>
    intro j offlineAt t during
    match t, during with
    | 0, _ => exact quiet0 j _
    | 1, _ => exact quiet1 j _ offlineAt
  case unnamed =>
    intro j _ t during _ deposit member
    rw [(queues_empty t during).1] at member
    simp at member
  case untargeted =>
    intro t during _ consolidation member
    rw [(queues_empty t during).2.2] at member
    simp at member
  case capped =>
    intro j offlineAt t during validator read
    have all : ∀ j ∈ offline, ∀ t < 2, ((states t).validators.data[j]?).all
        (fun v => withdrawalMaxEffectiveBalance Preset.minimal .pq v == largest j) = true := by
      decide +kernel
    exact eq_of_beq (of_all (all j offlineAt t during) validator read)
  case missing =>
    intro j offlineAt t during validator read above
    have all : ∀ j ∈ offline, ∀ t < 2, ((states t).validators.data[j]?).all
        (fun v => !decide (1024000000000 < v.effectiveBalance.toNat)) = true := by
      decide +kernel
    have below := of_all (all j offlineAt t during) validator read
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at below
    exact absurd above below
  case started =>
    intro j offlineAt
    simp only [offline, List.mem_cons, List.not_mem_nil, or_false] at offlineAt
    rcases offlineAt with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  case largestAligned => decide
  case thresholdAligned => decide
  case wide => decide
  case someOnline => decide
  case distinct => decide
  case steady =>
    intro v onlineAt t during
    match t, during with
    | 0, _ => exact steady0 v.toNat _
    | 1, _ => exact steady1 v.toNat _ (online_lt onlineAt)
  case unslashed =>
    intro v onlineAt t during validator read
    have all : ∀ i < 4, ∀ t < 2, ((states t).validators.data[i]?).all
        (fun v => !v.slashed) = true := by
      decide +kernel
    simpa using of_all (all v.toNat (online_lt onlineAt) t during) validator read
  case voted =>
    intro v onlineAt t during _ _ _
    have flags : ∀ i < 4, ∀ t < 2,
        ((states t).previousEpochParticipation (by decide)).data[i]? = some 7 := by
      decide +kernel
    exact ⟨7, flags v.toNat (online_lt onlineAt) t during, by decide, by decide⟩
  case unsourced =>
    intro t during _ consolidation member
    rw [(queues_empty t during).2.2] at member
    simp at member
  case voterStarted =>
    intro v onlineAt
    simp only [online, List.mem_cons, List.not_mem_nil, or_false] at onlineAt
    rcases onlineAt with rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, rfl, rfl, by decide +kernel⟩
  case stays =>
    intro final read v onlineAt
    have set11 : getAttestingSet (states 2) (by decide) (getPreviousEpoch (states 2)) =
        .ok (set 11) := by
      decide +kernel
    rw [set11] at read
    cases read
    rw [show (set 11).core.data.toList = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [online, List.mem_cons, List.not_mem_nil, or_false] at onlineAt
    rcases onlineAt with rfl | rfl | rfl | rfl <;> simp
  case votes =>
    intro participants read v onlineAt
    have computed : getUnslashedParticipatingIndices (states 2) (by decide)
        TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch (states 2)) = .ok [0, 1, 2, 3] := by
      decide +kernel
    rw [computed] at read
    cases read
    exact onlineAt
  case strong => decide
  case coreTotal => decide +kernel
  case targetOk => decide +kernel
  case long => decide +kernel

/-- The run's conclusion is the third case: twice the core's total is three times its target. -/
theorem twoThirds_at_end :
    2 * (12288000000000 : Gwei).toNat ≤ 3 * (8192000000000 : Gwei).toNat := by
  decide +kernel

end EthLib.Consensus.LeakWitness
