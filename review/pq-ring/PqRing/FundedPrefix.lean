import EthLib.Consensus.Proofs.DepositTree
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.Totality.Slot
import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# A funded Phase 0 prefix for the consolidation controls

The signature oracle accepts the placeholder signature. The deposit branch is checked.
This candidate genesis does not meet the launch minimum. The run stops before the first upgrade.
-/

namespace EthLib.Consensus.FundedPrefix

open Base Serialization.Ssz SszType

/-- Leave time for finalization between Heze and the combined upgrade. -/
def config : Config :=
  { Config.minimal with
    ALTAIR_FORK_EPOCH := 1, BELLATRIX_FORK_EPOCH := 1, CAPELLA_FORK_EPOCH := 1
    DENEB_FORK_EPOCH := 1, ELECTRA_FORK_EPOCH := 1, FULU_FORK_EPOCH := 1
    GLOAS_FORK_EPOCH := 1, HEZE_FORK_EPOCH := 1, PQ_FORK_EPOCH := 10 }

private theorem walk (leaf : Root) (h : Nat) :
    ∃ p, (DepositMerkleTree.create [leaf] h).generateProof 0 h = some (leaf, p) := by
  induction h with
  | zero => exact ⟨_, rfl⟩
  | succ h ih =>
    obtain ⟨p, hp⟩ := ih
    rw [DepositMerkleTree.create_succ_of_ne_nil (by simp)]
    simp [DepositMerkleTree.generateProof, Nat.min_eq_right (show 1 ≤ 2 ^ h from Nat.two_pow_pos _), hp]

/-- The first deposit has a proof against its own prefix root, including the length word. -/
theorem branch_exists (funding : DepositData) : ∃ (d : Deposit) (root leaf : Root), d.data = funding ∧
    depositRootOf #[funding] 1 = .ok root ∧ hashTreeRoot funding = .ok leaf ∧
    isValidMerkleBranch leaf d.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1) 0 root = true := by
  obtain ⟨leaf, rooted⟩ := hashTreeRoot_total (AlwaysSized.sized funding)
  let tree : DepositTree := ⟨DepositMerkleTree.create [leaf] DEPOSIT_CONTRACT_TREE_DEPTH.toNat, 1, none⟩
  have pushed : DepositTree.new.pushLeaves [leaf] = .ok tree :=
    DepositTree.pushLeaves_new _ (by change 1 ≤ _; decide)
  have leaves : [funding].mapM hashTreeRoot = .ok [leaf] := by
    simp [rooted, bind, Except.bind, pure, Except.pure]
  obtain ⟨root, read, hashed⟩ := DepositTree.hashTreeRoot_eq_getRoot_pushLeaves #[funding]
    (by change 1 ≤ _; decide) [leaf] leaves pushed
  have proof : ∃ p, tree.getProof 0 = .ok (leaf, p) := by
    obtain ⟨p, hp⟩ := walk leaf DEPOSIT_CONTRACT_TREE_DEPTH.toNat
    simp only [tree, DepositTree.getProof, DepositMerkleTree.getFinalized_create, hp]
    exact ⟨_, rfl⟩
  obtain ⟨p, found⟩ := proof
  obtain ⟨r, hr, valid⟩ := DepositTree.isValidMerkleBranch_getProof found
  rw [read, Except.ok.injEq] at hr
  subst r
  refine ⟨⟨p, funding⟩, root, leaf, rfl, ?_, rooted, valid⟩
  unfold depositRootOf
  simp only [show #[funding].extract 0 1 = #[funding] by rfl, dite_eq_left (by change 1 ≤ _; decide :
    #[funding].size ≤ DEPOSIT_CONTRACT_LIMIT), liftSsz_ok, hashed]

private theorem accepted (funding : DepositData) : isValidDepositSignature config .acceptAll funding.pubkey
    funding.withdrawalCredentials funding.amount funding.signature = .ok true := by
  obtain ⟨domain, hd⟩ := computeDomain_total config DOMAIN_DEPOSIT config.GENESIS_FORK_VERSION
    (Vector.replicate 32 0)
  obtain ⟨root, hr⟩ := computeSigningRoot_total
    (⟨funding.pubkey, funding.withdrawalCredentials, funding.amount⟩ : DepositMessage)
    (sized_of_countsBounded (by decide) _) domain
  simp only [isValidDepositSignature, isValidDepositMessageSignature, hd, liftSsz,
    Except.mapError, bind, Except.bind, hr]
  rfl

abbrev State := BeaconState Preset.minimal .phase0

variable (key : Cryptography.Bls.BLSPubkey) (credentials : Bytes32)

set_option maxRecDepth 4096 in
/-- One deposit activates its key at genesis. No signature validity is claimed. -/
theorem funded : ∃ s : State, Genesis config .acceptAll ⟨.phase0, s⟩ ∧
    s.slot = 0 ∧ s.balances.data = #[32000000000] ∧
    s.validators.data[0]?.map (fun v => (v.pubkey, v.withdrawalCredentials, isActiveValidator v 0)) =
      some (key, credentials, true) := by
  let funding : DepositData := ⟨key, credentials, 32000000000, Vector.replicate 96 0⟩
  obtain ⟨⟨proof, data⟩, root, leaf, same, deposit, rooted, valid⟩ := branch_exists funding
  change data = funding at same
  subst data
  let d : Deposit := ⟨proof, funding⟩
  obtain ⟨body, hb⟩ := hashTreeRoot_total (BeaconBlockBody.sized_of_lt (by decide)
    (emptyBody (preset := Preset.minimal) (fork := .phase0) (by decide)))
  let start : State := emptyGenesisState config (by decide) config.GENESIS_DELAY
    (Vector.replicate 32 0) 1 body
  let voted := { start with
    eth1Data := fun h => { start.eth1Data h with depositRoot := root }
    eth1DepositIndex := fun _ => 1 }
  let t := (addValidatorToRegistry voted funding.pubkey funding.withdrawalCredentials
    funding.amount).toOption.get (by rfl)
  have ht : genesisDeposit config .acceptAll (by decide) #[funding] start (d, 0) = .ok t := by
    simp only [genesisDeposit, d, Nat.zero_add, deposit, processDeposit, rooted,
      bind_ok_iff, liftSsz_ok, ensure_ok_iff]
    refine ⟨root, rfl, leaf, rfl, (), valid, 1, rfl, ?_⟩
    change applyDeposit config .acceptAll voted funding.pubkey funding.withdrawalCredentials
      funding.amount funding.signature = .ok t
    simp only [applyDeposit, show ¬Fork.pectra ≤ .phase0 by decide, ↓reduceDIte,
      applyPendingDeposit, show depositTargetPosition voted funding.pubkey
        funding.withdrawalCredentials = none by
          simp [depositTargetPosition, show voted.validators.data = #[] by rfl],
      show ¬Fork.hegota ≤ .phase0 by decide,
      false_and, show ¬Fork.pq ≤ .phase0 by decide, ↓reduceIte, accepted funding]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : State, activateAtGenesis t 0 = .ok s ∧ s.slot = 0 ∧
      s.balances.data = #[32000000000] ∧
      s.validators.data[0]?.map (fun v => (v.pubkey, v.withdrawalCredentials, isActiveValidator v 0)) =
        some (key, credentials, true) := by
    let v := getValidatorFromDeposit Preset.minimal .phase0 funding.pubkey
      funding.withdrawalCredentials funding.amount
    let active := { v with activationEpoch := 0, activationEligibilityEpoch := 0 }
    have inside : 0 < t.validators.data.size := Nat.zero_lt_succ 0
    refine ⟨t.putValidator 0 inside active, ?_, rfl, rfl, ?_⟩
    · have read : getValidatorAt t 0 = .ok v := rfl
      have amount : getBalanceAt t 0 = .ok 32000000000 := rfl
      rw [activateAtGenesis, read, amount]
      rfl
    · unfold BeaconState.putValidator
      rfl
  obtain ⟨ha, facts⟩ := hs
  obtain ⟨final, hf⟩ := hashTreeRoot_total (sized_of_countsBounded (by decide) s.validators)
  refine ⟨{ s with genesisValidatorsRoot := final }, ?_, facts⟩
  refine ⟨Vector.replicate 32 0, 0, #[d], rfl, ?_⟩
  simp only [initializeBeaconStateFromEth1, bind_ok_iff, ensure_ok_iff, liftSsz_ok, pure,
    Except.pure, Except.ok.injEq]
  refine ⟨config.GENESIS_DELAY, rfl, (), by change 1 < 2 ^ 64; decide, body, hb, t, ?_, s, ?_, final, hf, rfl⟩
  · simp only [Array.map_singleton, List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons,
      List.foldlM_nil, bind_ok_iff]
    exact ⟨t, ht, rfl⟩
  · change (activateAtGenesis t 0 >>= fun a => pure a) = .ok s
    rw [ha]
    rfl

/-- Every minimal Phase 0 genesis admits the seven slots before the epoch transition. -/
theorem first_slots (cfg : Config) (checks : SignatureChecks) (g : State) (zero : g.slot = 0)
    (n : Nat) (early : n < Preset.minimal.SLOTS_PER_EPOCH.toNat) :
    ∃ s : State, Nonempty (Run cfg checks ⟨.phase0, g⟩ ⟨.phase0, s⟩) ∧
      s.slot.toNat = n ∧ s.balances = g.balances ∧ s.validators = g.validators := by
  induction n with
  | zero => exact ⟨g, ⟨.nil⟩, by rw [zero]; rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, ⟨run⟩, slot, balances, validators⟩ := ih (Nat.lt_of_succ_lt early)
    have inside : (t.slot.toNat + 1) % Preset.minimal.SLOTS_PER_EPOCH.toNat ≠ 0 := by
      rw [slot, Nat.mod_eq_of_lt early]
      exact Nat.succ_ne_zero _
    obtain ⟨s, ok⟩ := advanceSlot_exists_ok (config := cfg) (checks := checks)
      (state := t) (by rw [slot]; exact Nat.lt_trans early (by decide))
      (t.sized_of_lt (by decide)) (fun bad => (inside bad).elim)
    have notFirst : s.slot % Preset.minimal.SLOTS_PER_EPOCH ≠ 0 := by
      intro eq
      apply inside
      rw [← advanceSlot_slot ok, ← UInt64.toNat_mod, eq]
      rfl
    have step : advanceSlotAcross cfg checks ⟨.phase0, t⟩ = .ok ⟨.phase0, s⟩ :=
      bind_ok_iff.mpr ⟨s, ok, processUpgrades_of_not_due (upgradeDue_of_not_first notFirst)⟩
    refine ⟨s, ⟨.snoc run (.slot step)⟩, by rw [advanceSlot_slot ok, slot], ?_⟩
    obtain ⟨next, cached, epoched, _, hc, he, rfl⟩ := advanceSlot_ok ok
    rw [epochIfLast_of_inside (next := next) notFirst, Except.ok.injEq] at he
    subst epoched
    obtain ⟨writes, rfl⟩ := processSlot_ok hc
    exact ⟨balances, validators⟩

/-- A funded run to the last slot before the first scheduled upgrades. -/
theorem reachable : ∃ g s : State, Genesis config .acceptAll ⟨.phase0, g⟩ ∧
    Nonempty (Run config .acceptAll ⟨.phase0, g⟩ ⟨.phase0, s⟩) ∧
    g.slot = 0 ∧ s.slot = 7 ∧ s.balances.data = #[32000000000] ∧
    s.validators.data[0]?.map (fun v => (v.pubkey, v.withdrawalCredentials, isActiveValidator v 0)) =
      some (key, credentials, true) := by
  obtain ⟨g, genesis, zero, balances, active⟩ := funded key credentials
  obtain ⟨s, run, slot, bs, vs⟩ := first_slots config .acceptAll g zero 7 (by decide)
  exact ⟨g, s, genesis, run, zero, UInt64.toNat_inj.mp slot, bs ▸ balances, vs ▸ active⟩

#print axioms reachable

end EthLib.Consensus.FundedPrefix
