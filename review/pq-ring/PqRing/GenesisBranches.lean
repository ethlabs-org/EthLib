import EthLib.Consensus.Proofs.DepositTree
import EthLib.Base.Proofs.MapM

/-!
# Merkle branches for a batch of genesis deposits

Genesis verifies deposit `i` against the root of the first `i + 1` entries.
Each branch therefore comes from its own tree, not the final tree of the batch.
-/

namespace EthLib.Consensus.FundedPrefix

open Base Serialization.Ssz SszType DepositMerkleTree

private theorem walk_exists (i h : Nat) (xs : List Root) (inside : i % 2 ^ h < xs.length) :
    ∃ leaf p, (create xs h).generateProof i h = some (leaf, p) := by
  induction h generalizing xs with
  | zero => exact ⟨_, _, rfl⟩
  | succ h ih =>
    have nonempty : xs ≠ [] := by rintro rfl; simp at inside
    rw [create_succ_of_ne_nil nonempty]
    have split : i % 2 ^ (h + 1) = i % 2 ^ h + 2 ^ h * (i / 2 ^ h % 2) := by
      simpa using Nat.mod_pow_succ (x := i) (b := 2) (k := h)
    have lt := Nat.mod_lt i (Nat.two_pow_pos h)
    cases bit : i.testBit h
    · obtain ⟨leaf, p, found⟩ := ih (xs.take (min (2 ^ h) xs.length)) (by
        rw [List.length_take]; omega)
      simp [generateProof, bit, found]
    · have one : i / 2 ^ h % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using bit
      rw [one, Nat.mul_one] at split
      obtain ⟨leaf, p, found⟩ := ih (xs.drop (min (2 ^ h) xs.length)) (by
        rw [List.length_drop]; omega)
      simp [generateProof, bit, found]

abbrev Branch := Vector Root (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)

def Valid (data : Array DepositData) (i : Nat) (d : Deposit) : Prop :=
  ∃ root leaf, depositRootOf data (i + 1) = .ok root ∧ hashTreeRoot d.data = .ok leaf ∧
    isValidMerkleBranch leaf d.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1) i root = true

private theorem valid_at (data : Array DepositData) (bound : data.size < DEPOSIT_CONTRACT_LIMIT)
    (i : Fin data.size) : ∃ p : Branch, Valid data i.val ⟨p, data[i]⟩ := by
  let first := data.extract 0 (i.val + 1)
  have size : first.size = i.val + 1 := by simp [first, Nat.min_eq_left i.isLt]
  have fits : first.size < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat :=
    size ▸ Nat.lt_of_le_of_lt i.isLt bound
  obtain ⟨leaves, rooted⟩ := mapM_exists_ok (f := hashTreeRoot)
    (xs := first.toList) (fun d _ => hashTreeRoot_total (AlwaysSized.sized d))
  have len : leaves.length = first.size := by simpa using mapM_ok_length rooted
  have below : i.val < leaves.length := by omega
  have limit : leaves.length < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat := len ▸ fits
  let tree : DepositTree := ⟨create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat, leaves.length, none⟩
  have pushed : DepositTree.new.pushLeaves leaves = .ok tree :=
    DepositTree.pushLeaves_new _ (by omega)
  obtain ⟨root, read, hashed⟩ := DepositTree.hashTreeRoot_eq_getRoot_pushLeaves first
    (Nat.le_of_lt fits) leaves rooted pushed
  have mod := Nat.mod_eq_of_lt (Nat.lt_trans below limit)
  obtain ⟨leaf, p, walked⟩ := walk_exists i.val DEPOSIT_CONTRACT_TREE_DEPTH.toNat leaves
    (by rw [mod]; exact below)
  obtain ⟨word, made, _⟩ := countWord_of_lt (Nat.lt_trans limit (by decide))
  have proof : tree.getProof i.val = .ok (leaf, p.push word) := by
    simp [tree, DepositTree.getProof, Nat.not_le.mpr limit, Nat.not_le.mpr below,
      made, walked, bind, Except.bind, pure, Except.pure]
  obtain ⟨r, hr, valid⟩ := DepositTree.isValidMerkleBranch_getProof proof
  rw [read, Except.ok.injEq] at hr
  subst r
  refine ⟨p.push word, root, leaf, ?_, ?_, valid⟩
  · unfold depositRootOf
    rw [dite_eq_left (show first.size ≤ DEPOSIT_CONTRACT_LIMIT from Nat.le_of_lt fits)]
    exact congrArg liftSsz hashed
  · have found := (holds_create leaves _ (Nat.le_of_lt limit)).getElem?_generateProof walked
      (by rw [mod]; exact below)
    rw [mod, List.getElem?_eq_getElem below, Option.some.injEq] at found
    have value := mapM_ok_getElem rooted i.val (by simpa using (show i.val < first.size by omega))
    simpa [first, found] using value

/-- Supply a proof for each entry, without changing the order or the deposit data. -/
theorem batch (data : Array DepositData) (bound : data.size < DEPOSIT_CONTRACT_LIMIT) :
    ∃ ds : Array Deposit, ds.map (·.data) = data ∧ ∀ i : Fin ds.size, Valid data i.val ds[i] := by
  let proof := fun i => Classical.choose (valid_at data bound i)
  refine ⟨Array.ofFn fun i : Fin data.size => ⟨proof i, data[i]⟩, ?_, ?_⟩
  · ext i h k <;> simp
  · intro i
    simpa using Classical.choose_spec (valid_at data bound ⟨i.val, by simpa using i.isLt⟩)

#print axioms batch

end EthLib.Consensus.FundedPrefix
