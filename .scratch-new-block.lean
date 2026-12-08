/-- The root of a node of a block is the root of that block. -/
private theorem root_of_mem_blockNodes {root : Root} {node : ForkChoiceNode}
    (mem : node ∈ blockNodes store root) : node.root = root := by
  unfold blockNodes at mem
  split at mem
  · split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      rcases mem with rfl | rfl | rfl <;> rfl
  · rw [List.mem_singleton.mp mem]

/-- No node of the tree is listed twice. -/
theorem treeNodes_nodup : (treeNodes store).Nodup := by
  unfold treeNodes
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun root _ => ?_, store.blocks.nodup_keys.imp fun ne x xMem y yMem same => ne ?_⟩
  · unfold blockNodes
    split
    · split <;> simp
    · simp
  · rw [← root_of_mem_blockNodes xMem, ← root_of_mem_blockNodes yMem, same]

/-- The chain heads are the shown leaves, in order, by root and by the status the API names. -/
private theorem chainHeads_leaves {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) :
    ∃ leaves, viewLeaves store config = .ok leaves ∧
      heads.map (fun head => (head.root, head.payloadStatus)) =
        leaves.map fun leaf => (leaf.root, viewStatus store config leaf) := by
  unfold chainHeads at listed
  rw [bind_ok_iff] at listed
  obtain ⟨leaves, leavesOk, listed⟩ := listed
  refine ⟨leaves, leavesOk, map_of_mapM_ok (fun leaf head step => ?_) listed⟩
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, -, _, -, rfl⟩ := step
  rfl

/-- When some leaf below the justified block is viable, the head is a chain head.

The store must be before Gloas, or the head block from Gloas, or a block that no block builds on.

Otherwise the head can be the empty node of a block before Gloas that a block builds on full. -/
theorem chainHeads_head {head : ForkChoiceNode} {heads : List ChainHead}
    (found : store.getHead config = .ok head)
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The shown tree has a leaf for the head's block.
    (shape : fork < .glamsterdam ∨ isGloasBlock store config head.root = true ∨
      ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
        block.parentRoot ≠ head.root)
    (listed : chainHeads config store optimistic = .ok heads) :
    ∃ chainHead ∈ heads, chainHead.root = head.root ∧
      chainHead.payloadStatus = viewStatus store config head := by
  obtain ⟨nodes, children, tree, childrenOk, leaf⟩ := Store.getHead_leaf found
  have nonempty : nodes ≠ [] := fun nil => viable (nil ▸ tree)
  -- The head is one of the viable nodes.
  have headIn : head ∈ nodes := by
    unfold Store.getHead at found
    simp only [tree, bind, Except.bind] at found
    split at found
    · rename_i empty
      exact absurd (List.isEmpty_iff.mp empty.2) nonempty
    · rcases Store.getHeadFrom_mem found with rfl | mem
      · exact Store.filterNodeTree_self tree nonempty
      · exact mem
  -- A viable node with children has a viable child, so the head has no child.
  have noChildren : children = [] := Classical.byContradiction fun some => by
    obtain ⟨c, cMem, cIn⟩ := Store.filterNodeTree_child tree head headIn childrenOk some
    exact leaf c cMem cIn
  subst noChildren
  have startTree : isTreeNode store ⟨store.justifiedCheckpoint.root, .pending⟩ = true := by
    obtain ⟨block, blockFound⟩ := Store.filterNodeTree_known tree
    exact isTreeNode_of_known blockFound (by simp)
  have headTree := filterNodeTree_tree tree startTree head headIn
  -- A shown node of the head's block, named as the head, is a leaf of the shown tree.
  have shownLeaf : ∃ node, node.root = head.root ∧
      viewStatus store config node = viewStatus store config head ∧
      isTreeNode store node = true ∧
      isViewNode store config node = true ∧ isViewLeaf store config node = .ok true := by
    by_cases gloasBlock : isGloasBlock store config head.root = true
    · exact ⟨head, rfl, rfl, headTree, by simp [isViewNode, gloasBlock],
        by simp [isViewLeaf, gloasBlock, childrenOk, bind, Except.bind, pure, Except.pure]⟩
    have notGloas : isGloasBlock store config head.root = false := by simpa using gloasBlock
    -- No block builds on the head's block.
    have none : (store.blocks.toList.any fun (_, block) => block.parentRoot = head.root) =
        false := by
      rw [List.any_eq_false]
      rintro ⟨root, block⟩ mem builds
      have found : store.blocks[root]? = some block :=
        Std.TreeMap.getElem?_eq_some_iff_exists_compare_eq_eq_and_mem_toList.mpr
          ⟨root, Std.ReflCmp.compare_self, mem⟩
      rcases shape with before | gloas | free
      -- Before Gloas, a block that builds on the head would give it a child.
      · have child := (Store.mem_getNodeChildren before childrenOk (child := ⟨root, .pending⟩)).mpr
          ⟨rfl, block, found, by simpa using builds⟩
        cases child
      · exact absurd gloas gloasBlock
      · exact free root block found (by simpa using builds)
    obtain ⟨block, blockFound⟩ := known_of_isTreeNode headTree
    exact ⟨⟨head.root, .pending⟩, rfl, by simp [viewStatus, notGloas],
      isTreeNode_of_known blockFound (by simp),
      by simp [isViewNode], by simp [isViewLeaf, notGloas, none, pure, Except.pure]⟩
  obtain ⟨node, sameRoot, sameStatus, nodeTree, nodeShown, nodeLeaf⟩ := shownLeaf
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  have headLeaf : node ∈ leaves :=
    mem_filterM_ok_of_test leavesOk (mem_viewNodes.mpr ⟨nodeTree, nodeShown⟩) nodeLeaf
  have pairIn : (head.root, viewStatus store config head) ∈
      heads.map fun chainHead => (chainHead.root, chainHead.payloadStatus) := by
    rw [pairs, ← sameRoot, ← sameStatus]
    exact List.mem_map_of_mem headLeaf
  obtain ⟨chainHead, chainHeadMem, same⟩ := List.mem_map.mp pairIn
  simp only [Prod.mk.injEq] at same
  exact ⟨chainHead, chainHeadMem, same.1, same.2⟩

/-- A root and a status are a chain head exactly when a shown node with them is a shown leaf. -/
theorem mem_chainHeads_iff {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) (root : Root)
    (status : PayloadStatus) :
    (root, status) ∈ heads.map (fun head => (head.root, head.payloadStatus)) ↔
      ∃ node ∈ viewNodes store config, node.root = root ∧
        viewStatus store config node = status ∧ isViewLeaf store config node = .ok true := by
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  rw [pairs, List.mem_map]
  constructor
  · rintro ⟨node, mem, same⟩
    simp only [Prod.mk.injEq] at same
    exact ⟨node, mem_of_filterM_ok leavesOk mem, same.1, same.2,
      passes_of_mem_filterM_ok leavesOk mem⟩
  · rintro ⟨node, mem, rfl, rfl, leaf⟩
    exact ⟨node, mem_filterM_ok_of_test leavesOk mem leaf, rfl⟩

/-- A block before Gloas that another block builds on is no chain head, in a store of any fork. -/
theorem chainHeads_preGloas_parent {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {root childRoot : Root}
    {block child : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (early : blockFork config block < .glamsterdam)
    (builds : store.blocks[childRoot]? = some child) (parent : child.parentRoot = root) :
    root ∉ heads.map (·.root) := by
  intro mem
  obtain ⟨chainHead, chainHeadMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨node, -, rootEq, -, leaf⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem chainHeadMem)
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  have notGloas : isGloasBlock store config node.root = false := by
    simp [isGloasBlock, rootEq, found, below]
  -- The child block is in the store, so the single node of the block has a child.
  have some : (store.blocks.toList.any fun (_, block) => block.parentRoot = node.root) = true :=
    List.any_eq_true.mpr ⟨(childRoot, child),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr builds, by simp [parent, rootEq]⟩
  simp [isViewLeaf, notGloas, some, pure, Except.pure] at leaf

/-- Each root and status are a chain head at most once. -/
theorem chainHeads_nodup {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) :
    (heads.map fun head => (head.root, head.payloadStatus)).Nodup := by
  obtain ⟨leaves, leavesOk, pairs⟩ := chainHeads_leaves listed
  rw [pairs]
  have sub : leaves.Sublist (treeNodes store) :=
    (sublist_of_filterM_ok leavesOk).trans List.filter_sublist
  refine (sub.nodup treeNodes_nodup).map_on fun x xMem y yMem same => ?_
  obtain ⟨xRoot, xStatus⟩ := x
  obtain ⟨yRoot, yStatus⟩ := y
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, status⟩ := same
  have xShown := (mem_viewNodes.mp (mem_of_filterM_ok leavesOk xMem)).2
  have yShown := (mem_viewNodes.mp (mem_of_filterM_ok leavesOk yMem)).2
  -- A block from Gloas names each node by its own status; a block before Gloas shows one node.
  by_cases gloasBlock : isGloasBlock store config xRoot = true
  · simp only [viewStatus, gloasBlock, ↓reduceIte] at status
    rw [status]
  · simp only [isViewNode, gloasBlock, Bool.false_or, beq_iff_eq] at xShown yShown
    simp only at xShown yShown
    rw [xShown, yShown]

/-- A chain head whose block is before Gloas is full, in a store of any fork. -/
theorem chainHeads_preGloas_full {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {chainHead : ChainHead}
    (mem : chainHead ∈ heads) {block : BeaconBlock preset fork}
    (found : store.blocks[chainHead.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    chainHead.payloadStatus = .full := by
  obtain ⟨node, -, rootEq, statusEq, -⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem (f := fun head : ChainHead =>
      (head.root, head.payloadStatus)) mem)
  have below : ¬ .glamsterdam ≤ blockFork config block := Nat.not_le.mpr early
  rw [← statusEq]
  simp [viewStatus, isGloasBlock, rootEq, found, below]

/-- No chain head is pending: it is the empty or the full node of its block. -/
theorem chainHeads_ne_pending {heads : List ChainHead}
    (listed : chainHeads config store optimistic = .ok heads) {chainHead : ChainHead}
    (mem : chainHead ∈ heads) : chainHead.payloadStatus ≠ .pending := by
  obtain ⟨node, -, -, statusEq, leaf⟩ :=
    (mem_chainHeads_iff listed _ _).mp (List.mem_map_of_mem (f := fun head : ChainHead =>
      (head.root, head.payloadStatus)) mem)
  rw [← statusEq]
  intro pending
  by_cases gloasBlock : isGloasBlock store config node.root = true
  · have gloas : .glamsterdam ≤ fork := by
      simp only [isGloasBlock, Bool.and_eq_true, decide_eq_true_eq] at gloasBlock
      exact gloasBlock.1
    simp only [viewStatus, gloasBlock, ↓reduceIte] at pending
    -- From Gloas a pending node always has its empty node as a child.
    simp [isViewLeaf, gloasBlock, Store.getNodeChildren_of_pending gloas pending, bind,
      Except.bind, pure, Except.pure] at leaf
  · simp [viewStatus, gloasBlock] at pending

