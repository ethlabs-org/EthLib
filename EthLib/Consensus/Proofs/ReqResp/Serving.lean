module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.ReqResp.Validity
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.ReqResp.Serving
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeWhile

/-!
# `Consensus.Proofs.ReqResp.Serving`

A node never serves a block below its earliest available slot.

When its blocks are in increasing order of slot, it serves those of the range, up to the limit.

When they also form a chain, its answer is a valid response.

A request from the slot that its status gives never gets ResourceUnavailable.

A backfill forms a chain in increasing order of slot up to the anchor block.

Each of its blocks but the genesis block carries the signature of its proposer.

A backfill in batches fails at the first rejected batch, else it goes on below that batch.

Blocks added below the earliest available slot leave the answers from that slot unchanged.

The payload envelopes that it serves for a range are a valid response too.

The requester check cannot tell whether the last of them belongs to the chain of the node.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib.Consensus EthLib.Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## Adjacent pairs of a part of a list -/

/-- The check of adjacent pairs passes on the served part of a list where it passes.

That part is a prefix of a suffix of the list. -/
private theorem isChain_served {α : Type} {r : α → α → Bool} {items : List α}
    {skip keep : α → Bool} {count : Nat} (adjacent : isChain r items = true) :
    isChain r (((items.dropWhile skip).takeWhile keep).take count) = true :=
  isChain_eq_true.mpr ((isChain_eq_true.mp adjacent).infix
    ((List.take_prefix _ _).isInfix.trans
      ((List.takeWhile_prefix _).isInfix.trans (List.dropWhile_suffix _).isInfix)))

/-! ## Serving blocks by range -/

/-- A node answers ResourceUnavailable exactly when the range starts below its earliest slot. -/
theorem serveBlocksByRange_eq_resourceUnavailable_iff {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} :
    serveBlocksByRange config fork history request = .resourceUnavailable ↔
      request.startSlot < history.earliestAvailableSlot := by
  unfold serveBlocksByRange
  split <;> simp_all

/-- Each block that a node serves lies in the requested slots. -/
theorem containsSlot_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (served : serveBlocksByRange config fork history request = .blocks blocks)
    {block : ResponseBlock} (mem : block ∈ blocks) : request.containsSlot block.slot = true := by
  unfold serveBlocksByRange at served
  split at served
  · cases served
  simp only [BlocksByRangeAnswer.blocks.injEq] at served
  subst served
  have inRange := List.mem_takeWhile_imp (List.mem_of_mem_take mem)
  exact inRange

/-- A node never serves a block below its earliest available slot. -/
theorem le_slot_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (served : serveBlocksByRange config fork history request = .blocks blocks)
    {block : ResponseBlock} (mem : block ∈ blocks) :
    history.earliestAvailableSlot ≤ block.slot := by
  have inRange := containsSlot_of_serveBlocksByRange served mem
  have notBelow : ¬ request.startSlot < history.earliestAvailableSlot := by
    intro below
    rw [← serveBlocksByRange_eq_resourceUnavailable_iff (config := config) (fork := fork)] at below
    rw [below] at served
    cases served
  simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange] at inRange
  exact UInt64.le_trans (UInt64.not_lt.mp notBelow)
    (UInt64.le_iff_toNat_le.mpr (of_decide_eq_true inRange).1)

/-- On blocks in increasing order of slot, those from a slot on are those at or after it. -/
private theorem dropWhile_eq_filter {start : Slot} :
    ∀ {blocks : List ResponseBlock}, blocks.Pairwise (fun a b => a.slot < b.slot) →
      blocks.dropWhile (fun block => decide (block.slot < start)) =
        blocks.filter (fun block => decide (start ≤ block.slot))
  | [], _ => rfl
  | a :: rest, ordered => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases below : a.slot < start
    · rw [List.dropWhile_cons_of_pos (by simpa using below), dropWhile_eq_filter ordered,
        List.filter_cons_of_neg (by simpa using UInt64.not_le.mpr below)]
    · have atOrAfter : start ≤ a.slot := UInt64.not_lt.mp below
      rw [List.dropWhile_cons_of_neg (by simpa using below),
        List.filter_cons_of_pos (by simpa using atOrAfter)]
      congr 1
      exact (List.filter_eq_self.mpr fun b mem =>
        by simpa using UInt64.le_trans atOrAfter (UInt64.le_of_lt (later b mem))).symm

/-- On blocks at or after the start slot, in increasing order, the range is a prefix of them. -/
private theorem takeWhile_eq_filter {request : BeaconBlocksByRangeRequest} :
    ∀ {blocks : List ResponseBlock}, blocks.Pairwise (fun a b => a.slot < b.slot) →
      (∀ block ∈ blocks, request.startSlot ≤ block.slot) →
      blocks.takeWhile (fun block => request.containsSlot block.slot) =
        blocks.filter (fun block => request.containsSlot block.slot)
  | [], _, _ => rfl
  | a :: rest, ordered, after => by
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    by_cases inRange : request.containsSlot a.slot = true
    · have rest := takeWhile_eq_filter ordered fun b mem => after b (List.mem_cons_of_mem _ mem)
      simp only [List.takeWhile_cons, List.filter_cons, inRange, ↓reduceIte, rest]
    · simp only [List.takeWhile_cons, List.filter_cons, inRange, Bool.false_eq_true, ↓reduceIte]
      -- The block `a` is past the range, and the blocks after it are at higher slots.
      refine (List.filter_eq_nil_iff.mpr fun b mem contained => ?_).symm
      have higher := UInt64.lt_iff_toNat_lt.mp (later b mem)
      have atOrAfter := UInt64.le_iff_toNat_le.mp (after a List.mem_cons_self)
      simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange] at inRange contained
      have bIn := of_decide_eq_true contained
      have aOut : ¬ (request.startSlot.toNat ≤ a.slot.toNat ∧
          a.slot.toNat < request.startSlot.toNat + request.count.toNat) :=
        fun h => inRange (decide_eq_true h)
      omega

/-- A node whose blocks are in increasing order of slot serves the first blocks of the range.

It serves the blocks that it holds in the range, in order, up to the count and the request limit.

So it serves at least the first block of the range that it holds, when both limits are positive. -/
theorem serveBlocksByRange_eq_filter {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    serveBlocksByRange config fork history request =
      .blocks ((history.blocks.filter (fun block => request.containsSlot block.slot)).take
        (min request.count.toNat (config.maxRequestBlocks fork).toNat)) := by
  have ordered := Validity.pairwise_of_slotsAscending ascending
  have below : ¬ request.startSlot < history.earliestAvailableSlot := UInt64.not_lt.mpr notBelow
  simp only [serveBlocksByRange, below, ↓reduceIte, dropWhile_eq_filter ordered]
  congr 2
  rw [takeWhile_eq_filter (ordered.filter _) (fun b mem => by
    simpa using (List.mem_filter.mp mem).2), List.filter_filter]
  congr 1
  funext block
  simp only [BeaconBlocksByRangeRequest.containsSlot, InCountRange]
  by_cases contained : request.startSlot.toNat ≤ block.slot.toNat ∧
      block.slot.toNat < request.startSlot.toNat + request.count.toNat
  · simp [contained, UInt64.le_iff_toNat_le]
  · simp [contained]

/-- A node whose blocks are in increasing order of slot serves first the first block of the range.

That block is the first one that it holds in the range, and both limits are positive. -/
theorem head?_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot)
    (positive : 0 < min request.count.toNat (config.maxRequestBlocks fork).toNat) :
    ∃ blocks, serveBlocksByRange config fork history request = .blocks blocks ∧
      blocks.head? = (history.blocks.filter (fun block => request.containsSlot block.slot)).head? :=
  ⟨_, serveBlocksByRange_eq_filter ascending notBelow, by
    rw [List.head?_take, ite_eq_right (Nat.pos_iff_ne_zero.mp positive)]⟩

/-- Splitting a strictly increasing list at a cut keeps its order. -/
private theorem filter_lt_append_filter_ge {α : Type} (key : α → Nat) (cut : Nat) (xs : List α)
    (sorted : xs.Pairwise fun a b => key a < key b) :
    xs.filter (key · < cut) ++ xs.filter (cut ≤ key ·) = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨ltTail, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases first : key head < cut
    · rw [List.filter_cons_of_pos (by simpa using first),
        List.filter_cons_of_neg (by simpa using first), List.cons_append, ih tailSorted]
    · -- Every later element is above the head, so it is past the cut too.
      have past : ∀ b ∈ tail, cut ≤ key b := fun b mem =>
        Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.not_lt.mp first) (ltTail b mem))
      rw [List.filter_cons_of_neg (by simpa using first),
        List.filter_cons_of_pos (by simpa using first),
        List.filter_eq_nil_iff.mpr fun b mem => by simpa using past b mem,
        List.filter_eq_self.mpr fun b mem => decide_eq_true (past b mem)]
      rfl

/-- A strictly increasing list in a half-open interval of naturals has at most its width. -/
private theorem length_le_sub_of_pairwise_lt {α : Type} (key : α → Nat) (xs : List α)
    (lo hi : Nat) (sorted : xs.Pairwise fun a b => key a < key b)
    (within : ∀ x ∈ xs, lo ≤ key x ∧ key x < hi) :
    xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    obtain ⟨ltTail, tailSorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨atLeast, below⟩ := within head List.mem_cons_self
    have bound := ih (key head + 1) tailSorted (fun elem mem =>
      ⟨ltTail elem mem, (within elem (List.mem_cons_of_mem _ mem)).2⟩)
    rw [List.length_cons]
    omega

/-- Cutting two lists to a length, joining them and cutting again cuts their join. -/
private theorem take_append_take_take {α : Type} (cap : Nat) (a b : List α) :
    (a.take cap ++ b.take cap).take cap = (a ++ b).take cap := by
  rw [List.take_append, List.take_append, List.take_take, List.take_take]
  by_cases short : a.length ≤ cap
  · rw [List.length_take, Nat.min_eq_right short, List.take_of_length_le short, Nat.min_comm,
      Nat.min_eq_left (Nat.sub_le _ _), Nat.min_self, List.take_of_length_le short]
  · have long : cap ≤ a.length := by omega
    rw [List.length_take, Nat.min_eq_left long, Nat.sub_self, Nat.min_self, Nat.zero_min,
      Nat.sub_eq_zero_of_le long]

/-- In a slot-ordered history, a range holds at most as many blocks as its slot count. -/
private theorem length_filter_containsSlot_le {history : BlockHistory}
    {request : BeaconBlocksByRangeRequest}
    (ascending : ResponseBlock.slotsAscending history.blocks = true) :
    (history.blocks.filter (fun block => request.containsSlot block.slot)).length ≤
      request.count.toNat := by
  have order := Validity.pairwise_of_slotsAscending ascending
  have within : ∀ block ∈ history.blocks.filter (fun block => request.containsSlot block.slot),
      request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat := by
    intro block mem
    have yes := (List.mem_filter.mp mem).2
    change decide (InCountRange request.startSlot request.count block.slot) = true at yes
    exact of_decide_eq_true yes
  have bound := length_le_sub_of_pairwise_lt (fun block : ResponseBlock => block.slot.toNat) _
    request.startSlot.toNat (request.startSlot.toNat + request.count.toNat)
    ((order.filter _).imp fun h => UInt64.lt_iff_toNat_lt.mp h) within
  omega

/-- A node whose blocks are in increasing order of slot serves the range up to the request limit.

The count never trims the answer, since a range holds at most one block per slot. -/
theorem serveBlocksByRange_eq_filter_take_maxRequestBlocks {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    -- The node serves the held blocks of the range, cut only to the request limit of the fork.
    serveBlocksByRange config fork history request =
      .blocks ((history.blocks.filter (fun block => request.containsSlot block.slot)).take
        (config.maxRequestBlocks fork).toNat) := by
  rw [serveBlocksByRange_eq_filter ascending notBelow, Nat.min_comm, ← List.take_take,
    List.take_of_length_le (length_filter_containsSlot_le ascending)]

/-- A range request within the request limit returns every held block in the range. -/
theorem serveBlocksByRange_eq_filter_of_le_maxRequestBlocks {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot)
    -- The requested slot count does not exceed the request limit of the fork.
    (belowCap : request.count.toNat ≤ (config.maxRequestBlocks fork).toNat) :
    -- The node serves every held block in the range, in slot order.
    serveBlocksByRange config fork history request =
      .blocks (history.blocks.filter (fun block => request.containsSlot block.slot)) := by
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending notBelow,
    List.take_of_length_le (Nat.le_trans (length_filter_containsSlot_le ascending) belowCap)]

/-- Splitting a slot-ordered range into two adjacent ranges splits its held blocks. -/
private theorem filter_containsSlot_append {history : BlockHistory}
    {whole left right : BeaconBlocksByRangeRequest}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The left range starts where the combined range starts.
    (start : left.startSlot = whole.startSlot)
    -- The right range starts right after the left range.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat) :
    -- The held blocks of the two ranges, joined, are those of the combined range.
    history.blocks.filter (fun block => left.containsSlot block.slot) ++
      history.blocks.filter (fun block => right.containsSlot block.slot) =
        history.blocks.filter (fun block => whole.containsSlot block.slot) := by
  have startNat := congrArg UInt64.toNat start
  let full := history.blocks.filter (fun block => whole.containsSlot block.slot)
  have order := (Validity.pairwise_of_slotsAscending ascending).filter
    (fun block => whole.containsSlot block.slot)
  have parts := filter_lt_append_filter_ge (fun block : ResponseBlock => block.slot.toNat)
    right.startSlot.toNat full (order.imp fun h => UInt64.lt_iff_toNat_lt.mp h)
  have leftFilter : full.filter (fun block => block.slot.toNat < right.startSlot.toNat) =
      history.blocks.filter (fun block => left.containsSlot block.slot) := by
    dsimp [full]
    rw [List.filter_filter]
    congr 1
    funext block
    change (decide (block.slot.toNat < right.startSlot.toNat) &&
      decide (InCountRange whole.startSlot whole.count block.slot)) =
        decide (InCountRange left.startSlot left.count block.slot)
    rw [← Bool.decide_and, decide_eq_decide]
    unfold InCountRange
    omega
  have rightFilter : full.filter (fun block => right.startSlot.toNat ≤ block.slot.toNat) =
      history.blocks.filter (fun block => right.containsSlot block.slot) := by
    dsimp [full]
    rw [List.filter_filter]
    congr 1
    funext block
    change (decide (right.startSlot.toNat ≤ block.slot.toNat) &&
      decide (InCountRange whole.startSlot whole.count block.slot)) =
        decide (InCountRange right.startSlot right.count block.slot)
    rw [← Bool.decide_and, decide_eq_decide]
    unfold InCountRange
    omega
  rwa [leftFilter, rightFilter] at parts

/-- Two adjacent range requests, joined and cut to the request limit, answer the combined range. -/
theorem serveBlocksByRange_partition {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {whole left right : BeaconBlocksByRangeRequest}
    {leftBlocks rightBlocks : List ResponseBlock}
    -- The blocks of the history are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    -- The left request starts where the combined request starts.
    (start : left.startSlot = whole.startSlot)
    -- The right request starts right after the left request.
    (boundary : right.startSlot.toNat = left.startSlot.toNat + left.count.toNat)
    -- The combined count is the sum of the two counts.
    (count : whole.count.toNat = left.count.toNat + right.count.toNat)
    -- The node serves the left request.
    (leftServed : serveBlocksByRange config fork history left = .blocks leftBlocks)
    -- The node serves the right request.
    (rightServed : serveBlocksByRange config fork history right = .blocks rightBlocks) :
    -- The combined request returns the two answers joined, cut to the request limit.
    serveBlocksByRange config fork history whole =
      .blocks ((leftBlocks ++ rightBlocks).take (config.maxRequestBlocks fork).toNat) := by
  -- A served left request starts at or after the earliest available slot.
  have leftAt : history.earliestAvailableSlot ≤ left.startSlot := by
    refine UInt64.not_lt.mp fun below => ?_
    rw [← serveBlocksByRange_eq_resourceUnavailable_iff (config := config) (fork := fork)] at below
    rw [below] at leftServed
    cases leftServed
  have notBelow : history.earliestAvailableSlot ≤ whole.startSlot := start ▸ leftAt
  have rightAt : history.earliestAvailableSlot ≤ right.startSlot := by
    rw [UInt64.le_iff_toNat_le] at leftAt ⊢
    omega
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending leftAt] at leftServed
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending rightAt] at rightServed
  cases leftServed
  cases rightServed
  rw [serveBlocksByRange_eq_filter_take_maxRequestBlocks ascending notBelow,
    take_append_take_take, filter_containsSlot_append ascending start boundary count]

/-- The answer of a node whose blocks form a chain in increasing order of slot is valid.

It is a valid response to the request for blocks by range, at the fork. -/
theorem isValidBlocksByRangeResponse_of_serveBlocksByRange {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {blocks : List ResponseBlock}
    (ascending : ResponseBlock.slotsAscending history.blocks = true)
    (linked : ResponseBlock.parentsLinked history.blocks = true)
    (served : serveBlocksByRange config fork history request = .blocks blocks) :
    isValidBlocksByRangeResponse config fork request blocks = true := by
  have inRange := fun block (mem : block ∈ blocks) => containsSlot_of_serveBlocksByRange served mem
  unfold serveBlocksByRange at served
  split at served
  · cases served
  simp only [BlocksByRangeAnswer.blocks.injEq] at served
  subst served
  simp only [isValidBlocksByRangeResponse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_take, Bool.or_eq_true]
  refine ⟨⟨⟨⟨by omega, by omega⟩, inRange⟩, ?_⟩, .inr ?_⟩
  · exact isChain_served ascending
  · exact isChain_served linked

/-- The first slot whose block a node must serve, in closed form.

It is the first slot of the epochs of block requests before the current epoch, from genesis.

When the first slot of the finalized epoch is lower, it is that slot. -/
theorem requiredEarliestSlot_toNat {config : Config} {fork : Base.Fork}
    {currentEpoch finalizedEpoch : Epoch} {required : Slot}
    (computed : requiredEarliestSlot (preset := preset) config fork currentEpoch finalizedEpoch =
      .ok required) :
    ∃ minEpochs, config.computeMinEpochsForBlockRequests fork = .ok minEpochs ∧
      required.toNat = min ((currentEpoch.toNat - minEpochs.toNat) * preset.SLOTS_PER_EPOCH.toNat)
        (finalizedEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  unfold requiredEarliestSlot at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨minEpochs, minOk, windowStart, windowOk, finalizedStart, finalizedOk, rfl⟩ := computed
  refine ⟨minEpochs, minOk, ?_⟩
  have window := (computeStartSlotAtEpoch_ok_iff.mp windowOk).2
  have finalized := (computeStartSlotAtEpoch_ok_iff.mp finalizedOk).2
  rw [Uint64.toNat_saturatingSub] at window
  split
  · rename_i le
    have := UInt64.le_iff_toNat_le.mp le
    omega
  · rename_i lt
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp lt)
    omega

/-! ## Backfill -/

/-- A backfilled block is the parent of the block above it, at a lower slot. -/
theorem backfillBlock_ok {blockFork : Base.Fork} {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expected : Root} {childSlot : Slot}
    {signed : SignedBeaconBlock preset blockFork} {block : ResponseBlock}
    -- The backfill accepts the block below a block with parent root `expected` at slot `childSlot`.
    (computed : backfillBlock config checks anchorState expected childSlot signed = .ok block) :
    -- The block `block` is what a check reads from the signed block.
    ResponseBlock.ofSigned signed = .ok block ∧
      -- Its root is the parent root `expected` of the block above.
      block.root = expected ∧
      -- Its slot is below the slot of the block above.
      block.slot < childSlot ∧
      -- Unless it is at the genesis slot, the proposer, domain and signing root are found.
      (block.slot ≠ GENESIS_SLOT → ∃ proposer domain signingRoot,
        -- The proposer is the validator of its index in the anchor state.
        getValidator anchorState signed.message.proposerIndex = .ok proposer ∧
        -- The domain is that of proposers at the fork version of the epoch of the block.
        computeDomain config DOMAIN_BEACON_PROPOSER
          (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
          anchorState.genesisValidatorsRoot = .ok domain ∧
        -- The signing root is that of the block under the domain.
        computeSigningRoot signed.message domain = .ok signingRoot ∧
        -- From Izar the block has a leanXMSS signature, and the anchor state is at Heze or later.
        if pq : .izar ≤ blockFork then ∃ heze : .hegota ≤ fork,
          -- It verifies under the XMSS key that the anchor state registers for the proposer index.
          checks.xmssVerify (getValidatorXmssPubkey anchorState heze signed.message.proposerIndex)
            (pqSigningMessage signingRoot) (signed.xmssSignature pq) = true
        else
          -- Before Izar the BLS signature verifies under the key of the proposer.
          --
          -- The anchor state is before Izar too, since the upgrade to Izar replaces the BLS keys.
          fork < .izar ∧ checks.verify proposer.pubkey (bytesOfVector signingRoot)
            (signed.signature (Nat.lt_of_not_le pq)) = true) := by
  unfold backfillBlock at computed
  cases rooted : ResponseBlock.ofSigned signed with
  | error e => simp [rooted, Except.mapError, bind, Except.bind] at computed
  | ok made =>
    simp only [rooted, Except.mapError, bind, Except.bind] at computed
    split at computed
    · rename_i same
      split at computed
      · rename_i lower
        split at computed
        · rename_i genesis
          simp only [pure, Except.pure, Except.ok.injEq] at computed
          subst computed
          exact ⟨rfl, same, lower, fun notGenesis => absurd genesis notGenesis⟩
        · rename_i notGenesis
          cases found : getValidator anchorState signed.message.proposerIndex with
          | error e => simp [found] at computed
          | ok proposer =>
            simp only [found] at computed
            cases domained : computeDomain config DOMAIN_BEACON_PROPOSER
                (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
                anchorState.genesisValidatorsRoot with
            | error e => simp [domained] at computed
            | ok domain =>
              simp only [domained] at computed
              cases signedRoot : computeSigningRoot signed.message domain with
              | error e => simp [signedRoot] at computed
              | ok signingRoot =>
                simp only [signedRoot] at computed
                -- The check accepted the signature of the scheme of the fork of the block.
                by_cases pq : .izar ≤ blockFork
                · by_cases heze : .hegota ≤ fork
                  · simp only [pq, heze, ↓reduceDIte, pure, Except.pure] at computed
                    split at computed
                    · rename_i valid
                      cases computed
                      refine ⟨rfl, same, lower, fun _ => ⟨proposer, domain, signingRoot, rfl,
                        rfl, signedRoot, ?_⟩⟩
                      simp only [pq, ↓reduceDIte]
                      exact ⟨heze, valid⟩
                    · simp [throw, throwThe, MonadExceptOf.throw] at computed
                  · simp [pq, heze, throw, throwThe, MonadExceptOf.throw] at computed
                · by_cases late : .izar ≤ fork
                  · simp [pq, late, throw, throwThe, MonadExceptOf.throw] at computed
                  · simp only [pq, late, ↓reduceDIte, ↓reduceIte, pure, Except.pure] at computed
                    split at computed
                    · rename_i valid
                      cases computed
                      refine ⟨rfl, same, lower, fun _ => ⟨proposer, domain, signingRoot, rfl,
                        rfl, signedRoot, ?_⟩⟩
                      simp only [pq, ↓reduceDIte]
                      exact ⟨Nat.lt_of_not_le late, valid⟩
                    · simp [throw, throwThe, MonadExceptOf.throw] at computed
      · simp [throw, throwThe, MonadExceptOf.throw] at computed
    · simp [throw, throwThe, MonadExceptOf.throw] at computed

/-- Before Izar, a backfilled block other than genesis carries a BLS signature of its proposer.

This is `backfillBlock_ok` with the fork of the block before Izar. -/
theorem backfillBlock_ok_of_lt_pq {blockFork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork} {expected : Root}
    {childSlot : Slot} {signed : SignedBeaconBlock preset blockFork} {block : ResponseBlock}
    -- The fork of the block is before Izar.
    (before : blockFork < .izar)
    -- The backfill check accepts the signed block and gives `block`.
    (computed : backfillBlock config checks anchorState expected childSlot signed = .ok block) :
    -- The result is what a response check reads from the signed block.
    ResponseBlock.ofSigned signed = .ok block ∧
      -- Its root is the expected root.
      block.root = expected ∧
      -- Its slot is below the slot of its child.
      block.slot < childSlot ∧
      -- Unless the block is at the genesis slot, a proposer, a domain and a signing root exist.
      (block.slot ≠ GENESIS_SLOT → ∃ proposer domain signingRoot,
        -- The proposer is the validator of the anchor state at the block's proposer index.
        getValidator anchorState signed.message.proposerIndex = .ok proposer ∧
        -- The domain is the proposer domain at the fork version of the block's epoch.
        computeDomain config DOMAIN_BEACON_PROPOSER
          (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
          anchorState.genesisValidatorsRoot = .ok domain ∧
        -- The signing root is that of the message under the domain.
        computeSigningRoot signed.message domain = .ok signingRoot ∧
        -- The anchor state is before Izar, so it still has the BLS key of the proposer.
        fork < .izar ∧
        -- The key of the proposer verifies the signature of the block over the signing root.
        checks.verify proposer.pubkey (bytesOfVector signingRoot)
          (signed.signature before) = true) := by
  obtain ⟨rooted, same, lower, signs⟩ := backfillBlock_ok computed
  refine ⟨rooted, same, lower, fun notGenesis => ?_⟩
  obtain ⟨proposer, domain, signingRoot, found, domained, rootOk, valid⟩ := signs notGenesis
  refine ⟨proposer, domain, signingRoot, found, domained, rootOk, ?_⟩
  split at valid
  · exact absurd ‹_› (Nat.not_le_of_lt before)
  · exact valid

/-- **R15: below an Izar anchor, no block from before Izar is backfilled, but for genesis.**

An honest block and a forged one get the same answer, since the state has no BLS key. -/
theorem backfillBlock_before_izar_genesis {blockFork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork} {expected : Root}
    {childSlot : Slot} {signed : SignedBeaconBlock preset blockFork} {block : ResponseBlock}
    (before : blockFork < .izar) (izar : .izar ≤ fork)
    (computed : backfillBlock config checks anchorState expected childSlot signed = .ok block) :
    block.slot = GENESIS_SLOT := by
  obtain ⟨-, -, -, signs⟩ := backfillBlock_ok_of_lt_pq before computed
  by_contra notGenesis
  obtain ⟨_, _, _, -, -, -, early, -⟩ := signs notGenesis
  exact absurd izar (Nat.not_le_of_lt early)

/-- **R15: below an Izar anchor, a linked block from before Izar gives `noKeyForScheme`.**

The block is the parent that the block above names, at a lower slot, and is not genesis.

Its proposer is in the registry, and its signing root can be computed.

So the answer never says that the signature is invalid. -/
theorem backfillBlock_before_izar {blockFork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork} {childSlot : Slot}
    {signed : SignedBeaconBlock preset blockFork} {block : ResponseBlock} {proposer : Validator}
    {domain : Domain} {signingRoot : Root}
    -- The block is from before Izar.
    (before : blockFork < .izar)
    -- The anchor state is from Izar or later.
    (izar : .izar ≤ fork)
    -- The block that a response check reads from the signed block is `block`.
    (rooted : ResponseBlock.ofSigned signed = .ok block)
    -- Its slot is below the slot of the block above.
    (lower : block.slot < childSlot)
    -- It is not the genesis block.
    (notGenesis : block.slot ≠ GENESIS_SLOT)
    -- Its proposer is in the registry of the anchor state.
    (found : getValidator anchorState signed.message.proposerIndex = .ok proposer)
    -- The proposer domain at the epoch of its slot is `domain`.
    (domainOf : computeDomain config DOMAIN_BEACON_PROPOSER
      (config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
      anchorState.genesisValidatorsRoot = .ok domain)
    -- Its signing root under that domain is `signingRoot`.
    (rootOf : computeSigningRoot signed.message domain = .ok signingRoot) :
    -- The backfill answers that no key exists for the scheme of the block.
    backfillBlock config checks anchorState block.root childSlot signed =
      .error (.noKeyForScheme block.root) := by
  have old : ¬ .izar ≤ blockFork := Nat.not_le_of_lt before
  unfold backfillBlock
  simp [rooted, lower, notGenesis, found, domainOf, rootOf, old, izar, Except.mapError, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **R15: no BLS signature verifies under the key field of an upgraded validator.**

The field starts with 8 zero bytes, and a BLS key sets the top bit of its first byte.

So a check with the field would call every honest block from before Izar invalid. -/
theorem verify_requestPubkey (key : XMSSPubkey) (message : ByteArray)
    (signature : Cryptography.Bls.BLSSignature) :
    Cryptography.Bls.Signatures.verify (requestPubkey key) message signature = false := by
  have invalid : Cryptography.Bls.G1.keyValidatePoint (requestPubkey key).bytes =
      .error .invalidG1Point := by
    have first : (requestPubkey key).bytes[0] = 0 := by
      unfold requestPubkey XMSS_DEPOSIT_PREFIX
      rw [Vector.getElem_append_left (by decide), Vector.getElem_replicate]
    unfold Cryptography.Bls.G1.keyValidatePoint Cryptography.Bls.G1.uncompress
    simp [first, bind, Except.bind]
  unfold Cryptography.Bls.Signatures.verify Cryptography.Bls.Signatures.coreVerify
  simp only [exactBytes?_bytesOfVector, invalid]
  split <;> simp

/-- Each backfilled block passed the checks of one block, the signature of its proposer among them.

The chain of roots and slots is that of `chain_backfillBlocks`. -/
theorem mem_backfillBlocks {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} :
    ∀ {expected : Root} {childSlot : Slot} {signedBlocks : List ((blockFork : Base.Fork) ×
        SignedBeaconBlock preset blockFork)} {blocks : List ResponseBlock},
      backfillBlocks config checks anchorState expected childSlot signedBlocks = .ok blocks →
      ∀ block ∈ blocks, ∃ entry ∈ signedBlocks, ∃ slot,
        backfillBlock config checks anchorState block.root slot entry.2 = .ok block
  | _, _, [], _, computed, block, mem => by
    simp only [backfillBlocks, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    cases mem
  | expected, childSlot, ⟨_, signed⟩ :: older, _, computed, block, mem => by
    simp only [backfillBlocks, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨newest, checked, earlier, rest, rfl⟩ := computed
    rcases List.mem_append.mp mem with inEarlier | isNewest
    · obtain ⟨entry, inOlder, slot, ok⟩ := mem_backfillBlocks rest block inEarlier
      exact ⟨entry, List.mem_cons_of_mem _ inOlder, slot, ok⟩
    · rw [List.mem_singleton.mp isNewest]
      refine ⟨⟨_, signed⟩, List.mem_cons_self, childSlot, ?_⟩
      rw [(backfillBlock_ok checked).2.1]
      exact checked

/-- The backfilled blocks form a chain in increasing order of slot, below the block above them. -/
theorem chain_backfillBlocks {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} :
    -- Signed blocks, the blocks that the backfill reads from them, and a block above.
    ∀ {expected : Root} {childSlot : Slot} {signedBlocks : List ((blockFork : Base.Fork) ×
        SignedBeaconBlock preset blockFork)} {blocks : List ResponseBlock} {above : ResponseBlock},
      -- The backfill below the parent root `expected` and the slot `childSlot` gives `blocks`.
      backfillBlocks config checks anchorState expected childSlot signedBlocks = .ok blocks →
      -- The block above has that parent root and that slot.
      above.parentRoot = expected → above.slot = childSlot →
      -- Each block, the block above included, names the one before it as its parent.
      ResponseBlock.parentsLinked (blocks ++ [above]) = true ∧
        -- The slots increase along the blocks and the block above.
        ResponseBlock.slotsAscending (blocks ++ [above]) = true
  | _, _, [], _, _, computed, _, _ => by
    simp only [backfillBlocks, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [ResponseBlock.parentsLinked, ResponseBlock.slotsAscending]
  | expected, childSlot, ⟨_, signed⟩ :: older, _, above, computed, named, atSlot => by
    simp only [backfillBlocks, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨newest, checked, earlier, rest, rfl⟩ := computed
    obtain ⟨-, rooted, lower, -⟩ := backfillBlock_ok checked
    -- The earlier blocks form a chain below the newest one.
    obtain ⟨linked, ascending⟩ := chain_backfillBlocks (above := newest) rest rfl rfl
    unfold ResponseBlock.parentsLinked at linked ⊢
    unfold ResponseBlock.slotsAscending at ascending ⊢
    rw [List.append_assoc, List.singleton_append]
    exact ⟨isChain_append_pair linked (by simp [named, rooted]),
      isChain_append_pair ascending (by simp [atSlot, lower])⟩

/-- The backfill below the anchor forms a chain in increasing order of slot, up to the anchor. -/
theorem chain_backfillFromAnchor {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork}
    {signedBlocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {blocks : List ResponseBlock} {anchor : ResponseBlock}
    -- The backfill below the anchor state reads the blocks `blocks`.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok blocks)
    -- The anchor block has the parent root of the latest block header of the state.
    (named : anchor.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The anchor block has the slot of that header.
    (atSlot : anchor.slot = anchorState.latestBlockHeader.slot) :
    -- Each block, the anchor included, names the one before it as its parent.
    ResponseBlock.parentsLinked (blocks ++ [anchor]) = true ∧
      -- The slots increase along the blocks and the anchor.
      ResponseBlock.slotsAscending (blocks ++ [anchor]) = true :=
  chain_backfillBlocks computed named atSlot

/-- **A node whose blocks are its backfill, an anchor and a chain above serves valid lists.** -/
theorem isValidBlocksByRangeResponse_of_backfillFromAnchor {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {signedBlocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {backfilled above : List ResponseBlock} {anchor : ResponseBlock} {servedFork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest} {answer : List ResponseBlock}
    -- The backfill below the anchor state reads the blocks `backfilled`.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok backfilled)
    -- The anchor block has the parent root of the anchor state's latest block header.
    (named : anchor.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The anchor block has the slot of that header.
    (atSlot : anchor.slot = anchorState.latestBlockHeader.slot)
    -- From the anchor block up, each block above names the one before it as its parent.
    (aboveLinked : ResponseBlock.parentsLinked (anchor :: above) = true)
    -- From the anchor block up, the slots of the blocks above increase.
    (aboveAscending : ResponseBlock.slotsAscending (anchor :: above) = true)
    -- The node's blocks are exactly the backfill, the anchor block, then the blocks above.
    (held : history.blocks = backfilled ++ anchor :: above)
    -- At the fork `servedFork`, the node serves the list `answer` for the request by range.
    (served : serveBlocksByRange config servedFork history request = .blocks answer) :
    -- The list is a valid response to the request at that fork.
    isValidBlocksByRangeResponse config servedFork request answer = true := by
  -- The backfill forms a chain up to the anchor block.
  obtain ⟨linked, ascending⟩ := chain_backfillFromAnchor computed named atSlot
  -- It shares the anchor block with the chain above, so the two join into one chain.
  refine isValidBlocksByRangeResponse_of_serveBlocksByRange ?_ ?_ served
  · rw [held]
    exact isChain_append_cons ascending aboveAscending
  · rw [held]
    exact isChain_append_cons linked aboveLinked

/-! ## Backfill of envelopes -/

/-- A backfilled envelope passes exactly when each check of the specification holds. -/
theorem verifyBackfilledExecutionPayloadEnvelope_ok_iff {nextConsensusFork : Base.Fork}
    -- The fork of the block and the fork of the next block are Gloas or later.
    {gloas : .glamsterdam ≤ fork} {nextGloas : .glamsterdam ≤ nextConsensusFork}
    {block : BeaconBlock preset fork} {nextBlock : BeaconBlock preset nextConsensusFork}
    {envelope : ExecutionPayloadEnvelope preset fork} {engine : ExecutionEngine preset fork} :
    verifyBackfilledExecutionPayloadEnvelope gloas nextGloas block nextBlock envelope engine =
        .ok () ↔
      let bid := (block.body.signedExecutionPayloadBid gloas).message
      -- The block after its block names the block hash of the payload as its parent hash.
      (nextBlock.body.signedExecutionPayloadBid nextGloas).message.parentBlockHash =
        envelope.payload.blockHash ∧
      -- The envelope matches its block and the bid of its block.
      (∃ blockRoot, Serialization.Ssz.SszType.hashTreeRoot block = .ok blockRoot ∧
        executionPayloadEnvelopeMatchesBlock gloas envelope blockRoot block.slot block.parentRoot
          bid.parentBlockHash bid = .ok ()) ∧
      -- The execution layer accepts the block hash, with the requests of the envelope listed.
      ∃ requests, getExecutionRequestsList envelope.executionRequests = .ok requests ∧
        engine.isValidBlockHash envelope.payload (fun _ => envelope.parentBeaconBlockRoot)
          (fun _ => requests) = true := by
  unfold verifyBackfilledExecutionPayloadEnvelope
  simp only [bind_ok_iff, ensure_ok_iff, mapError_ok_iff, exists_const]
  tauto

/-- A builder is original exactly when the registry holds it, with a deposit before the slot. -/
theorem isOriginalBuilder_iff {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {builderIndex : BuilderIndex} {slot : Slot} :
    isOriginalBuilder state gloas builderIndex slot = true ↔
      ∃ builder, getBuilder state gloas builderIndex = .ok builder ∧
        builder.depositEpoch < computeEpochAtSlot preset slot := by
  unfold isOriginalBuilder getBuilder
  cases (state.builders gloas).data[builderIndex.toNat]? <;> simp

section Signature

variable {blockFork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset fork} {later : blockFork ≤ fork}
  {gloas : .glamsterdam ≤ blockFork} {block : BeaconBlock preset blockFork}
  {signed : SignedExecutionPayloadEnvelope preset blockFork}

/-- An Izar node does not check a block before `IZAR_FORK_EPOCH`: its state holds no BLS keys. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_of_before_pq (pq : .izar ≤ fork)
    (before : computeEpochAtSlot preset block.slot < config.IZAR_FORK_EPOCH) :
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state later gloas block
      signed = .ok () := by
  simp [verifyBackfilledExecutionPayloadEnvelopeSignature, pq, before, pure, Except.pure]

/-- A signer whose key the state does not know is not checked, at any fork.

An envelope that is not a self-build names a builder that did not hold its index at the slot. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_of_unknown
    (other : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    (unknown : isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
      block.slot = false) :
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state later gloas block
      signed = .ok () := by
  unfold verifyBackfilledExecutionPayloadEnvelopeSignature
  by_cases pq : .izar ≤ fork <;>
    simp [pq, other, unknown, bind, Except.bind, pure, Except.pure]

/-- Before Izar, a self-build whose proposer the state lacks is an error of the accessor. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_of_signer_error (pq : ¬ .izar ≤ fork)
    (self : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) {e : AccessorError}
    (missing : getValidator state block.proposerIndex = .error e) :
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state later gloas block
      signed = .error (.accessor e) := by
  simp [verifyBackfilledExecutionPayloadEnvelopeSignature, pq, self, missing, Except.mapError,
    Except.map, bind, Except.bind]

/-- Before Izar, a backfilled envelope passes if its signer is unknown or its signature verifies. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_ok_iff_of_not_pq (pq : ¬ .izar ≤ fork) :
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state later gloas block
        signed = .ok () ↔
      -- The signer is unknown: a builder that did not already hold its index.
      (signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
        isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
          block.slot = false) ∨
      -- Or the BLS key of the state verifies the signature under the builder domain.
      ∃ pubkey,
        ((signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
          ∃ proposer, getValidator state block.proposerIndex = .ok proposer ∧
            proposer.pubkey = pubkey) ∨
        (signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
          ∃ builder, getBuilder state (Nat.le_trans gloas later) signed.message.builderIndex =
              .ok builder ∧
            builder.depositEpoch < computeEpochAtSlot preset block.slot ∧
            builder.pubkey = pubkey)) ∧
        ∃ domain signingRoot,
          computeDomain config DOMAIN_BEACON_BUILDER
            (config.computeForkVersion (computeEpochAtSlot preset block.slot))
            state.genesisValidatorsRoot = .ok domain ∧
          computeSigningRoot signed.message domain = .ok signingRoot ∧
          checks.verify pubkey (bytesOfVector signingRoot)
            (signed.signature (Nat.lt_of_le_of_lt later (Nat.lt_of_not_le pq))) = true := by
  by_cases unknown : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
      isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
        block.slot = false
  · rw [verifyBackfilledExecutionPayloadEnvelopeSignature_of_unknown unknown.1 unknown.2]
    exact iff_of_true rfl (Or.inl unknown)
  unfold verifyBackfilledExecutionPayloadEnvelopeSignature
  simp only [pq, ↓reduceDIte]
  by_cases self : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · cases found : getValidator state block.proposerIndex with
    | error e => simp [self, Except.mapError, Except.map, bind, Except.bind]
    | ok proposer =>
      simp only [self, ↓reduceIte, Except.mapError, Except.map, bind, Except.bind]
      cases domained : computeDomain config DOMAIN_BEACON_BUILDER
          (config.computeForkVersion (computeEpochAtSlot preset block.slot))
          state.genesisValidatorsRoot with
      | error e => simp
      | ok domain =>
        cases rooted : computeSigningRoot signed.message domain with
        | error e => simp [rooted]
        | ok root =>
          by_cases valid : checks.verify proposer.pubkey (bytesOfVector root)
              (signed.signature (Nat.lt_of_le_of_lt later (Nat.lt_of_not_le pq))) = true <;>
            simp [rooted, valid, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  · by_cases original : isOriginalBuilder state (Nat.le_trans gloas later)
        signed.message.builderIndex block.slot = true
    · obtain ⟨builder, found, deposited⟩ := isOriginalBuilder_iff.mp original
      simp only [self, ↓reduceIte, original, Except.mapError, Except.map, bind, Except.bind,
        found]
      cases domained : computeDomain config DOMAIN_BEACON_BUILDER
          (config.computeForkVersion (computeEpochAtSlot preset block.slot))
          state.genesisValidatorsRoot with
      | error e => simp [self, deposited]
      | ok domain =>
        cases rooted : computeSigningRoot signed.message domain with
        | error e => simp [rooted, self, deposited]
        | ok root =>
          by_cases valid : checks.verify builder.pubkey (bytesOfVector root)
              (signed.signature (Nat.lt_of_le_of_lt later (Nat.lt_of_not_le pq))) = true <;>
            simp [rooted, valid, self, deposited, throw, throwThe, MonadExceptOf.throw, pure,
              Except.pure]
    · exact absurd ⟨self, by simpa using original⟩ unknown

/-- From Izar, a backfilled envelope passes in one of three cases.

The block is before `IZAR_FORK_EPOCH`, the signer is unknown, or the leanXMSS signature verifies. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_ok_iff_of_pq (pq : .izar ≤ fork)
    (heze : .hegota ≤ fork) :
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state later gloas block
        signed = .ok () ↔
      -- The state holds no BLS key for a block before `IZAR_FORK_EPOCH`, so it is not checked.
      computeEpochAtSlot preset block.slot < config.IZAR_FORK_EPOCH ∨
      -- The signer is unknown: a builder that did not already hold its index.
      (signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
        isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
          block.slot = false) ∨
      -- Or the XMSS key of the state verifies the signature under the builder domain.
      ∃ xmss : .izar ≤ blockFork, ∃ key,
        ((signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD ∧
          ∃ proposer, getValidator state block.proposerIndex = .ok proposer ∧
            proposer.xmssPubkey = key) ∨
        (signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
          isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
            block.slot = true ∧
          getBuilderXmssPubkey state heze signed.message.builderIndex = .ok key)) ∧
        ∃ domain signingRoot,
          computeDomain config DOMAIN_BEACON_BUILDER
            (config.computeForkVersion (computeEpochAtSlot preset block.slot))
            state.genesisValidatorsRoot = .ok domain ∧
          computeSigningRoot signed.message domain = .ok signingRoot ∧
          checks.xmssVerify key (pqSigningMessage signingRoot) (signed.xmssSignature xmss) =
            true := by
  by_cases before : computeEpochAtSlot preset block.slot < config.IZAR_FORK_EPOCH
  · rw [verifyBackfilledExecutionPayloadEnvelopeSignature_of_before_pq pq before]
    exact iff_of_true rfl (Or.inl before)
  by_cases unknown : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
      isOriginalBuilder state (Nat.le_trans gloas later) signed.message.builderIndex
        block.slot = false
  · rw [verifyBackfilledExecutionPayloadEnvelopeSignature_of_unknown unknown.1 unknown.2]
    exact iff_of_true rfl (Or.inr (Or.inl unknown))
  unfold verifyBackfilledExecutionPayloadEnvelopeSignature
  simp only [pq, before, ↓reduceDIte, ↓reduceIte]
  by_cases self : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    -- A proposer index that names no validator is an error.
    cases read : getValidator state block.proposerIndex with
    | error e => simp [Except.mapError, Except.map]
    | ok proposer =>
      simp only [Except.mapError, Except.map]
      cases domained : computeDomain config DOMAIN_BEACON_BUILDER
          (config.computeForkVersion (computeEpochAtSlot preset block.slot))
          state.genesisValidatorsRoot with
      | error e => simp
      | ok domain =>
        cases rooted : computeSigningRoot signed.message domain with
        | error e => simp [rooted]
        | ok root =>
          by_cases xmss : .izar ≤ blockFork
          · by_cases valid : checks.xmssVerify proposer.xmssPubkey (pqSigningMessage root)
                (signed.xmssSignature xmss) = true <;>
              simp [rooted, xmss, valid, throw, throwThe, MonadExceptOf.throw]
          · simp [rooted, xmss, throw, throwThe, MonadExceptOf.throw]
  · have original : isOriginalBuilder state (Nat.le_trans gloas later)
        signed.message.builderIndex block.slot = true := by
      simpa [self] using unknown
    simp only [self, original, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    cases keyed : getBuilderXmssPubkey state heze signed.message.builderIndex with
    | error e => simp [Except.mapError, Except.map, self]
    | ok key =>
      simp only [Except.mapError, Except.map]
      cases domained : computeDomain config DOMAIN_BEACON_BUILDER
          (config.computeForkVersion (computeEpochAtSlot preset block.slot))
          state.genesisValidatorsRoot with
      | error e => simp [self]
      | ok domain =>
        cases rooted : computeSigningRoot signed.message domain with
        | error e => simp [rooted, self]
        | ok root =>
          by_cases xmss : .izar ≤ blockFork
          · by_cases valid : checks.xmssVerify key (pqSigningMessage root)
                (signed.xmssSignature xmss) = true <;>
              simp [rooted, xmss, valid, self, throw, throwThe, MonadExceptOf.throw]
          · simp [rooted, xmss, self, throw, throwThe, MonadExceptOf.throw]

end Signature

/-! ## Serving payload envelopes by range -/

section Envelopes

variable {config : Config} {servedFork : Base.Fork} {history : EnvelopeHistory}
  {request : ExecutionPayloadEnvelopesByRangeRequest}

/-- What a chain gives for its blocks, and the envelopes that a node holds for them.

This is a construction for the proofs; the specification has no such predicate. -/
structure EnvelopesLinked (blocks : List EnvelopeBlock) : Prop where
  /-- The blocks are in strictly increasing order of slot. -/
  ascending : blocks.Pairwise (fun a b => a.slot < b.slot)
  /-- Each bid builds on the payload of the block before it, or on the parent of that payload. -/
  built : blocks.IsChain (fun a b =>
    b.parentBlockHash = a.blockHash ∨ b.parentBlockHash = a.parentBlockHash)
  /-- Each held envelope names its block, and has its slot and the two hashes of its bid. -/
  matching : ∀ block ∈ blocks, ∀ envelope, block.envelope = some envelope →
    envelope.beaconBlockRoot = block.root ∧ envelope.slot = block.slot ∧
      envelope.parentHash = block.parentBlockHash ∧ envelope.blockHash = block.blockHash

/-- What a node reads from a signed block and the envelope that it holds for that block. -/
theorem ofSigned_eq_ok_iff {gloas : .glamsterdam ≤ fork} {block : SignedBeaconBlock preset fork}
    {envelope : Option (SignedExecutionPayloadEnvelope preset fork)} {read : EnvelopeBlock} :
    -- The read succeeds with this result.
    EnvelopeBlock.ofSigned gloas block envelope = .ok read ↔
      -- The root is that of the message of the block.
      Serialization.Ssz.SszType.hashTreeRoot block.message = .ok read.root ∧
      -- The slot is that of the block.
      read.slot = block.message.slot ∧
      -- The two hashes are those of the bid of the block.
      read.parentBlockHash =
        (block.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∧
      read.blockHash = (block.message.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- The envelope is what a response check reads from the held one.
      read.envelope = envelope.map (ResponseEnvelope.ofSigned gloas) := by
  simp only [EnvelopeBlock.ofSigned, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨root, rooted, rfl⟩
    exact ⟨rooted, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rooted, slot, parentHash, blockHash, held⟩
    refine ⟨read.root, rooted, ?_⟩
    cases read
    simp_all

/-- The requested blocks are those in the requested slots whose payloads are part of the chain. -/
theorem mem_requestedBlocks_iff {block : EnvelopeBlock} :
    -- The block is a requested one.
    block ∈ history.requestedBlocks request ↔
      -- Its payload is part of the chain.
      block ∈ EnvelopeHistory.fullBlocks history.headStatus history.blocks ∧
      -- It lies in the requested slots.
      request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat := by
  rw [EnvelopeHistory.requestedBlocks, List.mem_filter, decide_eq_true_iff, InCountRange]

/-- The status of a payload is full or empty, as the bid of the next block says. -/
theorem payloadStatus_iff {block next : EnvelopeBlock} {status : PayloadStatus} :
    -- The payload of the block has this status, given the next block.
    block.payloadStatus next = status ↔
      -- It is full, and the bid of the next block builds on the payload.
      (status = .full ∧ next.parentBlockHash = block.blockHash) ∨
      -- Or it is empty, and that bid does not.
      (status = .empty ∧ next.parentBlockHash ≠ block.blockHash) := by
  unfold EnvelopeBlock.payloadStatus
  split <;> simp_all [eq_comm]

/-- The payload status that a node reads from two blocks is that of the fork choice. -/
theorem payloadStatus_eq_parentPayloadStatus {gloas : .glamsterdam ≤ fork}
    {parent child : SignedBeaconBlock preset fork}
    {parentEnvelope childEnvelope : Option (SignedExecutionPayloadEnvelope preset fork)}
    {parentRead childRead : EnvelopeBlock}
    -- The node reads the parent block.
    (readParent : EnvelopeBlock.ofSigned gloas parent parentEnvelope = .ok parentRead)
    -- The node reads the child block.
    (readChild : EnvelopeBlock.ofSigned gloas child childEnvelope = .ok childRead) :
    -- The two statuses agree.
    parentRead.payloadStatus childRead =
      Store.parentPayloadStatus child.message parent.message := by
  simp only [EnvelopeBlock.ofSigned, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at readParent readChild
  obtain ⟨_, -, rfl⟩ := readParent
  obtain ⟨_, -, rfl⟩ := readChild
  simp [EnvelopeBlock.payloadStatus, Store.parentPayloadStatus, gloas]

/-- An envelope that matches its block names it, and has its slot and the two hashes of its bid. -/
theorem envelope_eq_of_matchesBlock {gloas : .glamsterdam ≤ fork}
    {block : SignedBeaconBlock preset fork} {signed : SignedExecutionPayloadEnvelope preset fork}
    {blockRoot : Root} {read : EnvelopeBlock}
    -- The root of the block.
    (rooted : Serialization.Ssz.SszType.hashTreeRoot block.message = .ok blockRoot)
    -- The envelope passes the check against its block and the bid of its block.
    (agrees : executionPayloadEnvelopeMatchesBlock gloas signed.message blockRoot
      block.message.slot block.message.parentRoot
      (block.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash
      (block.message.body.signedExecutionPayloadBid gloas).message = .ok ())
    -- The node reads the block, with that envelope.
    (readBlock : EnvelopeBlock.ofSigned gloas block (some signed) = .ok read) :
    -- The node holds what a response check reads from the envelope.
    ∃ envelope, read.envelope = some envelope ∧
      -- It names the root of the block.
      envelope.beaconBlockRoot = read.root ∧
      -- Its slot is that of the block.
      envelope.slot = read.slot ∧
      -- Its parent hash is that of the bid.
      envelope.parentHash = read.parentBlockHash ∧
      -- Its block hash is that of the bid.
      envelope.blockHash = read.blockHash := by
  simp only [EnvelopeBlock.ofSigned, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at readBlock
  obtain ⟨root, rootOk, rfl⟩ := readBlock
  rw [rooted, Except.ok.injEq] at rootOk
  subst rootOk
  unfold executionPayloadEnvelopeMatchesBlock at agrees
  simp only [bind_ok_iff, ensure_ok_iff, exists_const] at agrees
  obtain ⟨-, -, slot, named, -, -, blockHash, parentHash, -⟩ := agrees
  exact ⟨_, rfl, named, slot, parentHash, blockHash⟩

/-- A block has its payload in the chain in one of two cases. -/
theorem mem_fullBlocks_iff {status : PayloadStatus} {block : EnvelopeBlock} :
    -- For each chain, with that status at its head.
    ∀ {blocks : List EnvelopeBlock},
      -- The payload of the block is part of the chain.
      block ∈ EnvelopeHistory.fullBlocks status blocks ↔
        -- The bid of the next block builds on it.
        (∃ before next rest, blocks = before ++ block :: next :: rest ∧
          next.parentBlockHash = block.blockHash) ∨
        -- Or the block is the head, and the head node is full.
        ∃ before, blocks = before ++ [block] ∧ status = .full
  | [] => by simp [EnvelopeHistory.fullBlocks]
  | [head] => by
    simp only [EnvelopeHistory.fullBlocks]
    constructor
    · intro mem
      split at mem
      · rename_i full
        exact .inr ⟨[], by simp [List.mem_singleton.mp mem], full⟩
      · cases mem
    · rintro (⟨before, next, rest, eq, -⟩ | ⟨before, eq, full⟩)
      · have := congrArg List.length eq
        simp only [List.length_cons, List.length_nil, List.length_append] at this
        omega
      · cases before with
        | nil => simp_all
        | cons _ tail => simp at eq
  | first :: second :: rest => by
    have ih := mem_fullBlocks_iff (status := status) (block := block) (blocks := second :: rest)
    have step : block ∈ EnvelopeHistory.fullBlocks status (first :: second :: rest) ↔
        (block = first ∧ second.parentBlockHash = first.blockHash) ∨
          block ∈ EnvelopeHistory.fullBlocks status (second :: rest) := by
      simp only [EnvelopeHistory.fullBlocks, EnvelopeBlock.payloadStatus]
      split <;> simp_all
    rw [step, ih]
    constructor
    · rintro (⟨rfl, built⟩ | ⟨before, next, tail, eq, built⟩ | ⟨before, eq, full⟩)
      · exact .inl ⟨[], second, rest, rfl, built⟩
      · exact .inl ⟨first :: before, next, tail, by rw [eq]; rfl, built⟩
      · exact .inr ⟨first :: before, by rw [eq]; rfl, full⟩
    · rintro (⟨before, next, tail, eq, built⟩ | ⟨before, eq, full⟩)
      · cases before with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl, rfl⟩ := eq
          exact .inl ⟨rfl, built⟩
        | cons _ before =>
          exact .inr (.inl ⟨before, next, tail, (List.cons.inj eq).2, built⟩)
      · cases before with
        | nil => simp at eq
        | cons _ before => exact .inr (.inr ⟨before, (List.cons.inj eq).2, full⟩)

/-- The blocks whose payloads are part of a chain keep the order of the chain. -/
theorem fullBlocks_sublist {status : PayloadStatus} :
    -- For each chain, with that status at its head.
    ∀ blocks : List EnvelopeBlock,
      -- Those blocks are the chain with some blocks left out.
      (EnvelopeHistory.fullBlocks status blocks).Sublist blocks
  | [] => List.Sublist.slnil
  | [head] => by
    simp only [EnvelopeHistory.fullBlocks]
    split <;> simp
  | first :: second :: rest => by
    simp only [EnvelopeHistory.fullBlocks]
    split
    · exact (fullBlocks_sublist (second :: rest)).cons_cons first
    · exact (fullBlocks_sublist (second :: rest)).cons first

/-- Each payload of a chain builds on the payload of the chain before it.

The first one builds on what the first bid of the chain builds on. -/
private theorem isChain_fullBlocks {status : PayloadStatus} :
    -- For each chain, with that status at its head.
    ∀ {blocks : List EnvelopeBlock},
      -- Each bid builds on the payload of the block before it, or on the parent of that payload.
      blocks.IsChain (fun a b =>
        b.parentBlockHash = a.blockHash ∨ b.parentBlockHash = a.parentBlockHash) →
      -- Each payload of the chain builds on the one before it.
      (EnvelopeHistory.fullBlocks status blocks).IsChain
          (fun a b => b.parentBlockHash = a.blockHash) ∧
        -- The first of them has the parent of the first bid.
        ∀ first ∈ blocks.head?, ∀ full ∈ (EnvelopeHistory.fullBlocks status blocks).head?,
          full.parentBlockHash = first.parentBlockHash
  | [], _ => by simp [EnvelopeHistory.fullBlocks]
  | [head], _ => by
    simp only [EnvelopeHistory.fullBlocks]
    split <;> simp
  | first :: second :: rest, built => by
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp built
    obtain ⟨linked, start⟩ := isChain_fullBlocks (status := status) tail
    simp only [EnvelopeHistory.fullBlocks, EnvelopeBlock.payloadStatus]
    by_cases full : second.parentBlockHash = first.blockHash
    · simp only [full, ↓reduceIte]
      refine ⟨List.isChain_cons.mpr ⟨fun next mem => ?_, linked⟩, by simp⟩
      exact (start second (by simp) next mem).trans full
    · simp only [full, ↓reduceIte, reduceCtorEq]
      refine ⟨linked, fun _ mem next inNext => ?_⟩
      cases mem
      exact (start second (by simp) next inNext).trans (step.resolve_left full)

/-- Two blocks of a chain at one slot are one block. -/
private theorem eq_of_slot_eq {blocks : List EnvelopeBlock}
    (ordered : blocks.Pairwise (fun a b => a.slot < b.slot)) {a b : EnvelopeBlock}
    (memA : a ∈ blocks) (memB : b ∈ blocks) (slot : a.slot = b.slot) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp memA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp memB
  have apart := List.pairwise_iff_getElem.mp ordered
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · exact absurd slot (UInt64.ne_of_lt (apart i j hi hj less))
  · rfl
  · exact absurd slot.symm (UInt64.ne_of_lt (apart j i hj hi more))

/-- A block occurs once in a chain, so it splits the chain in one way. -/
private theorem append_cons_inj {blocks before before' after after' : List EnvelopeBlock}
    {block : EnvelopeBlock} (ordered : blocks.Pairwise (fun a b => a.slot < b.slot))
    (left : blocks = before ++ block :: after) (right : blocks = before' ++ block :: after') :
    before = before' ∧ after = after' := by
  have once : blocks.Nodup := ordered.imp fun less eq => UInt64.ne_of_lt less (congrArg _ eq)
  subst left
  have notBefore : block ∉ before := fun mem =>
    (List.nodup_append.mp once).2.2 block mem block List.mem_cons_self rfl
  have notBefore' : block ∉ before' := fun mem =>
    (List.nodup_append.mp (right ▸ once)).2.2 block mem block List.mem_cons_self rfl
  obtain ⟨same, tail⟩ := List.append_inj right (by
    have := congrArg (List.idxOf block) right
    rwa [List.idxOf_append_of_notMem notBefore, List.idxOf_append_of_notMem notBefore',
      List.idxOf_cons_self, List.idxOf_cons_self, Nat.add_right_cancel_iff] at this)
  exact ⟨same, (List.cons.inj tail).2⟩

/-- The requested slots cut one run out of a list in order of slot, so they keep its links. -/
private theorem isChain_filter_inCountRange {start count : UInt64}
    {r : EnvelopeBlock → EnvelopeBlock → Prop} {blocks : List EnvelopeBlock}
    (ordered : blocks.Pairwise (fun a b => a.slot < b.slot)) (linked : blocks.IsChain r) :
    (blocks.filter fun block => decide (InCountRange start count block.slot)).IsChain r := by
  induction blocks with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    obtain ⟨step, linked⟩ := List.isChain_cons.mp linked
    by_cases inRange : InCountRange start count first.slot
    · rw [List.filter_cons_of_pos (by simpa using inRange)]
      refine List.isChain_cons.mpr ⟨fun next mem => ?_, ih ordered linked⟩
      -- The next requested block is the next block, since no slot between them is out of range.
      cases rest with
      | nil => simp at mem
      | cons second tail =>
        by_cases inSecond : InCountRange start count second.slot
        · rw [List.filter_cons_of_pos (by simpa using inSecond), List.head?_cons] at mem
          cases mem
          exact step _ (by simp)
        · have inTail := List.mem_of_mem_head? mem
          rw [List.filter_cons_of_neg (by simpa using inSecond)] at inTail
          obtain ⟨member, requested⟩ := List.mem_filter.mp inTail
          have requested := of_decide_eq_true requested
          have low := UInt64.lt_iff_toNat_lt.mp (later second List.mem_cons_self)
          have high := UInt64.lt_iff_toNat_lt.mp ((List.pairwise_cons.mp ordered).1 next member)
          unfold InCountRange at inRange inSecond requested
          omega
    · rw [List.filter_cons_of_neg (by simpa using inRange)]
      exact ih ordered linked

/-- On blocks whose envelopes are held, reading the envelopes loses none. -/
private theorem map_eq_map_some_filterMap {blocks : List EnvelopeBlock}
    (held : ∀ block ∈ blocks, block.envelope.isSome = true) :
    blocks.map (·.envelope) = (blocks.filterMap (·.envelope)).map some := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨envelope, eq⟩ := Option.isSome_iff_exists.mp (held first List.mem_cons_self)
    rw [List.map_cons, List.filterMap_cons_some eq, List.map_cons,
      ih fun block mem => held block (List.mem_cons_of_mem _ mem), eq]

/-- On blocks whose envelopes are held and name them, the envelopes name the blocks in order. -/
private theorem map_root_filterMap {blocks : List EnvelopeBlock}
    (held : ∀ block ∈ blocks, block.envelope.isSome = true ∧ ∀ envelope,
      block.envelope = some envelope → envelope.beaconBlockRoot = block.root) :
    (blocks.filterMap (·.envelope)).map (·.beaconBlockRoot) = blocks.map (·.root) := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨some, named⟩ := held first List.mem_cons_self
    obtain ⟨envelope, eq⟩ := Option.isSome_iff_exists.mp some
    rw [List.filterMap_cons_some eq, List.map_cons, List.map_cons, named envelope eq,
      ih fun block mem => held block (List.mem_cons_of_mem _ mem)]

/-- Each envelope of a response within the server rule is of a payload of the chain, in range. -/
theorem exists_fullBlock_of_follows {envelopes : List ResponseEnvelope}
    -- The response follows the server rule.
    (follows : FollowsEnvelopeServeRule config servedFork history request envelopes)
    -- An envelope of the response.
    {envelope : ResponseEnvelope} (mem : envelope ∈ envelopes) :
    -- Some block of the chain has its payload in the chain.
    ∃ block ∈ EnvelopeHistory.fullBlocks history.headStatus history.blocks,
      -- The node holds the envelope for that block.
      block.envelope = some envelope ∧
      -- The envelope names the root of that block.
      envelope.beaconBlockRoot = block.root ∧
      -- The block lies in the requested slots.
      InCountRange request.startSlot request.count block.slot := by
  obtain ⟨blocks, part, same, named, -, -, -⟩ := follows
  -- The envelope and its block are at one place of the two lists.
  obtain ⟨i, inEnvelopes, rfl⟩ := List.mem_iff_getElem.mp mem
  have length : blocks.length = envelopes.length := by simpa using congrArg List.length same
  have inBlocks : i < blocks.length := length ▸ inEnvelopes
  have held := congrArg (·[i]?) same
  have root := congrArg (·[i]?) named
  obtain ⟨full, inRange⟩ := List.mem_filter.mp (part.subset (List.getElem_mem inBlocks))
  exact ⟨blocks[i], full, by simpa [inBlocks, inEnvelopes] using held,
    by simpa [inBlocks, inEnvelopes] using root, of_decide_eq_true inRange⟩

/-- **A response that follows the server rule for payload envelopes passes the requester check.** -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_of_follows
    {envelopes : List ResponseEnvelope}
    -- The blocks of the node form a chain, and its envelopes match them.
    (linked : EnvelopesLinked history.blocks)
    -- The response follows the server rule.
    (follows : FollowsEnvelopeServeRule config servedFork history request envelopes) :
    -- It is a valid response to the request at the fork.
    isValidExecutionPayloadEnvelopesByRangeResponse config servedFork request envelopes =
      true := by
  obtain ⟨blocks, part, same, -, belowBlocks, belowPayloads, -⟩ := id follows
  have length : blocks.length = envelopes.length := by simpa using congrArg List.length same
  have sub := part.sublist.trans (List.filter_sublist.trans (fullBlocks_sublist history.blocks))
  have ordered := linked.ascending.sublist sub
  -- Between two served blocks, no payload of the chain is left out.
  have built : blocks.IsChain (fun a b => b.parentBlockHash = a.blockHash) := by
    refine List.IsChain.infix ?_ part
    -- The requested slots cut one run out of the payloads of the chain.
    exact isChain_filter_inCountRange (linked.ascending.sublist (fullBlocks_sublist _))
      (isChain_fullBlocks linked.built).1
  -- Each envelope has the slot and the hashes of its block.
  have read : ∀ i (inBlocks : i < blocks.length) (inEnvelopes : i < envelopes.length),
      envelopes[i].slot = blocks[i].slot ∧
        envelopes[i].parentHash = blocks[i].parentBlockHash ∧
        envelopes[i].blockHash = blocks[i].blockHash := by
    intro i inBlocks inEnvelopes
    refine (linked.matching _ (sub.subset (List.getElem_mem inBlocks)) _ ?_).2
    have at_ := congrArg (·[i]?) same
    simpa [inBlocks, inEnvelopes] using at_
  refine (Validity.isValidExecutionPayloadEnvelopesByRangeResponse_iff _ _ _ _).mpr
    ⟨?_, length ▸ belowBlocks, length ▸ belowPayloads, ?_, ?_⟩
  · have bound := length_le_sub_of_pairwise_lt (fun block : EnvelopeBlock => block.slot.toNat)
      blocks request.startSlot.toNat (request.startSlot.toNat + request.count.toNat)
      (ordered.imp UInt64.lt_iff_toNat_lt.mp) (fun block mem =>
        of_decide_eq_true (List.mem_filter.mp (part.subset mem)).2)
    omega
  · intro envelope mem
    obtain ⟨block, full, held, -, inRange⟩ := exists_fullBlock_of_follows follows mem
    rw [(linked.matching block ((fullBlocks_sublist _).subset full) envelope held).2.1]
    exact inRange
  · intro i h
    have first := read i (by omega) (by omega)
    have second := read (i + 1) (by omega) h
    rw [first.1, second.1, first.2.2, second.2.1]
    exact ⟨List.pairwise_iff_getElem.mp ordered i (i + 1) (by omega) (by omega) (by omega),
      List.isChain_iff_getElem.mp built i (by omega)⟩

/-- The envelopes that a node serves follow the server rule. -/
theorem follows_serveExecutionPayloadEnvelopesByRange {envelopes : List ResponseEnvelope}
    -- The request limit of blocks is positive.
    (positiveBlocks : 0 < (config.maxRequestBlocks servedFork).toNat)
    -- The limit of the list of the response is positive.
    (positivePayloads : 0 < config.MAX_REQUEST_PAYLOADS.toNat)
    -- Each envelope that the node holds names the root of its block.
    (named : ∀ block ∈ history.blocks, ∀ envelope, block.envelope = some envelope →
      envelope.beaconBlockRoot = block.root)
    -- The node answers the request with the list of envelopes.
    (served : serveExecutionPayloadEnvelopesByRange config servedFork history request =
      .envelopes envelopes) :
    -- The list follows the server rule.
    FollowsEnvelopeServeRule config servedFork history request envelopes := by
  unfold serveExecutionPayloadEnvelopesByRange at served
  dsimp only at served
  split at served
  · cases served
  cases served
  refine ⟨((history.requestedBlocks request).takeWhile (·.envelope.isSome)).take
    (min (config.maxRequestBlocks servedFork).toNat config.MAX_REQUEST_PAYLOADS.toNat),
    ((List.take_prefix _ _).trans (List.takeWhile_prefix _)).isInfix, ?_, ?_, ?_, ?_, ?_⟩
  · -- Each block before the first missing envelope has its envelope.
    have held : ∀ block ∈ ((history.requestedBlocks request).takeWhile
        (·.envelope.isSome)).take (min (config.maxRequestBlocks servedFork).toNat
          config.MAX_REQUEST_PAYLOADS.toNat), block.envelope.isSome = true :=
      fun block mem => List.mem_takeWhile_imp (p := fun block : EnvelopeBlock =>
        block.envelope.isSome) (List.mem_of_mem_take mem)
    exact map_eq_map_some_filterMap held
  · refine map_root_filterMap fun block mem => ?_
    have member := List.mem_of_mem_take mem
    refine ⟨List.mem_takeWhile_imp (p := fun block : EnvelopeBlock => block.envelope.isSome) member,
      named block ?_⟩
    exact (fullBlocks_sublist _).subset
      (List.mem_filter.mp ((List.takeWhile_prefix _).subset member)).1
  · exact Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (List.length_take_le _ _) (Nat.min_le_right _ _)
  · intro first found held
    obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp found
    rw [List.head?_take, ite_eq_right (by omega), eq]
    simp [held]

/-- **The envelopes that a node serves for a range pass the requester check.** -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_of_serveExecutionPayloadEnvelopesByRange
    {envelopes : List ResponseEnvelope}
    -- The request limit of blocks is positive.
    (positiveBlocks : 0 < (config.maxRequestBlocks servedFork).toNat)
    -- The limit of the list of the response is positive.
    (positivePayloads : 0 < config.MAX_REQUEST_PAYLOADS.toNat)
    -- The blocks of the node form a chain, and its envelopes match them.
    (linked : EnvelopesLinked history.blocks)
    -- The node answers the request with the list of envelopes.
    (served : serveExecutionPayloadEnvelopesByRange config servedFork history request =
      .envelopes envelopes) :
    -- The list is a valid response to the request at the fork.
    isValidExecutionPayloadEnvelopesByRangeResponse config servedFork request envelopes = true :=
  isValidExecutionPayloadEnvelopesByRangeResponse_of_follows linked
    (follows_serveExecutionPayloadEnvelopesByRange positiveBlocks positivePayloads
      (fun block mem envelope held => (linked.matching block mem envelope held).1) served)

/-- A node refuses exactly when it lacks the start of the range, or the first envelope due. -/
theorem serveExecutionPayloadEnvelopesByRange_eq_resourceUnavailable_iff :
    -- The node answers with the error.
    serveExecutionPayloadEnvelopesByRange config servedFork history request =
        .resourceUnavailable ↔
      -- The range starts below the earliest available slot.
      request.startSlot < history.earliestAvailableSlot ∨
      -- Or the node lacks the envelope of the first payload of the range.
      ∃ first, (history.requestedBlocks request).head? = some first ∧ first.envelope = none := by
  unfold serveExecutionPayloadEnvelopesByRange
  dsimp only
  split <;> simp_all [Option.any_eq_true]

/-- A response that follows the server rule has no envelope of a block that the chain leaves empty.

The next block of the chain builds on another payload, wherever that next block lies. -/
theorem not_mem_of_follows_of_next {before rest : List EnvelopeBlock} {block next : EnvelopeBlock}
    {envelopes : List ResponseEnvelope}
    -- The blocks of the node form a chain, and its envelopes match them.
    (linked : EnvelopesLinked history.blocks)
    -- The block `next` follows the block in the chain.
    (chain : history.blocks = before ++ block :: next :: rest)
    -- The bid of `next` does not build on the payload of the block.
    (empty : next.parentBlockHash ≠ block.blockHash)
    -- The response follows the server rule.
    (follows : FollowsEnvelopeServeRule config servedFork history request envelopes)
    -- An envelope at the slot of the block.
    {envelope : ResponseEnvelope} (atSlot : envelope.slot = block.slot) :
    -- The response does not have it.
    envelope ∉ envelopes := by
  intro mem
  obtain ⟨full, inFull, held, -, -⟩ := exists_fullBlock_of_follows follows mem
  have inChain := (fullBlocks_sublist _).subset inFull
  have slot : full.slot = block.slot := (linked.matching full inChain envelope held).2.1 ▸ atSlot
  -- One block of the chain has that slot, so the full block is the empty one.
  have same : full = block := eq_of_slot_eq linked.ascending inChain (by simp [chain]) slot
  subst same
  have ordered := linked.ascending
  rcases mem_fullBlocks_iff.mp inFull with ⟨init, after, tail, eq, built⟩ | ⟨init, eq, -⟩
  · -- A block occurs once in the chain, so the two next blocks are one block.
    obtain ⟨-, suffix⟩ := append_cons_inj ordered chain eq
    exact empty ((List.cons.inj suffix).1 ▸ built)
  · obtain ⟨-, suffix⟩ := append_cons_inj ordered chain eq
    cases suffix

/-- A response that follows the server rule has no envelope of a head whose node is not full. -/
theorem not_mem_of_follows_of_head {before : List EnvelopeBlock} {head : EnvelopeBlock}
    {envelopes : List ResponseEnvelope}
    -- The blocks of the node form a chain, and its envelopes match them.
    (linked : EnvelopesLinked history.blocks)
    -- The block `head` is the last one of the chain.
    (chain : history.blocks = before ++ [head])
    -- The head node of the fork choice is not full.
    (notFull : history.headStatus ≠ .full)
    -- The response follows the server rule.
    (follows : FollowsEnvelopeServeRule config servedFork history request envelopes)
    -- An envelope at the slot of the head.
    {envelope : ResponseEnvelope} (atSlot : envelope.slot = head.slot) :
    -- The response does not have it.
    envelope ∉ envelopes := by
  intro mem
  obtain ⟨full, inFull, held, -, -⟩ := exists_fullBlock_of_follows follows mem
  have inChain := (fullBlocks_sublist _).subset inFull
  have slot : full.slot = head.slot := (linked.matching full inChain envelope held).2.1 ▸ atSlot
  have same : full = head := eq_of_slot_eq linked.ascending inChain (by simp [chain]) slot
  subst same
  rcases mem_fullBlocks_iff.mp inFull with ⟨init, after, tail, eq, -⟩ | ⟨-, -, isFull⟩
  · obtain ⟨-, suffix⟩ := append_cons_inj linked.ascending chain eq
    cases suffix
  · exact notFull isFull

/-- **The requester check cannot decide whether the last envelope of a response belongs in it.**

A response ends with the envelope of a head block whose node is full, and follows the server rule.

Then the chain grows by a block that does not build on that payload.

The same response still passes the check, and no longer follows the rule. -/
theorem valid_and_not_follows_of_next {before rest : List EnvelopeBlock}
    {block next : EnvelopeBlock} {earliest : Slot} {status : PayloadStatus}
    {envelopes : List ResponseEnvelope} {last : ResponseEnvelope}
    -- The blocks up to `next` and beyond form a chain, and the envelopes match them.
    (linked : EnvelopesLinked (before ++ block :: next :: rest))
    -- The response follows the rule while the block is the head and its node is full.
    (follows : FollowsEnvelopeServeRule config servedFork
      { earliestAvailableSlot := earliest, blocks := before ++ [block], headStatus := .full }
      request envelopes)
    -- The response has the envelope that the node holds for the block.
    (held : block.envelope = some last) (mem : last ∈ envelopes)
    -- The bid of `next` does not build on the payload of the block.
    (empty : next.parentBlockHash ≠ block.blockHash) :
    -- The response is valid for the request.
    isValidExecutionPayloadEnvelopesByRangeResponse config servedFork request envelopes = true ∧
      -- It does not follow the rule once `next` is in the chain.
      ¬ FollowsEnvelopeServeRule config servedFork
        { earliestAvailableSlot := earliest, blocks := before ++ block :: next :: rest,
          headStatus := status } request envelopes := by
  have shorter : before ++ [block] <+: before ++ block :: next :: rest :=
    ⟨next :: rest, by simp⟩
  refine ⟨isValidExecutionPayloadEnvelopesByRangeResponse_of_follows
    ⟨linked.ascending.sublist shorter.sublist, linked.built.infix shorter.isInfix,
      fun b inB => linked.matching b (shorter.subset inB)⟩ follows, fun later => ?_⟩
  exact not_mem_of_follows_of_next linked rfl empty later
    (linked.matching block (by simp) last held).2.1 mem

end Envelopes

/-! ## The earliest available slot of a status -/

/-- A node never gives an earliest available slot below the slot of its earliest block. -/
theorem le_advertisedEarliestSlot (blockEarliest sidecarEarliest retentionStart : Slot) :
    blockEarliest ≤ advertisedEarliestSlot blockEarliest sidecarEarliest retentionStart := by
  unfold advertisedEarliestSlot
  split
  · rename_i both
    exact UInt64.le_trans both.1 (UInt64.le_of_lt both.2)
  · exact UInt64.le_refl _

/-- A node that serves all sidecars of the retention period gives the slot of its earliest block. -/
theorem advertisedEarliestSlot_of_le {blockEarliest sidecarEarliest retentionStart : Slot}
    (sidecars : sidecarEarliest ≤ retentionStart) :
    advertisedEarliestSlot blockEarliest sidecarEarliest retentionStart = blockEarliest := by
  have notLt : ¬ retentionStart < sidecarEarliest := UInt64.not_lt.mpr sidecars
  simp [advertisedEarliestSlot, notLt]

/-- A request from the earliest available slot of the status of a node gets blocks.

The node holds its blocks from the slot of its earliest block. -/
theorem serveBlocksByRange_of_advertised {config : Config} {fork : Base.Fork}
    {history : BlockHistory} {request : BeaconBlocksByRangeRequest}
    {sidecarEarliest retentionStart : Slot}
    (from_ : advertisedEarliestSlot history.earliestAvailableSlot sidecarEarliest retentionStart ≤
      request.startSlot) :
    serveBlocksByRange config fork history request ≠ .resourceUnavailable := by
  rw [Ne, serveBlocksByRange_eq_resourceUnavailable_iff]
  exact UInt64.not_lt.mpr (UInt64.le_trans (le_advertisedEarliestSlot _ _ _) from_)

/-! ## Backfill in batches -/

/-- A backfill of two batches is the backfill of the newer one, resumed below its oldest block. -/
private theorem backfillBlocks_append {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork}
    (expectedRoot : Root) (childSlot : Slot)
    (newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) :
    -- The backfill of both batches is that of the newer one, then the older one below it.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      (backfillBlocks config checks anchorState expectedRoot childSlot newer).bind
        fun accepted =>
          -- When the newer batch is empty, the older batch starts below the same block.
          (backfillBlocks config checks anchorState
            ((accepted.head?.map (·.parentRoot)).getD expectedRoot)
            ((accepted.head?.map (·.slot)).getD childSlot) older).map (· ++ accepted) := by
  induction newer generalizing expectedRoot childSlot with
  | nil =>
    show _ = Except.map (· ++ []) (backfillBlocks config checks anchorState expectedRoot childSlot
      older)
    cases found : backfillBlocks config checks anchorState expectedRoot childSlot older <;>
      simp [found, Except.map]
  | cons entry rest ih =>
    obtain ⟨_, signed⟩ := entry
    simp only [List.cons_append, backfillBlocks, ih]
    cases backfillBlock config checks anchorState expectedRoot childSlot signed with
    | error => rfl
    | ok block =>
      cases found : backfillBlocks config checks anchorState block.parentRoot block.slot rest with
      | error => simp [found, bind, Except.bind]
      | ok accepted =>
        -- The older batch starts below the oldest block accepted so far.
        cases accepted with
        | nil =>
          cases below :
              backfillBlocks config checks anchorState block.parentRoot block.slot older <;>
            simp [found, below, bind, Except.bind, Except.map, pure, Except.pure]
        | cons oldest more =>
          cases below :
              backfillBlocks config checks anchorState oldest.parentRoot oldest.slot older <;>
            simp [found, below, bind, Except.bind, Except.map, pure, Except.pure]

/-- A rejected batch makes its backfill followed by any older batch fail with the same error. -/
theorem backfillBlocks_append_of_error {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expectedRoot : Root} {childSlot : Slot}
    {newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {err : BackfillError}
    -- The backfill rejects the newer batch with the error `err`.
    (failed : backfillBlocks config checks anchorState expectedRoot childSlot newer = .error err) :
    -- The backfill of the newer batch followed by any older one fails with that error.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      .error err := by
  rw [backfillBlocks_append, failed]
  rfl

/-- After an accepted batch, the backfill goes on below its oldest block, with the next batch. -/
theorem backfillBlocks_append_of_ok {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {expectedRoot : Root} {childSlot : Slot}
    {newer older : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)}
    {oldest : ResponseBlock} {accepted : List ResponseBlock}
    -- The backfill accepts the newer batch, with `oldest` as its oldest block.
    (passed : backfillBlocks config checks anchorState expectedRoot childSlot newer =
      .ok (oldest :: accepted)) :
    -- The backfill of both batches is that of the older one below `oldest`, then the newer one.
    backfillBlocks config checks anchorState expectedRoot childSlot (newer ++ older) =
      (backfillBlocks config checks anchorState oldest.parentRoot oldest.slot older).map
        (· ++ oldest :: accepted) := by
  rw [backfillBlocks_append, passed]
  rfl

/-! ## Serving blocks by range across a backfill -/

/-- Lowering the earliest slot, with blocks added below the old one, changes the answers in a gap.

Those are exactly the answers to the requests that start in the gap.

The gap runs from the new earliest available slot, included, to the old one, excluded. -/
theorem serveBlocksByRange_eq_of_olderPrefix_iff {config : Config} {fork : Base.Fork}
    {old new : BlockHistory} {older : List ResponseBlock}
    -- The later history moves its earliest available slot earlier or leaves it unchanged.
    (lowered : new.earliestAvailableSlot ≤ old.earliestAvailableSlot)
    -- The later history prepends the older blocks to the earlier history.
    (prepended : new.blocks = older ++ old.blocks)
    -- Every prepended block lies strictly below the earliest available slot of the earlier history.
    (strictlyOlder : ∀ block ∈ older, block.slot < old.earliestAvailableSlot)
    -- The range request being served.
    (request : BeaconBlocksByRangeRequest) :
    -- Both histories give the same answer exactly when the start lies outside the gap.
    serveBlocksByRange config fork old request = serveBlocksByRange config fork new request ↔
      request.startSlot < new.earliestAvailableSlot ∨
        old.earliestAvailableSlot ≤ request.startSlot := by
  by_cases below : request.startSlot < old.earliestAvailableSlot
  · rw [serveBlocksByRange_eq_resourceUnavailable_iff.mpr below, eq_comm,
      serveBlocksByRange_eq_resourceUnavailable_iff, or_iff_left (UInt64.not_le.mpr below)]
  · have avail := UInt64.not_lt.mp below
    have present := UInt64.not_lt.mpr (UInt64.le_trans lowered avail)
    have gone : older.dropWhile (fun block => block.slot < request.startSlot) = [] :=
      List.dropWhile_eq_nil_iff.mpr fun block mem =>
        decide_eq_true (UInt64.lt_of_lt_of_le (strictlyOlder block mem) avail)
    refine iff_of_true ?_ (Or.inr avail)
    simp only [serveBlocksByRange, below, present, ↓reduceIte, prepended, List.dropWhile_append,
      gone, List.isEmpty_nil]

end EthLib.Consensus.Proofs.ReqResp.Serving
