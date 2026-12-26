module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.ReqResp.Validity
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.ReqResp.Serving
import EthLib.Consensus.Proofs.ReqResp.ColumnJoin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.TakeWhile

/-!
# `Consensus.Proofs.ReqResp.Serving`

A node never serves a block below its earliest available slot.

When its blocks are in increasing order of slot, it serves those of the range, up to the limit.

When they also form a chain, its answer is a valid response.

The column sidecars that it serves for a range are a valid response too.

It serves the retained end of a range whose start it has pruned.

A request from the slot that its status gives never gets ResourceUnavailable.

A backfill forms a chain in increasing order of slot up to the anchor block.

Each of its blocks but the genesis block carries the signature of its proposer.

A backfill in batches fails at the first rejected batch, else it goes on below that batch.

Blocks added below the earliest available slot leave the answers from that slot unchanged.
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

/-! ## Serving data columns by range -/

section Columns

variable {config : Config} {currentEpoch : Epoch} {history : ColumnHistory}
  {request : DataColumnSidecarsByRangeRequest preset}

/-- A node holds the requested columns of a block exactly when it holds each such sidecar. -/
theorem holds_iff {block : ResponseBlock} :
    -- The node holds the requested columns of the block.
    history.holds request block = true ↔
      -- It holds the sidecar of the block at each requested index below the number of columns.
      ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS →
        { slot := block.slot, blockRoot := block.root, index } ∈ history.sidecars := by
  rw [ColumnHistory.holds, Array.all_eq_true']
  simp [← UInt64.not_lt, imp_iff_not_or]

/-- The requested blocks are the blocks with blobs of the chain in the requested slots. -/
theorem mem_requestedBlocks_iff {block : ResponseBlock} :
    -- The block is a requested one.
    block ∈ history.requestedBlocks request ↔
      -- It is a block with blobs of the chain.
      block ∈ history.blobBlocks ∧
      -- It lies in the requested slots.
      request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat := by
  rw [ColumnHistory.requestedBlocks, List.mem_filter, decide_eq_true_iff, InCountRange]

/-- The serve range runs from the later of `e - m` and `FULU_FORK_EPOCH` to the current epoch `e`.

Here `m` is `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS`, and the difference stops at 0. -/
theorem inDataColumnServeRange_iff {epoch : Epoch} :
    -- The epoch is in the serve range.
    inDataColumnServeRange config currentEpoch epoch = true ↔
      -- It is not before the range, in natural numbers.
      max (currentEpoch.toNat - config.MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS.toNat)
        config.FULU_FORK_EPOCH.toNat ≤ epoch.toNat ∧
      -- It is not after the current epoch.
      epoch.toNat ≤ currentEpoch.toNat := by
  simp only [inDataColumnServeRange, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    Uint64.toNat_saturatingSub]
  omega

/-- A block can be served exactly when it has blobs, is requested, and its columns are held. -/
theorem mem_servableBlocks_iff {block : ResponseBlock} :
    -- The node can serve the block.
    block ∈ history.servableBlocks request ↔
      -- It is a block with blobs of the chain.
      block ∈ history.blobBlocks ∧
      -- It lies in the requested slots.
      (request.startSlot.toNat ≤ block.slot.toNat ∧
        block.slot.toNat < request.startSlot.toNat + request.count.toNat) ∧
      -- The node holds each of its requested columns.
      ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS →
        { slot := block.slot, blockRoot := block.root, index } ∈ history.sidecars := by
  rw [ColumnHistory.servableBlocks, List.mem_filter, holds_iff, ColumnHistory.requestedBlocks,
    List.mem_filter, decide_eq_true_iff, InCountRange, and_assoc]

/-- The requested column indices below the number of columns, as `requestedColumnSidecars` reads. -/
private theorem mem_requestedColumns {index : UInt64} :
    index ∈ ((List.range preset.NUMBER_OF_COLUMNS.toNat).map UInt64.ofNat).filter
        request.columns.data.contains ↔
      index < preset.NUMBER_OF_COLUMNS ∧ index ∈ request.columns.data := by
  rw [List.mem_filter, Array.contains_iff_mem, and_congr_left_iff]
  intro _
  rw [List.mem_map, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨n, small, rfl⟩
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (List.mem_range.mp small)
  · exact fun small => ⟨index.toNat, List.mem_range.mpr small, UInt64.ofNat_toNat⟩

/-- The requested sidecars of some blocks are their sidecars at the requested columns. -/
theorem mem_requestedColumnSidecars_iff {blocks : List ResponseBlock} {sidecar : ResponseSidecar} :
    -- The sidecar is one of the requested sidecars of the blocks.
    sidecar ∈ requestedColumnSidecars request blocks ↔
      -- Its index is below the number of columns.
      sidecar.index < preset.NUMBER_OF_COLUMNS ∧
      -- Its index is a requested column.
      sidecar.index ∈ request.columns.data ∧
      -- It has the slot and the root of one of the blocks.
      ∃ block ∈ blocks, sidecar.slot = block.slot ∧ sidecar.blockRoot = block.root := by
  simp only [requestedColumnSidecars, List.mem_flatMap, List.mem_map, mem_requestedColumns]
  constructor
  · rintro ⟨block, mem, index, ⟨small, requested⟩, rfl⟩
    exact ⟨small, requested, block, mem, rfl, rfl⟩
  · rintro ⟨small, requested, block, mem, slot, root⟩
    exact ⟨block, mem, sidecar.index, ⟨small, requested⟩, by rw [← slot, ← root]⟩

/-- The indices that `requestedColumnSidecars` reads are in strictly increasing order. -/
private theorem pairwise_requestedColumns :
    (((List.range preset.NUMBER_OF_COLUMNS.toNat).map UInt64.ofNat).filter
      request.columns.data.contains).Pairwise (· < ·) := by
  refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem
    fun {a b} _ inB less => ?_)).filter _
  have small := Nat.lt_trans (List.mem_range.mp inB) preset.NUMBER_OF_COLUMNS.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans less small),
    UInt64.toNat_ofNat_of_lt' small]
  exact less

/-- The requested sidecars of blocks in order of slot are those of the join of these blocks. -/
private theorem requestedColumnSidecars_eq_join {blocks : List ResponseBlock}
    (bounded : ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS) :
    requestedColumnSidecars request blocks =
      ColumnJoin.joinColumnSidecars request (blocks.map fun block => (block.slot, block.root)) := by
  -- Both sides list the requested columns once each, in increasing order.
  have columns : ((List.range preset.NUMBER_OF_COLUMNS.toNat).map UInt64.ofNat).filter
      request.columns.data.contains =
        request.columns.data.toList.dedup.mergeSort (fun i j => decide (i ≤ j)) := by
    have ordered := pairwise_requestedColumns (request := request)
    have sorted := List.pairwise_mergeSort (le := fun i j : UInt64 => decide (i ≤ j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => UInt64.le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total)
      request.columns.data.toList.dedup
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => UInt64.le_antisymm)
      (ordered.imp UInt64.le_of_lt) (sorted.imp fun h => of_decide_eq_true h) ?_
    refine (List.perm_ext_iff_of_nodup (ordered.imp UInt64.ne_of_lt)
      ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _))).mpr fun index => ?_
    rw [mem_requestedColumns, (List.mergeSort_perm _ _).mem_iff, List.mem_dedup,
      Array.mem_toList_iff]
    exact ⟨fun h => h.2, fun h => ⟨bounded index h, h⟩⟩
  simp only [requestedColumnSidecars, ColumnJoin.joinColumnSidecars, columns, List.flatMap,
    List.map_map, Function.comp_def]

/-- The blocks that a node can serve are in increasing order of slot, as its blocks are. -/
theorem pairwise_servableBlocks
    -- The blocks with blobs are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blobBlocks = true) :
    -- So are the blocks that the node can serve.
    (history.servableBlocks request).Pairwise (fun a b => a.slot < b.slot) :=
  ((Validity.pairwise_of_slotsAscending ascending).filter _).filter _

/-- The requested sidecars of blocks in order of slot are in order of slot, then of column. -/
theorem pairwise_requestedColumnSidecars {blocks : List ResponseBlock}
    -- The blocks are in strictly increasing order of slot.
    (ordered : blocks.Pairwise (fun a b => a.slot < b.slot)) :
    -- Each sidecar comes before each later one.
    (requestedColumnSidecars request blocks).Pairwise ResponseSidecar.Before := by
  refine List.pairwise_flatMap.mpr ⟨fun block _ => ?_, ordered.imp fun {a b} less => ?_⟩
  · exact List.pairwise_map.mpr (pairwise_requestedColumns.imp fun less => .inr ⟨rfl, rfl, less⟩)
  · intro first inFirst second inSecond
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp inFirst
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp inSecond
    exact .inl less

/-- The requested sidecars of some blocks are at most as many as the columns of these blocks. -/
private theorem length_requestedColumnSidecars_le {blocks : List ResponseBlock} :
    (requestedColumnSidecars request blocks).length ≤
      blocks.length * preset.NUMBER_OF_COLUMNS.toNat := by
  have columns := List.length_filter_le request.columns.data.contains
    ((List.range preset.NUMBER_OF_COLUMNS.toNat).map UInt64.ofNat)
  rw [List.length_map, List.length_range] at columns
  induction blocks with
  | nil => simp [requestedColumnSidecars]
  | cons block rest ih =>
    simp only [requestedColumnSidecars, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    omega

/-- An empty response passes the requester check for column sidecars by range. -/
private theorem isValidDataColumnSidecarsByRangeResponse_nil :
    isValidDataColumnSidecarsByRangeResponse preset config request [] = true := by
  have none : ResponseSidecar.groupBySlot [] = [] := rfl
  simp [Validity.isValidDataColumnSidecarsByRangeResponse_iff, none]

/-- **A response that follows the server rule for column sidecars passes the requester check.** -/
theorem isValidDataColumnSidecarsByRangeResponse_of_follows {sidecars : List ResponseSidecar}
    -- The blocks with blobs are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blobBlocks = true)
    -- Each requested index is below the number of columns.
    (bounded : ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS)
    -- The list of sidecars follows the server rule.
    (follows : FollowsDataColumnServeRule config history request sidecars) :
    -- It is a valid response to the request.
    isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true := by
  obtain ⟨blocks, part, -, rfl, fits⟩ := follows
  -- With no block or no requested column, the response is empty.
  rcases blocks.eq_nil_or_concat with rfl | ⟨init, last, rfl⟩
  · exact isValidDataColumnSidecarsByRangeResponse_nil
  by_cases some : ∃ index, index ∈ request.columns.data
  · obtain ⟨index, requested⟩ := some
    rw [requestedColumnSidecars_eq_join bounded] at fits ⊢
    refine ColumnJoin.isValidDataColumnSidecarsByRangeResponse_joinColumnSidecars ?_ requested ?_
      bounded fits
    · exact List.pairwise_map.mpr ((pairwise_servableBlocks ascending).sublist part)
    · intro key mem
      obtain ⟨block, inBlocks, rfl⟩ := List.mem_map.mp mem
      exact (mem_servableBlocks_iff.mp (part.subset inBlocks)).2.1
  · have empty : requestedColumnSidecars request (init ++ [last]) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun sidecar mem =>
        some ⟨_, (mem_requestedColumnSidecars_iff.mp mem).2.1⟩
    rw [List.concat_eq_append, empty]
    exact isValidDataColumnSidecarsByRangeResponse_nil

/-- The sidecars that a node serves follow the server rule, when the request limit is positive. -/
theorem follows_serveDataColumnSidecarsByRange {sidecars : List ResponseSidecar}
    -- The request limit is positive.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The node answers the request with the list of sidecars.
    (served : serveDataColumnSidecarsByRange config currentEpoch history request =
      .sidecars sidecars) :
    -- The list follows the server rule.
    FollowsDataColumnServeRule config history request sidecars := by
  unfold serveDataColumnSidecarsByRange at served
  split at served
  · cases served
  cases served
  refine ⟨_, List.take_sublist _ _, ?_, rfl, ?_⟩
  · rw [List.head?_take, ite_eq_right (Nat.pos_iff_ne_zero.mp positive)]
  · exact Nat.le_trans length_requestedColumnSidecars_le
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))

/-- **The sidecars that a node serves for a range pass the requester check.** -/
theorem isValidDataColumnSidecarsByRangeResponse_of_serveDataColumnSidecarsByRange
    {sidecars : List ResponseSidecar}
    -- The request limit is positive.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The blocks with blobs are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blobBlocks = true)
    -- Each requested index is below the number of columns.
    (bounded : ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS)
    -- The node answers the request with the list of sidecars.
    (served : serveDataColumnSidecarsByRange config currentEpoch history request =
      .sidecars sidecars) :
    -- The list is a valid response to the request.
    isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true :=
  isValidDataColumnSidecarsByRangeResponse_of_follows ascending bounded
    (follows_serveDataColumnSidecarsByRange positive served)

/-- A node answers ResourceUnavailable exactly when it can serve no requested block and owes one.

It owes a requested block with blobs in the epochs that it must serve. -/
theorem serveDataColumnSidecarsByRange_eq_resourceUnavailable_iff :
    -- The node answers with the error.
    serveDataColumnSidecarsByRange config currentEpoch history request = .resourceUnavailable ↔
      -- The node can serve no requested block.
      history.servableBlocks request = [] ∧
      -- Some requested block with blobs is in the epochs that it must serve.
      ∃ block ∈ history.requestedBlocks request,
        inDataColumnServeRange config currentEpoch (computeEpochAtSlot preset block.slot) =
          true := by
  unfold serveDataColumnSidecarsByRange
  split <;> simp_all

/-- Each sidecar in a response that follows the server rule is one that the node holds. -/
theorem mem_sidecars_of_follows {sidecars : List ResponseSidecar}
    (follows : FollowsDataColumnServeRule config history request sidecars)
    {sidecar : ResponseSidecar} (mem : sidecar ∈ sidecars) : sidecar ∈ history.sidecars := by
  obtain ⟨blocks, part, -, rfl, -⟩ := follows
  obtain ⟨small, requested, block, inBlocks, slot, root⟩ :=
    mem_requestedColumnSidecars_iff.mp mem
  have held := (mem_servableBlocks_iff.mp (part.subset inBlocks)).2.2 _ requested small
  rwa [← slot, ← root] at held

/-- The strict reading: a node serves the first requested block of which it holds the columns.

Blocks before it whose columns the node has pruned do not end the duty to serve it. -/
theorem serveDataColumnSidecarsByRange_of_head?_servableBlocks {first : ResponseBlock}
    -- The request limit is positive.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The first requested block with blobs whose requested columns the node holds.
    (found : (history.servableBlocks request).head? = some first) :
    -- The node answers with a list of sidecars.
    ∃ sidecars, serveDataColumnSidecarsByRange config currentEpoch history request =
        .sidecars sidecars ∧
      -- The list has each requested column of that block.
      ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS →
        { slot := first.slot, blockRoot := first.root, index } ∈ sidecars := by
  obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp found
  refine ⟨_, by simp only [serveDataColumnSidecarsByRange, eq, List.isEmpty_cons,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl, fun index requested small => ?_⟩
  refine mem_requestedColumnSidecars_iff.mpr
    ⟨small, requested, first, ?_, rfl, rfl⟩
  obtain ⟨limit, eqLimit⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp positive)
  simp [eqLimit]

/-- The loose reading: a node serves the first requested block with blobs, if it holds its columns.

This is the least that the source asks for in either reading. -/
theorem serveDataColumnSidecarsByRange_of_head?_requestedBlocks {first : ResponseBlock}
    -- The request limit is positive.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The first requested block with blobs, whether the node holds its columns or not.
    (found : (history.requestedBlocks request).head? = some first)
    -- The node holds its requested columns.
    (held : history.holds request first = true) :
    -- The node answers with a list of sidecars.
    ∃ sidecars, serveDataColumnSidecarsByRange config currentEpoch history request =
        .sidecars sidecars ∧
      -- The list has each requested column of that block.
      ∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS →
        { slot := first.slot, blockRoot := first.root, index } ∈ sidecars := by
  refine serveDataColumnSidecarsByRange_of_head?_servableBlocks positive ?_
  obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp found
  simp [ColumnHistory.servableBlocks, eq, held]

/-- **A node serves the retained end of a range whose start it has pruned.**

The case of interest is a range that starts before `retainedFrom` and ends after it.

The node then answers with sidecars, and not with ResourceUnavailable.

This is EthLib's strict reading: the source can be read to end the duty to send a block here. -/
theorem serveDataColumnSidecarsByRange_of_pruned {retainedFrom : Slot} {first : ResponseBlock}
    -- The request limit is positive.
    (positive : 0 < config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The node has pruned each sidecar below the slot `retainedFrom`.
    (pruned : ∀ sidecar ∈ history.sidecars, retainedFrom ≤ sidecar.slot)
    -- The request names a column.
    {column : DataAvailability.ColumnIndex} (requested : column ∈ request.columns.data)
    -- That index is below the number of columns.
    (small : column < preset.NUMBER_OF_COLUMNS)
    -- The first requested block with blobs from the slot `retainedFrom` on.
    (found : ((history.requestedBlocks request).filter
      (fun block => decide (retainedFrom ≤ block.slot))).head? = some first)
    -- The node holds its requested columns.
    (held : history.holds request first = true) :
    -- The node answers with a list of sidecars.
    ∃ sidecars, serveDataColumnSidecarsByRange config currentEpoch history request =
        .sidecars sidecars ∧
      -- The list has each requested column of that block.
      (∀ index ∈ request.columns.data, index < preset.NUMBER_OF_COLUMNS →
        { slot := first.slot, blockRoot := first.root, index } ∈ sidecars) ∧
      -- It has no sidecar of the pruned part.
      ∀ sidecar ∈ sidecars, retainedFrom ≤ sidecar.slot := by
  -- A block that the node can serve is not in the pruned part.
  have same : history.servableBlocks request =
      ((history.requestedBlocks request).filter
        (fun block => decide (retainedFrom ≤ block.slot))).filter
          (history.holds request) := by
    rw [List.filter_filter, ColumnHistory.servableBlocks]
    refine List.filter_congr fun block _ => ?_
    by_cases holds : history.holds request block = true
    · have late := pruned _ (holds_iff.mp holds column requested small)
      simp [holds, late]
    · simp [holds]
  obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp found
  obtain ⟨sidecars, served, has⟩ :=
    serveDataColumnSidecarsByRange_of_head?_servableBlocks (currentEpoch := currentEpoch)
      positive (by rw [same, eq, List.filter_cons_of_pos held, List.head?_cons])
  exact ⟨sidecars, served, has, fun sidecar mem =>
    pruned _ (mem_sidecars_of_follows (follows_serveDataColumnSidecarsByRange positive served) mem)⟩

/-- A node that can serve some block of a request within the limit sends each one that it can. -/
theorem serveDataColumnSidecarsByRange_eq_of_count_le
    -- The blocks with blobs are in strictly increasing order of slot.
    (ascending : ResponseBlock.slotsAscending history.blobBlocks = true)
    -- The requested slot count does not exceed the request limit.
    (within : request.count.toNat ≤ config.MAX_REQUEST_BLOCKS_DENEB.toNat)
    -- The node can serve some requested block.
    (some : history.servableBlocks request ≠ []) :
    -- The node sends the requested columns of every block that it can serve.
    serveDataColumnSidecarsByRange config currentEpoch history request =
      .sidecars (requestedColumnSidecars request (history.servableBlocks request)) := by
  have short := length_le_sub_of_pairwise_lt (fun block : ResponseBlock => block.slot.toNat) _
    request.startSlot.toNat (request.startSlot.toNat + request.count.toNat)
    ((pairwise_servableBlocks (request := request) ascending).imp UInt64.lt_iff_toNat_lt.mp)
    (fun block mem => (mem_servableBlocks_iff.mp mem).2.1)
  have nonempty : (history.servableBlocks request).isEmpty = false := by simpa using some
  simp only [serveDataColumnSidecarsByRange, nonempty, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  rw [List.take_of_length_le (by omega)]

end Columns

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
