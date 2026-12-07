module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64 EpochStage EpochTrace

/-- Room for the extra epochs of one bid. Opening a new epoch resets the available churn. -/
def BookingRoom (earliest first rate carry bid : UInt64) : Prop :=
  let start := max earliest first
  let available := if earliest < start then rate else carry
  available < bid → start.toNat + ((bid.toNat - available.toNat - 1) / rate.toNat + 1) < 2 ^ 64

/-- At an enabled booking the division has a positive divisor. The balance bound covers
both the multiplication and the addition that replenish available churn. -/
theorem booking_total {earliest first rate carry bid floor : UInt64}
    (enabled : floor < rate) (room : BookingRoom earliest first rate carry bid)
    (funded : bid.toNat + rate.toNat ≤ 2 ^ 64) :
    ∃ epoch left, churnQueue earliest first rate carry bid = .ok (epoch, left) := by
  have pos := UInt64.lt_iff_toNat_lt.mp enabled
  unfold BookingRoom at room
  unfold churnQueue
  dsimp only at room ⊢
  generalize max earliest first = start at room ⊢
  generalize (if earliest < start then rate else carry) = available at room ⊢
  split
  · exact ⟨_, _, rfl⟩
  · rename_i excess
    rw [UInt64.le_iff_toNat_le] at excess
    have h := Nat.lt_of_not_ge excess
    have lt := UInt64.lt_iff_toNat_lt.mpr h
    have epochRoom := room lt
    let q := (bid - available - 1) / rate
    have sub := UInt64.toNat_sub_of_le bid available (UInt64.le_iff_toNat_le.mpr h.le)
    have one : (1 : UInt64) ≤ bid - available := by
      rw [UInt64.le_iff_toNat_le, sub]; change 1 ≤ _; omega
    have value : q.toNat = (bid.toNat - available.toNat - 1) / rate.toNat := by
      rw [show q = (bid - available - 1) / rate from rfl, UInt64.toNat_div,
        UInt64.toNat_sub_of_le _ _ one, sub]; rfl
    have nz : rate ≠ 0 := by intro z; subst rate; simp at pos
    have div : divChecked (bid - available - 1) rate = .ok q := by simp [divChecked, nz, q]
    have bounded := Nat.div_mul_le_self (bid.toNat - available.toNat - 1) rate.toNat
    rw [← value] at bounded epochRoom
    have more : (q + 1).toNat = q.toNat + 1 := toNat_add_of_lt (by simp; omega)
    have fit : start.toNat + (q + 1).toNat < 2 ^ 64 := by omega
    have funds : available.toNat + (q + 1).toNat * rate.toNat < 2 ^ 64 := by
      rw [more, Nat.add_mul, Nat.one_mul]; omega
    have mul : (q + 1).toNat * rate.toNat < 2 ^ 64 := by omega
    have add : available.toNat + ((q + 1) * rate).toNat < 2 ^ 64 := by
      rwa [UInt64.toNat_mul, Nat.mod_eq_of_lt mul]
    simp only [div, addChecked_of_lt fit, mulChecked_of_lt mul, addChecked_of_lt add,
      bind, Except.bind, pure, Except.pure]
    exact ⟨_, _, rfl⟩

namespace BookingRoom

/-- The exact intermediate balance bound, needed only when more churn must be bought. -/
def replenishmentFits (earliest first rate carry bid : UInt64) : Prop :=
  let start := max earliest first
  let available := if earliest < start then rate else carry
  available < bid → available.toNat +
    ((bid.toNat - available.toNat - 1) / rate.toNat + 1) * rate.toNat < 2 ^ 64

private theorem bounds_of_ok {earliest first rate carry bid epoch left : UInt64}
    (ok : churnQueue earliest first rate carry bid = .ok (epoch, left)) :
    BookingRoom earliest first rate carry bid ∧ replenishmentFits earliest first rate carry bid := by
  unfold BookingRoom replenishmentFits
  unfold churnQueue at ok
  dsimp only at ok ⊢
  generalize max earliest first = start at ok ⊢
  generalize (if earliest < start then rate else carry) = available at ok ⊢
  by_cases lt : available < bid
  case neg => exact ⟨fun h => (lt h).elim, fun h => (lt h).elim⟩
  have h := UInt64.lt_iff_toNat_lt.mp lt
  have no : ¬ bid ≤ available := by rw [UInt64.le_iff_toNat_le]; omega
  simp only [no, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨q, divided, _, added, product, multiplied, _, summed, _, _⟩ := ok
  have value := (divChecked_ok_iff.mp divided).2
  have diff := UInt64.toNat_sub_of_le bid available (UInt64.le_iff_toNat_le.mpr h.le)
  have one : (1 : UInt64) ≤ bid - available := by
    rw [UInt64.le_iff_toNat_le, diff]; change 1 ≤ _; omega
  rw [UInt64.toNat_sub_of_le _ _ one, diff] at value
  change q.toNat = (bid.toNat - available.toNat - 1) / rate.toNat at value
  have small := Nat.div_le_self (bid.toNat - available.toNat - 1) rate.toNat
  have limit := bid.toNat_lt
  have more : (q + 1).toNat = q.toNat + 1 := toNat_add_of_lt (by simp; omega)
  have sum := (addChecked_ok_iff.mp summed).1
  have room := (addChecked_ok_iff.mp added).1
  rw [more, value] at room
  rw [(mulChecked_ok_iff.mp multiplied).2, more, value] at sum
  exact ⟨fun _ => room, fun _ => sum⟩

/-- A successful queue booking had room for all additional epochs. -/
theorem bookingRoom_of_ok {earliest first rate carry bid epoch left : UInt64}
    (ok : churnQueue earliest first rate carry bid = .ok (epoch, left)) :
    BookingRoom earliest first rate carry bid := (bounds_of_ok ok).1

/-- Successful replenishment implies the intermediate bound before the bid is subtracted. -/
theorem replenishmentFits_of_ok {earliest first rate carry bid epoch left : UInt64}
    (ok : churnQueue earliest first rate carry bid = .ok (epoch, left)) :
    replenishmentFits earliest first rate carry bid := (bounds_of_ok ok).2

/-- A bound on the bid in churns supplies epoch room for any carried balance. -/
theorem of_bid_bound {earliest first rate carry bid : UInt64} {cap : Nat}
    (bounded : bid.toNat ≤ cap)
    (fits : (max earliest first).toNat + cap / rate.toNat + 1 < 2 ^ 64) :
    BookingRoom earliest first rate carry bid := by
  intro _
  have le : bid.toNat - (if earliest < max earliest first then rate else carry).toNat - 1 ≤ cap :=
    by omega
  have := Nat.div_le_div_right (c := rate.toNat) le
  omega

def roomAt (s : BeaconState preset fork) (e : .pectra ≤ fork) (rate bid : UInt64) : Prop :=
  ∀ first, computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first →
    BookingRoom (s.earliestConsolidationEpoch e) first rate (s.consolidationBalanceToConsume e) bid

private theorem roomAt_of_move {s t : BeaconState preset fork} {e : .pectra ≤ fork}
    (ok : moveToActiveValidator rate s e index bid forkEpoch = .ok (t, epoch)) :
    roomAt s e rate bid := by
  intro first h
  simp only [moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨f, hf, ⟨_, _⟩, queue, _⟩ := ok
  rw [h] at hf
  cases hf
  exact bookingRoom_of_ok queue

/-- A guard for the current entry is required before, not after, its transition. -/
def eachAttempt (guard : σ → α → Prop) (step : σ → α → Except ε σ) : σ → List α → Prop
  | _, [] => True
  | s, x :: xs => guard s x ∧ ∀ t, step s x = .ok t → eachAttempt guard step t xs

private theorem eachAttempt_of_fold {σ α ε : Type} {guard : σ → α → Prop} {step : σ → α → Except ε σ}
    (localRoom : ∀ s a t, step s a = .ok t → guard s a) {s t : σ} {xs : List α}
    (ok : xs.foldlM step s = .ok t) : eachAttempt guard step s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u, hu, rest⟩ := bind_ok_iff.mp ok
    refine ⟨localRoom _ _ _ hu, fun v hv => ?_⟩
    rw [hu] at hv
    cases hv
    exact ih rest

def refillRoom (config : Config) (s : BeaconState preset fork) (e : .pectra ≤ fork) : Prop :=
  ∀ rate, getConsolidationChurnLimit config s = .ok rate → preset.MIN_ACTIVATION_BALANCE < rate →
    eachAttempt (fun t entry => roomAt t e rate entry.1.effectiveBalance)
      (fun t (v, i) => do
        let index ← liftArith (ofNatChecked i)
        return (← moveToActiveValidator rate t e index v.effectiveBalance config.PQ_FORK_EPOCH).1)
      s (refillEntries config s)

/-- Every booking attempted by a successful PQ registry refill fits its epoch addition. -/
theorem refillRoom_of_ok {s t : BeaconState preset fork} {config : Config} {e : .pectra ≤ fork}
    (churn : getConsolidationChurnLimit config s = .ok rate)
    (ok : refill config rate s e = .ok t) : refillRoom config s e := by
  intro other computed enabled
  rw [churn] at computed
  cases computed
  have on := UInt64.lt_iff_toNat_lt.mp enabled
  have no : ¬ rate ≤ preset.MIN_ACTIVATION_BALANCE := by rw [UInt64.le_iff_toNat_le]; omega
  simp only [refill, no, ↓reduceIte] at ok
  apply eachAttempt_of_fold (ok := ok)
  intro a entry b step
  obtain ⟨_, _, ⟨_, _⟩, moved, _⟩ := (by simpa only [bind_ok_iff] using step :)
  exact roomAt_of_move moved

def replacementRoom (config : Config) (s : BeaconState preset fork) (e : .pectra ≤ fork)
    (bid : Gwei) : Prop :=
  ∀ rate, getConsolidationChurnLimit config s = .ok rate → preset.MIN_ACTIVATION_BALANCE < rate →
    (replacementTarget s.validators.data (getCurrentEpoch s) bid).isSome → roomAt s e rate bid

/-- A replacement checks room only when its rate and target enable a booking. -/
theorem replacementRoom_of_ok {config : Config} {s : BeaconState preset fork} {e : .pectra ≤ fork}
    (churn : getConsolidationChurnLimit config s = .ok rate)
    (ok : replaceSmallest rate s e index bid path marker = .ok out) : replacementRoom config s e bid := by
  intro other computed enabled target
  rw [churn] at computed
  cases computed
  have on := UInt64.lt_iff_toNat_lt.mp enabled
  have no : ¬ rate ≤ preset.MIN_ACTIVATION_BALANCE := by rw [UInt64.le_iff_toNat_le]; omega
  obtain ⟨⟨old,i⟩, chosen⟩ := Option.isSome_iff_exists.mp target
  simp only [replaceSmallest, no, ↓reduceIte, chosen, bind_ok_iff] at ok
  obtain ⟨⟨_,_⟩, scheduled, _⟩ := ok
  simp only [schedule, bind_ok_iff] at scheduled
  obtain ⟨⟨_,_⟩, moved, _⟩ := scheduled
  exact roomAt_of_move moved

def depositRoom (config : Config) (checks : SignatureChecks) (s : BeaconState preset fork)
    (pq : .pq ≤ fork) (d : PendingDeposit) : Prop :=
  let e : .pectra ≤ fork := Nat.le_trans (by decide) pq
  match s.validators.data.findIdx? (·.pubkey == d.pubkey) with
  | some i => ∀ index, ofNatChecked i = .ok index → ∀ t, increaseBalance s index d.amount = .ok t →
      ∀ v, getValidator t index = .ok v → refillCandidate config.PQ_FORK_EPOCH t v →
      ∀ b, getBalance t index = .ok b → replacementRoom config t e
        (min (roundToIncrement preset b) (getMaxEffectiveBalance preset v))
  | none => PqDepositIdentity.createsValidator config checks d = .ok true →
      ∀ index, getIndexForNewValidator s = .ok index → ∀ t,
      addValidatorToRegistry s d.pubkey d.withdrawalCredentials d.amount = .ok t →
      ∀ v, getValidator t index = .ok v → PqDepositIdentity.mayEnter t (Nat.le_trans (by decide) pq)
        d v.effectiveBalance → replacementRoom config t e v.effectiveBalance

private theorem depositRoom_of_ok {s after : BeaconState preset fork} {pq : .pq ≤ fork}
    (ok : applyPendingDepositPq config checks s pq d = .ok after) : depositRoom config checks s pq d := by
  unfold depositRoom
  dsimp only
  split
  · rename_i i known
    intro index idx t raised v read candidate b balance rate churn enabled target
    cases rep : replaceSmallest rate t (Nat.le_trans (by decide) pq) index
      (min (roundToIncrement preset b) (getMaxEffectiveBalance preset v)) .fromReserve config.PQ_FORK_EPOCH with
    | ok out => exact replacementRoom_of_ok churn rep rate churn enabled target
    | error err => simp [applyPendingDepositPq, known, idx, liftArith, Except.mapError, bind, Except.bind,
        applyTopUp, raised, read, candidate, balance, churn, liftAccessor, rep] at ok
  · rename_i unknown
    intro creates index idx t added v read enters rate churn enabled target
    cases rep : replaceSmallest rate t (Nat.le_trans (by decide) pq) index v.effectiveBalance
      .newValidator config.PQ_FORK_EPOCH with
    | ok out => exact replacementRoom_of_ok churn rep rate churn enabled target
    | error err => simp [applyPendingDepositPq, unknown, creates, idx, added, read, enters, liftAccessor,
        Except.mapError, bind, Except.bind, churn, rep] at ok

def passRoom (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (stop : PendingDeposit → Bool) (next available : UInt64) : BeaconState preset fork →
    Gwei → Nat → List PendingDeposit → Prop
  | _, _, _, [] => True
  | s, processed, count, d :: ds =>
    ¬ (stop d || preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count) →
    ∀ exited withdrawn, depositTargetStatus s next d.pubkey = .ok (exited, withdrawn) →
    if !withdrawn && exited then passRoom config checks pq stop next available s processed (count+1) ds
    else ∀ used, (if withdrawn then pure processed else addChecked processed d.amount) = .ok used →
      (withdrawn || used ≤ available) → depositRoom config checks s pq d ∧
        ∀ t, applyPendingDepositPq config checks s pq d = .ok t →
          passRoom config checks pq stop next available t used (count+1) ds

/-- Every booking attempted by a successful pending-deposit pass had room. -/
theorem passRoom_of_ok {s : BeaconState preset fork} {pq : .pq ≤ fork} {ds : List PendingDeposit}
    {postponed : Array PendingDeposit} {pass : {p : PendingDepositsPass preset fork //
      p.rest.length + p.postponed.size ≤ ds.length + postponed.size}}
    (ok : passPendingDeposits config checks stop nextEpoch available s processed count postponed ds
      (fun t => applyPendingDepositPq config checks t pq) = .ok pass) :
    passRoom config checks pq stop nextEpoch available s processed count ds := by
  induction ds generalizing s processed count postponed with
  | nil => trivial
  | cons d ds ih =>
    intro keep exited withdrawn status
    cases withdrawn <;> cases exited
    all_goals simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    all_goals unfold passPendingDeposits at ok
    all_goals simp only [keep, status, liftAccessor, Except.mapError, bind, Except.bind,
      Bool.false_eq_true, ↓reduceIte] at ok
    case cons.false.true =>
      split at ok <;> try contradiction
      exact ih (by assumption)
    all_goals
      intro used usedOk inRoom
      first | (change Except.ok (ε := ArithError) processed = Except.ok used at usedOk; cases usedOk)
            | (have le : used ≤ available := by simpa using inRoom
               have no : ¬ available < used := by rw [UInt64.lt_iff_toNat_lt]; exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp le)
               simp only [usedOk, liftArith, Except.mapError, no, ↓reduceIte] at ok)
      cases applied : applyPendingDepositPq config checks s pq d with
      | error err => simp [applied] at ok
      | ok t =>
        refine ⟨depositRoom_of_ok applied, ?_⟩
        intro u hu
        cases hu
        rw [applied] at ok
        dsimp only at ok
        split at ok <;> try contradiction
        exact ih (by assumption)

end BookingRoom

open BookingRoom

/-- Candidate extra premise for epoch totality. Earlier stages and earlier entries must reach
the call, but neither the booking being tested nor the rest of the epoch must succeed. -/
def EpochBookingRoom (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, let e : .pectra ≤ fork := Nat.le_trans (by decide) pq
    (∀ s, run (action config checks) (stagesBefore .registry) state = .ok s → ∀ t,
      (List.range s.validators.data.size).foldlM (updateRegistryEntryElectra config 0) s = .ok t →
        refillRoom config t e) ∧
    (∀ s, run (action config checks) (stagesBefore .pendingDeposits) state = .ok s →
      ∀ next rate available slot, addChecked (getCurrentEpoch s) 1 = .ok next →
      depositChurnLimit config s = .ok rate →
      addChecked (s.depositBalanceToConsume e) rate = .ok available →
      computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch = .ok slot →
      passRoom config checks pq (depositWaits s slot) next available s 0 0 (s.pendingDeposits e).data.toList)

/-- Before PQ the queue-room premise has no booking to check. -/
theorem epochBookingRoom_of_before {s : BeaconState preset fork} (before : fork < .pq) :
    EpochBookingRoom config checks s := fun pq => absurd pq (Nat.not_le_of_lt before)

/-- A successful epoch supplies the registry clause on the state after the ordinary registry pass. -/
theorem refillRoom_of_epoch {config : Config} {checks : SignatureChecks} {s t a b : BeaconState preset fork}
    (pq : .pq ≤ fork) (epoch : processEpoch config checks s = .ok t)
    (prior : run (action config checks) (stagesBefore .registry) s = .ok a)
    (updated : (List.range a.validators.data.size).foldlM (updateRegistryEntryElectra config 0) a = .ok b) :
    refillRoom config b (Nat.le_trans (by decide) pq) := by
  obtain ⟨_, _, head, step, _⟩ := processEpoch_cut .registry epoch
  have same := run_ok_iff.mpr head
  rw [prior] at same
  cases same
  simp only [action, processRegistryUpdates, pq, ↓reduceDIte, updated, bind_ok_iff, liftAccessor_ok,
    Except.ok.injEq, exists_eq_left'] at step
  obtain ⟨_, churn, refilled⟩ := step
  exact refillRoom_of_ok churn refilled

/-- Every booking selected on the path through a successful epoch had room when it ran. -/
theorem epochBookingRoom_of_ok {s t : BeaconState preset fork} (ok : processEpoch config checks s = .ok t) :
    EpochBookingRoom config checks s := by
  intro pq
  dsimp only
  refine ⟨fun _ prior _ updated => refillRoom_of_epoch pq ok prior updated, ?_⟩
  intro a prior next rate available slot nextOk rateOk availableOk slotOk
  have e : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, _, head, step, _⟩ := processEpoch_cut .pendingDeposits ok
  have same := run_ok_iff.mpr head
  rw [prior] at same
  cases same
  cases pass : passPendingDeposits config checks (depositWaits a slot) next available a 0 0 #[]
    (a.pendingDeposits e).data.toList (fun x => applyPendingDepositPq config checks x pq) with
  | ok p => exact passRoom_of_ok pass
  | error err => simp [action, e, processPendingDepositsAtFork, pq, processPendingDeposits,
      nextOk, rateOk, availableOk, slotOk, liftArith, liftAccessor, Except.mapError, bind, Except.bind,
      pass] at step

end EthLib.Consensus.PqDeposits
