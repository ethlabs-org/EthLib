p='.amp/in/RingCeilingDraft.lean'; s=open(p).read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
sub('''  /-- The reserves of the sources of the queued consolidations. -/
  queued : Nat
''','''  /-- The reserves of the queued sources that can withdraw within a count of epochs. -/
  queuedBy : Nat → Nat
  /-- The epochs until a consolidation booked from now on can first land. -/
  landing : Nat
''')
sub('''    queued := ((x.state.pendingConsolidations electra).data.toList.map
      fun entry => reserveAt x entry.sourceIndex.toNat).sum
''','''    queuedBy := fun W => (((x.state.pendingConsolidations electra).data.toList.filter fun entry =>
      (x.state.validators.data[entry.sourceIndex.toNat]?).any fun v =>
        decide (v.withdrawableEpoch.toNat ≤ now.toNat + W)).map
      fun entry => reserveAt x entry.sourceIndex.toNat).sum
    landing := max (x.state.earliestConsolidationEpoch electra).toNat
      (now.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - now.toNat
''')
i=s.index("/-- What the consolidations booked in the window carry"); j=s.index("/-- The candidates per orbit seat, at most. -/")
s=s[:i]+'''/-- What the consolidations booked in the window can land in it, at their booked price.

It counts the epochs of the consolidation queue whose sources can withdraw by the end.

A booking before `landing` cannot land, however far ahead the queue reaches. -/
def landedWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.consolidationCarry + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (W + 1 - o.landing) * consolidationChurnAt config preset (UInt64.ofNat A)

/-- What the sources booked in the window can take out of the total, at their booked price.

A source leaves the total at its exit, long before its balance lands. -/
def leftWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.consolidationCarry + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * consolidationChurnAt config preset (UInt64.ofNat A)

/-- What the sources booked in the window rise by after the booking, without a credit.

Each rises by at most the upward band.

A payload names at most a few sources, and one booked too late does not land. -/
def sourceRise (config : Config) (preset : Preset) (W : Nat) : Nat :=
  preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.SLOTS_PER_EPOCH.toNat *
    (W - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * preset.upwardBand

/-- What deposits and consolidations credit in the window, at most, apart from passed rewards. -/
def fundedWithin (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  o.depositCarry + W * depositChurnCap config .pq + o.queuedBy W +
    landedWithin config preset o W A + sourceRise config preset W

'''+s[j:]
sub('''  -- An orbit seat holds an opening reserve, a displaced core member or credits.
  let orbit := o.seats + entriesWithin config preset o W A / 2 + funded
''','''  -- An orbit seat holds an opening reserve, a displaced core member and its band, or credits.
  let orbit := o.seats + entriesWithin config preset o W A / 2 +
    config.ORBIT_SIZE.toNat * preset.upwardBand + funded
''')
sub("      bookedWithin config preset o W A\n","      leftWithin config preset o W A\n")
# monotonicity
i=s.index("theorem bookedWithin_mono"); j=s.index("theorem rewardBase_mono")
s=s[:i]+'''theorem landedWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    landedWithin config preset o W A ≤ landedWithin config preset o W A' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (consolidationChurnAt_mono config (read_le le fits))) _

theorem leftWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    leftWithin config preset o W A ≤ leftWithin config preset o W A' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left W (consolidationChurnAt_mono config (read_le le fits))) _

theorem fundedWithin_mono (le : A ≤ A') (fits : A' < 2 ^ 64) :
    fundedWithin config preset o W A ≤ fundedWithin config preset o W A' :=
  Nat.add_le_add_right (Nat.add_le_add_left (landedWithin_mono le fits) _) _

'''+s[j:]
sub("  have booked := bookedWithin_mono (config := config)","  have left := leftWithin_mono (config := config)")
# arithmetic contracts
i=s.index("/-- What the largest ring can hold. -/")
s=s[:i]+'''/-! ## The arithmetic that the reward and floor parts use -/

/-- **Rewards on earlier rewards.** Two recurrences on what is paid give `paidWithin`.

Attesters earn on their base, on what they were paid and on what slashings paid them.

A slashing pays a fixed share of a stake that the payments can have raised. -/
theorem le_paidWithin_of_recurrence {paid slashed root : Nat} {o : StakeSeen} {W A : Nat}
    (quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1)
    (enough : rootSpend config preset o W < root)
    (rewards : paid * root ≤ earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
        (paid + slashed))
    (slashings : slashed * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) ≤
      o.registry + fundedWithin config preset o W A + paid) :
    paid ≤ paidWithin config preset o W A root ∧
      slashed ≤ slashingWithin config preset o W A root := by
  have first : paid ≤ paidWithin config preset o W A root := by
    unfold paidWithin
    simp only [Nat.not_le.mpr enough, ↓reduceIte]
    rw [Nat.le_div_iff_mul_le (by omega)]
    unfold rootSpend at enough ⊢
    unfold rewardBase
    dsimp only at enough ⊢
    generalize (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W = all
      at rewards enough ⊢
    generalize preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 = q
      at quotient slashings enough ⊢
    generalize o.registry + fundedWithin config preset o W A = B at slashings ⊢
    generalize earned config preset o W A = N at rewards ⊢
    -- The slashed share, rounded up, and its part of the root.
    have share : slashed ≤ B / q + 1 + paid * all.succ / (q * all.succ) := by
      rw [Nat.mul_div_mul_right _ _ (Nat.succ_pos all)]
      have : slashed ≤ (B + paid) / q := (Nat.le_div_iff_mul_le quotient).mpr slashings
      have split : (B + paid) / q ≤ B / q + paid / q + 1 := by
        have hB := Nat.lt_div_mul_add (a := B) quotient
        have hP := Nat.lt_div_mul_add (a := paid) quotient
        refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul quotient).mpr ?_)
        have : (B / q + paid / q + 1).succ * q = B / q * q + paid / q * q + q + q := by ring
        omega
      omega
    rw [Nat.mul_div_mul_right _ _ (Nat.succ_pos all)] at share
    have cost : all * slashed ≤ all * (B / q + 1) + paid * (all / q + 1) := by
      have scaled := Nat.mul_le_mul_left all share
      have inner : all * (paid / q) ≤ paid * (all / q + 1) := by
        have over : all ≤ (all / q + 1) * q := by
          have := Nat.lt_div_mul_add (a := all) quotient
          have : (all / q + 1) * q = all / q * q + q := by ring
          omega
        calc all * (paid / q) ≤ (all / q + 1) * q * (paid / q) := Nat.mul_le_mul_right _ over
          _ = (all / q + 1) * (paid / q * q) := by ring
          _ ≤ (all / q + 1) * paid := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          _ = paid * (all / q + 1) := Nat.mul_comm _ _
      have : all * (B / q + 1 + paid / q) = all * (B / q + 1) + all * (paid / q) := by ring
      omega
    have expand : all * (paid + slashed) = paid * all + all * slashed := by ring
    have total : paid * (all + all / q + 1) = paid * all + paid * (all / q + 1) := by ring
    rw [Nat.mul_sub]
    omega
  refine ⟨first, ?_⟩
  unfold slashingWithin
  rw [Nat.le_div_iff_mul_le quotient]
  omega

/-- **The step of the floor.** If a total misses the kept stake by the priced losses, it holds.

The divisor can be any number from 2 on. -/
theorem totalFloor_le_of_lost {d total : Nat} {o : StakeSeen} {W A : Nat} (two : 2 ≤ d)
    (loss : let root := Nat.sqrt (keptBeforeFlags config preset o W A / d)
      rootSpend config preset o W < root →
        keptBeforeFlags config preset o W A ≤ total + paidWithin config preset o W A root +
          slashingWithin config preset o W A root) :
    totalFloor config preset d o W A ≤ total := by
  unfold totalFloor
  dsimp only at loss ⊢
  split
  · exact Nat.zero_le _
  · rename_i kept
    obtain ⟨enough, half⟩ := not_or.mp kept
    have := loss (Nat.lt_of_not_le enough)
    have := Nat.div_le_div_left two (by omega) (a := keptBeforeFlags config preset o W A)
    omega

'''+s[i:]
# earned part of the reward base
i=s.index("/-- What the rewards of the window are paid on"); j=s.index("/-- What the rewards pass and the proposers pay")
s=s[:i]+'''/-- What the rewards of the window are earned on, before anything the window itself paid. -/
def earned (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  let F := preset.BASE_REWARD_FACTOR.toNat
  let uplift := upliftWithin config preset o W
  let funded := fundedWithin config preset o W A
  -- An orbit seat holds an opening reserve, a displaced core member and its band, or credits.
  let orbit := o.seats + entriesWithin config preset o W A / 2 +
    config.ORBIT_SIZE.toNat * preset.upwardBand + funded
  (W + 2) * F * (o.registry + funded) + (W + 2) * F * (uplift - 1) * orbit +
    2 * F * (uplift - 1) * o.heldOrbits

/-- What the rewards of the window are paid on, before the division by the root. -/
def rewardBase (config : Config) (preset : Preset) (o : StakeSeen) (W A : Nat) : Nat :=
  earned config preset o W A +
    (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
      ((o.registry + fundedWithin config preset o W A) /
        (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) + 1)

'''+s[j:]
sub("  unfold rewardBase\n  dsimp only\n  refine Nat.add_le_add (Nat","  unfold rewardBase earned\n  dsimp only\n  refine Nat.add_le_add (Nat")
# prefix premises
i=s.index("/-- The positions of the attesting set of the current epoch. -/")
s=s[:i]+'''/-- `Bounded` for each part of a run that ends before the run does.

The end is left out, since its bound is what the parts prove.

Every churn that a later total reads was read at such a part. -/
def BoundedBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail → Bounded pre A

/-- The total active stake is at least `T` at each state of a run before its end. -/
def FlooredBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (T : Nat) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat

'''+s[i:]
sub("/-- A statement on each tail from a PQ state of a run from genesis, with bounded churn totals. -/","/-- A statement on each tail from a PQ state of a run from genesis.\n\nIt may assume the ceiling only before the end of the tail. -/")
sub(".ok events → Bounded tail (UInt64.ofNat A) →",".ok events → BoundedBefore tail (UInt64.ofNat A) →")
sub("(bounded : Bounded tail (UInt64.ofNat A))","(bounded : BoundedBefore tail (UInt64.ofNat A))")
i=s.index("    ∀ T, rootSpend config preset o W < Nat.sqrt T →"); j=s.index("      creditsOf .rewards events ≤")
s=s[:i]+"    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →\n"+s[j:]
i=s.index("    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)"); j=s.index("    ∑ i ∈ ringPositions y py, effectiveAt y i ≤",i)
s=s[:i]+'''    (floor : FlooredBefore tail (totalFloor config preset floorDivisor (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)) :
'''+s[j:]
sub('''/-- **S3.** The ring's members gain at most deposits, consolidations and what is newly paid.
''','''/-- **S3.** The ring's members gain at most deposits, consolidations and what is newly paid.

A source moves at most its booked price, the upward band and its own credits since the booking.

Along a chain, each credit goes back to the booking or the credit that paid it.

The booked amounts are read by the epoch of the consolidation queue, not by the time of booking.
''')
# example
sub("  queued := 0\n","  queuedBy := fun _ => 0\n  landing := 261\n")
i=s.index("example : ringGrowth"); j=s.index("/-- `directChargesPqAt` of")
s=s[:i]+"--EX\n"+s[j:]
open(p,'w').write(s)
