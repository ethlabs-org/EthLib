import re
s=open('.amp/in/RingCeilingDraft.lean').read()
R={'Split':'RingSplit','Funded':'RingFunded','Uplifted':'SeatsUplifted','Paid':'WindowPaid','Floored':'TotalFloored'}
def ren(t):
    for a,b in R.items():
        t=re.sub(r'\b(def |: |`)'+a+r'\b(?= \(config| config checks preset|`)',lambda m:m.group(1)+b,t)
    return t
cut=s.index("/-- `TailCeiling` of `WindowExits`, copied"); 
defs=s[:s.rindex("namespace EthLib.Consensus.DirectSafety",0,cut)]
body=s[s.index("/-- `Bounded` for each part of a run"):s.index("/-- The state of the example. -/")]
old=open('EthLib/Consensus/Proofs/StakeGrowth.lean').read()
c=old[old.index("/-! ## The two cases of the ceiling -/"):old.rindex("end EthLib.Consensus")]
c=c.replace("stakeCeiling","ringCeiling").replace("stakeGrowth","ringGrowth").replace("ringCapacity","ringRoom").replace("StakeObserved","StakeSeen").replace("growthIter","ringIter").replace("ring capacity","room of the ring")
c=c.replace("ringGrowth_mono config preset o W below\n      (","ringGrowth_mono (config := config) (preset := preset) (o := o) (W := W) below\n      (")
defs=defs.rstrip(); assert defs.endswith("end EthLib.Consensus.DirectSafety"); defs=defs[:-len("end EthLib.Consensus.DirectSafety")]+c+"end EthLib.Consensus.DirectSafety\n"
head='''
/-!
# What the attesting stake of a window can reach, read from its first state

From Izar the churn limits read the stake of the attesting set, the core and the orbit.

This module reads, at a state `x`, what bounds that stake over the next `W` epochs.

The orbit counts at the largest reserves that `x` leaves to the draw, not at 8,192 ETH a seat.

`ringCeiling` is the least stake that this growth does not pass.

**It is not a bound on a run yet.** `RingCeiling` states the parts that would make it one.
-/
'''
defs=defs.replace("\n@[expose] public section",head+"\n@[expose] public section",1)
open('EthLib/Consensus/Proofs/RingGrowth.lean','w').write(defs)
rc='''module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.StakeCeiling
public import EthLib.Consensus.Proofs.RingGrowth

/-!
# The parts of the ceiling on the attesting stake

`ringCeiling` bounds the attesting stake of a window if six facts about runs hold.

This module states them as propositions.

**None of them is proved here.**

- `RingSplit`: the ring's stake is the ring at `x`, what entered and what was credited.
- `RingFunded`: what the ring's members were credited.
- `SeatsUplifted`: the candidates per orbit seat.
- `WindowPaid`: the rewards and the whistleblower payments.
- `TotalFloored`: a floor on the total active stake, which the rewards read.

`ringStake_le_growth` derives the growth bound from them.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

'''+ren(body).replace("Bounded pre A","TailCeiling pre A").replace("`Bounded` for each","`TailCeiling` for each")+"end EthLib.Consensus.DirectSafety\n"
rc=rc.replace("if six facts about runs hold","if some facts about runs hold")
open('EthLib/Consensus/Proofs/AccountableSafetyPq/RingCeiling.lean','w').write(rc)
# checkable copy
b=s[cut:s.index("/-- `Bounded` for each part of a run")]
ck=rc.replace("public import EthLib.Consensus.Proofs.AccountableSafetyPq.StakeCeiling\n","public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain\n").replace("/-- `TailCeiling` for each",b.replace("Bounded","TailCeiling")+"/-- `TailCeiling` for each",1)
open('EthLib/Consensus/Proofs/RingCheck.lean','w').write(ck)
