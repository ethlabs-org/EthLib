from math import isqrt
G=10**9; CORE=7168; K=1024; CAP=8192*G
C0=CORE*2048*G
def rnd(x): return x-x%G
def ex(A): return rnd(max(128*G,A//32768))
def co(A): return rnd(A//65536)
def ac(A): return min(256*G,ex(A))
def charges(W,A): return W*(6*ex(A)+4*co(A))+14*CAP+4*(3*G//2)*CORE+G
def ceildiv(a,b): return -(-a//b)
issu=64*(isqrt(2**64)+2)*56//64
# ---- existing definition
def old(cand,W,A,o=None):
    bank=3*CAP; slashable=C0+cand*32*G
    s=(slashable+CAP+W*(ac(A)+co(A)+issu))//4095
    bq=4*2**24
    kept=C0*(bq-min(4*(W*(W+1)//2),bq))//bq
    before=max(0,kept-3*G*CORE-C0//4096-W*ex(A)-W*co(A)-2*CAP) if W<4096 else 0
    disp=(bank+W*ex(A))//2; c=CORE+cand+W*ac(A)//(32*G)
    rt=isqrt(before//2)
    fl=(W*C0*64+W*disp*64*c//K+2*CAP*64*c)//rt if rt else 0
    floor=0 if rt==0 or before//2<fl else before-fl
    r=isqrt(floor)
    m=2**64 if r==0 else min(2**64,(A+c*CAP)*64//r)
    return C0+K*CAP+bank+CAP+W*(ex(A)+ac(A)+co(A))+W*m+s
# ---- tightened
def new(cand,W,A,e=32,parts=False,bank=3*CAP,topk=None,floorfac=1,reb=True):
    topk=K*e*G if topk is None else topk
    Tx=C0+max(cand*32*G,topk+(cand-K)*32*G)
    dep=W*ac(A); con=CAP+W*co(A); band=con*5//4//16 if reb else 0
    cred=dep+con+band
    c=CORE+cand+ceildiv(dep,32*G)
    slash=(Tx+cred+W*issu)//4095
    bq=4*2**24
    lk=bq-min(4*(W*(W+1)//2),bq)
    ent=bank+W*ex(A); disp=ent//3
    # floor over the whole active stake at x: leak, rounding 2 ETH a key, exits, consolidations, initial slashing
    base=Tx*lk//bq-2*G*(cand+CORE)-Tx//4096-W*ex(A)-con
    # penalties: guess with half the base, then check
    def solve(T):
        r=isqrt(T)
        # reward total Rw <= W*64/r*(A+(c/K-1)*O), O=topk+disp+cred+slash+Rw
        a=W*64/r; s=max(c/K,1)-1
        if a*s>=1: return None
        Rw=a*(A+s*(topk+disp+cred+slash))/(1-a*s)
        return Rw
    if base<=0: return None
    Rw=solve(base//2)
    if Rw is None: return None
    T=base-int(Rw)
    if T<base//2: return None
    T=T//floorfac
    Rw=solve(T)
    if Rw is None: return None
    Rw=int(Rw)
    lat=5*G//4*CORE
    tot=C0+topk+lat+ent+cred+Rw+slash
    if parts: return dict(core=C0/G,orbit=topk/G,band=lat/G,entries=ent/G,credits=cred/G,rewards=Rw/G,slash=slash/G,T=T/G,tot=tot/G)
    return tot
def fix(f,cap=(CORE+K)*CAP):
    A=0
    for _ in range(300):
        n=f(A)
        if n is None or n>=cap: return cap
        if n<=A: return A
        A=n
    return A
def window(f):
    lo,hi=1,4000
    while lo<hi:
        m=(lo+hi+1)//2
        if 10*charges(m,fix(lambda A:f(m,A)))<=3*C0: lo=m
        else: hi=m-1
    return lo
def share(W,A): return 100*(C0-charges(W,A))/(3*C0)
if __name__=='__main__':
    for p in (20,19,18,17):
        c=2**p; w=window(lambda W,A:old(c,W,A)); print('old',p,w,fix(lambda A:old(c,w,A))/G)
    for e in (32,2048,8192):
        for p in (20,19,18,17):
            c=2**p; f=lambda W,A:new(c,W,A,e); w=window(f)
            row=[(W,round(fix(lambda A:f(W,A))/G),round(share(W,fix(lambda A:f(W,A))),2)) for W in (860,967)]
            print('new',e,p,w,round(fix(lambda A:f(w,A))/G),row)
    c=2**20
    for W in (641,860,967,1068):
        A=fix(lambda A:new(c,W,A)); print(W,{k:round(v) for k,v in new(c,W,A,parts=True).items()},ex(A)/G,co(A)/G)
