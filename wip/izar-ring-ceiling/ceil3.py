import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ceil import ex,co,ac,charges,share,G,CAP,C0,CORE,K
from math import isqrt
ROOM=(CORE+K)*CAP
def seen(c,seat,**k):
    o=dict(ring=C0+K*seat*G,seats=K*seat*G,held=2*K*seat*G,registry=C0+K*seat*G+(c-K)*32*G,count=CORE+c,drawable=CORE+c,bank=3*CAP,dep=0,queued=lambda W:0,landing=261,core=C0,con=0,back=0,score=0,hu=(c+K-1)//K)
    o['steady']=o['registry']; o.update(k); return o
def parts(o,W,A):
    F=64; q=4095; ent=o['bank']+W*ex(A); landed=o['con']+CAP+max(0,W+1-o['landing'])*co(A); left=o['con']+CAP+W*co(A)
    fund=o['dep']+W*256*G+o['queued'](W)+landed+64*max(0,W-256)*(5*G//4)+o.get('surplus',0)
    up=max(1,o['hu'],(o['drawable']+(o['dep']+W*256*G)//(32*G)+K-1)//K)
    B=o['registry']+fund; orb=o['seats']+ent//2+K*5*G//4+fund; al=(W+2)*F*up; xt=(W+2)*F*(up-1); cut=al+al//(q-1)+1
    def paid(r): return 2**64 if r<=cut else ((W+2)*F*B+xt*orb+2*F*(up-1)*o['held']+al*(B//(q-1)+1))//(r-cut)
    sl=lambda r:(B+paid(r))//(q-1)
    D=4*2**24; leak=min(D,W*o['score']+4*(W*(W+1)//2))
    kept=0 if 4096<=W else max(0,o['steady']-o.get('steadyEff',o['steady'])*leak//D-2*G*o['count']-o['back']-W*ex(A)-left)
    r=isqrt(kept//4); lost=paid(r)+sl(r); T=0 if r<=cut or kept//2<lost else kept//4
    r=isqrt(T); return dict(ring=o['ring'],band=5*G//4*CORE,entries=ent,funded=fund,slash=sl(r),paid=paid(r)),T
def g(o,W,A):
    d=parts(o,W,A)[0]; return d['ring']+d['band']+d['entries']+d['funded']+min(2**64,d['slash']+d['paid'])
def fix(o,W):
    A=0
    while True:
        n=min(ROOM,g(o,W,A))
        if n<=A: return A
        A=n
def fits(o,W): return 10*charges(W,fix(o,W))<=3*o['core']
def sh(o,W): return 100*(o['core']-charges(W,fix(o,W)))/(3*o['core'])
def longest(o):
    lo,hi=1,2000
    while lo<hi:
        m=(lo+hi+1)//2
        lo,hi=(m,hi) if fits(o,m) else (lo,m-1)
    return lo
def real(queue=None,**k):
    e=lambda x:int(x*G)
    core=14244362; seats=1890731
    avg=(44670090-core)/671861
    o=dict(ring=e(core+seats),seats=e(seats),held=e(2*K*avg),registry=e(44670090),steady=e(41559499),count=605603,drawable=679071,bank=3*CAP,dep=0,con=0,back=e(95955),score=0,hu=(671861+K-1)//K,core=e(core),queued=queue or (lambda W:360490*G*W//860),landing=10**6)
    o.update(k); return o
if __name__=='__main__':
    def show(n,o):
        w=longest(o); print(f'{n:34s}{w} {fix(o,w)}',[(W,fix(o,W),round(sh(o,W),2)) for W in (860,967)])
    show('mainnet, due part, est. beyond 860',real())
    show('mainnet, whole queue',real(lambda W:1530663*G,landing=261))
    show('mainnet, whole queue, landing far',real(lambda W:1530663*G))
    for s in (32,512,1024,2048): show(f'2^20 seat {s}',seen(2**20,s))
    for p in (19,18,17): show(f'2^{p} seat 32',seen(2**p,32))
    for o,W in ((real(),860),(seen(2**20,32),860)):
        a=fix(o,W); p,T=parts(o,W,a); print({k:v//G for k,v in p.items()},'T',T//G,'A',a//G,'charges',charges(W,a)//G,'exit',ex(a)//G,'cons',co(a)//G)
