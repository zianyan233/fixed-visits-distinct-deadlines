"""Independent, exact calendar and prefix auditor for the k-visit construction.
No solver and no floating point.  Zero in the owner array means unoccupied.
"""
from array import array
from heapq import merge
from itertools import permutations

if not __debug__:
    raise SystemExit('Run without -O')

def verify(k,abc,match=True):
    assert k>=4
    A,B,C0=map(tuple,zip(*abc))
    assert 1<=min(min(A),min(B),min(C0))
    n=len(A)
    assert all(len(set(a))==n for a in [A,B,C0])
    assert sum(A)+sum(B)==sum(C0)
    assert any({a+b for a,b in zip(A,Bp)}==set(C0) for Bp in permutations(B)) == match
    if match: assert all(a+b==c for a,b,c in abc)
    L=max(A+B+C0); m=k*L
    C=3000*k*m; T=k*C; R=T//4; S=C//2-(k//2)*L
    U=(k-1)*C-36*m; F=(k-1)*(C+36*m); W=2*F
    assert T%4==W%6==U%6==0 and W>3*T//2
    X=[]; Y=[]; Z=[]
    for a,b,c in list(abc)+[(2*L+i,2*L+i,4*L+2*i) for i in range(1,m-n+1)]:
        X.append(C+36*m+1-6*a)
        Y.append(U+30*m-6*b)
        Z.append(T+30*m+1-6*c)
    assert all(len(set(a))==m for a in [X,Y,Z])
    assert sum(X)+sum(Y)==sum(Z)
    assert min(X)>C and (k-1)*max(X)<=F and k*min(X)>T
    assert min(Y)>U and max(Y)<=F and min(Z)>T and max(Z)<=T+30*m
    assert all(y%6==0 for y in Y) and all(z%2 for z in Z)
    jobs=bytearray(W+1); pref=array("I",[0])*(W+1)
    def job(d,kind):
        assert 0<d<=W and jobs[d]==0
        jobs[d]=kind
    def put(d,t):
        assert 0<t<=W and jobs[d]!=0 and pref[t]==0,(d,t,pref[t])
        pref[t]=d
    for j in range(1,S+1):
        job(S+j,1)
        for v in range(1,k+1):
            u=(k+1-v)*m
            pi=u+j if j<=m else j-m if j<=u+m else j
            rank=(v-1)*S+pi
            put(S+j,rank+m*((rank-1)//(C-m)))
    holes=set(Y)
    for index,(x,y,z) in enumerate(zip(X,Y,Z),1):
        job(x,2)
        for j in range(1,k-1):
            t=j*C-m+index
            put(x,t); holes.add(t)
        put(x,y); put(x,z)
    for d in range(T//2+1,T+1):
        if d in holes: continue
        job(d,3)
        put(d,d)
        if 2*d<=W: put(d,2*d)
        if 3*d<=W: put(d,3*d-int(d%2==0))
    shift=bytearray(W+1)
    ne=0
    for d in range(T+1,W+1):
        if pref[d]: continue
        job(d,4); put(d,d)
        if d%2==0 or (d>6*R and d%6!=1):ne+=1
        elif 5*R<d<=6*R and d%6==1:shift[d]=2
        elif d>7*R:shift[d]=2 if d%18==1 else 6
        assert 2*d-shift[d]*R>2*T
    assert ne<=2*k*m
    assert not any(x==0 for x in pref[1:])
    due=bytearray(W+1)
    N=0
    for d in range(1,W+1):
        if jobs[d]:
            N+=1
            assert T<3*k*d and d<2*T
            for j in range(1,min(k,W//d)+1):
                due[j*d]+=1
    assert N < 6000*k**3*L and N < 2*k*(S+1) and 5*W < 12*N
    assert all(d>S for d in range(W+1) if jobs[d])
    assert sum(due[:T+1])==T
    total=sum(due[:2*U])
    cuts=0
    for t in range(2*U,W+1):
        total+=due[t]
        assert total<=t
        if (t+1)%6:assert total==t;cuts+=1
    del due
    for f in range(U+1,F+1):
        if f not in holes:
            assert jobs[f]==3
            if f%3==0:assert jobs[f-1]==3 and f-1>U and f-1 not in holes
    zs=set(Z)
    for z in range(T+1,T+30*m+1):
        if z not in zs:
            if z%2==0:assert jobs[z//2]==3
            else:assert jobs[z]==4
    # Verify the actual emitted sequence independently of slot formulas.
    t=0; failures=[]
    last=array("I",[0])*(1+W); counts=bytearray(W+1)
    def consume(d):
        nonlocal t
        t+=1
        assert jobs[d] and counts[d]<k
        if t-last[d]>d: failures.append((d,t))
        counts[d]+=1;last[d]=t
    for v in range(1,W+1):consume(pref[v])
    del pref
    def Dtail(j):
        for d in range(max(T//2,W//j)+1,T+1):
            if jobs[d]==3:yield j*d,d
    def Etail(j,p):
        for d in range(T+1,W+1):
            if jobs[d]==4 and shift[d]==p:yield j*d-p*R,d
    streams=[]
    for j in range(2,k+1):
        streams.append(Dtail(j))
        for p in [0,2,6]:streams.append(Etail(j,p))
    prev=(W,0)
    for s,d in merge(*streams):
        assert s>W and prev<(s,d)
        consume(d);prev=(s,d)
    assert t==k*N and all(c==k if jobs[d] else c==0 for d,c in enumerate(counts))
    assert not failures if match else failures and all(d in X and t in zs for d,t in failures)
    print('k',k,'L',L,'match',int(match),'N',N,'slots',t,'cuts',cuts,'extra',ne,'nominal gap failures',len(failures),flush=True)

if __name__=='__main__':
    for k in (4,5,6):verify(k,[(1,1,2)])
    verify(4,[(1,1,1),(2,2,5)],False)
    verify(4,[(1,1,2),(2,2,4)],True)
