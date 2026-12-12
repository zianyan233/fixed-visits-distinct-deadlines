"""Exact rational tail certificate. Uses only integer and fraction arithmetic."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit('Run without -O')

ROWS = ((2,3,0,18,1),(3,4,0,18,1),(4,5,0,9,1),(5,6,0,6,2),
        (5,6,2,3,1),(6,7,0,3,1),(7,8,2,1,1),(7,8,6,2,2))

def chord(q):
    terms=F()
    for a,b,p,k,c in ROWS:
        lo,hi=(q+p)//b,(q+p)//a
        assert 1<=lo<=hi
        H=F((hi-lo)*(hi+lo+1),2*hi*(lo+1))
        terms+=F(k,18)*H
    return terms

def certificate():
    for a,b,p,w,c in ROWS:
        assert a+1==b and (p==0 or p<=2*a-8)
    assert sum(c for a,b,p,w,c in ROWS)==10
    high=sum(F(w,36)*(F(b,a)-F(a,b)) for a,b,p,w,c in ROWS)
    corr=sum(F(w*b,18) for a,b,p,w,c in ROWS)
    assert high==F(9683,10080) and corr==15
    assert high+corr/500<F(199,200)
    m=max((chord(q),q) for q in range(8,500))
    assert m==(F(934,945),19) and m[0]<F(199,200)
    print('chord q=8..499:',m[0], 'at',m[1])
    print('chord q>=500:',high,'+',corr,'/ q <=',high+corr/500)

if __name__=='__main__':
    certificate()
