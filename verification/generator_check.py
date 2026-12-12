"""Independently compare the streaming generator against the four-set definition."""
from itertools import zip_longest
from construct import deadlines


def check(k, A, B, C):
    L = max(A+B+C)
    m = k*L
    c = 3000*k*m
    T = k*c
    U = T-c-36*m
    W = 2*(T-c+36*m*(k-1))
    S = (T//2-(k//2)*m)//k
    pad = [2*L+i for i in range(1,m-len(A)+1)]
    X = [c+36*m+1-6*a for a in A+pad]
    Y = [U+30*m-6*b for b in B+pad]
    Z = [T+30*m+1-6*z for z in C+[2*i for i in pad]]
    masks = bytearray(W+1)
    for d in range(S+1,2*S+1):
        masks[d] = 1
    for x in X:
        masks[x] = 1
    masks[T//2+1:] = bytes([1])*(W-T//2)
    for j in range(1,k-1):
        if j*c > T//2:
            for d in range(j*c-m+1,j*c+1):
                masks[d] = 0
    for d in Y+Z:
        masks[d] = 0
    for d in range(T//2+1,T+1):
        if masks[d]:
            for hit in (2*d, 3*d-int(d%2==0)):
                if hit<=W:
                    masks[hit] = 0
    n = 0
    raw = (i for i,b in enumerate(masks) if b)
    for d,expected in zip_longest(deadlines(k,A,B,C),raw):
        assert d == expected
        n += 1
    assert 5*W < 12*n and n < 2*k*(S+1) and n < 6000*k**3*L
    print('generator k',k,'L',L,'deadlines',n,'exact match')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for i in (4,5,6,7,8,9):
        check(i,[1],[1],[2])
    check(4,[1,2],[2,1],[5,1])
    check(5,[1,2],[2,1],[2,4])
