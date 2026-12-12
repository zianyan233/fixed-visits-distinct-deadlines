"""Emit the deadlines of a fixed-visit instance. No matching is supplied.

Input: one JSON object with fields k, A, B, C. Output: one deadline per line.
Example: {"k":4, "A":[1], "B":[1], "C":[2]}
"""
import json
import sys


def deadlines(k, A, B, C):
    if type(k) is not int or k < 4:
        raise ValueError("k must be an integer at least four")
    if not A or len(A) != len(B) or len(A) != len(C):
        raise ValueError("A, B and C must be nonempty, with the same cardinality")
    for seq in (A, B, C):
        if any(type(x) is not int or x < 1 for x in seq):
            raise ValueError("expected positive integers")
        if len(set(seq)) != len(seq):
            raise ValueError("repeated entry within a set")
    if sum(A) + sum(B) != sum(C):
        raise ValueError("the source must be balanced")

    L = max(map(max, (A, B, C)))
    m = k * L
    step = 3000 * k * m
    T = k * step
    S = step // 2 - (k // 2) * L
    U = (k-1) * step - 36*m
    W = 2 * (k-1) * (step + 36*m)
    padding = set(range(2*L + 1, 2*L + m - len(A) + 1))
    X = sorted(step + 36*m + 1 - 6*a for a in set(A) | padding)
    Y = {U + 30*m - 6*b for b in set(B) | padding}
    Z = {T + 30*m + 1 - 6*c for c in set(C) | {2*x for x in padding}}

    def middle(d):
        j = (d + step - 1) // step
        return (T//2 < d <= T and d not in Y and
                not (1 <= j <= k-2 and j*step-d < m))

    yield from range(S+1, 2*S+1)
    yield from X
    yield from (d for d in range(T//2+1, T+1) if middle(d))
    for e in range(T+1, W+1):
        if e in Z or (e % 2 == 0 and middle(e//2)):
            continue
        if e % 6 in (3, 5) and middle((e+2)//3):
            continue
        yield e


if __name__ == "__main__":
    for deadline in deadlines(**json.load(sys.stdin)):
        print(deadline)
