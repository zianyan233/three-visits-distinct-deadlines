#!/usr/bin/env python3
"""Independent calendar and tight-cut checks; no floating point, no dependencies."""
from itertools import combinations, chain, permutations, product

from construct import instance


def verify(A, B, C, witness=None):
    m = max(max(A), max(B), max(C))
    table, (x, y, z) = instance(A, B, C, witness)
    X, Y, Z = map(set, (x, y, z))
    assert len(X) == len(Y) == len(Z) == 6*m
    assert sum(X) + sum(Y) == sum(Z)
    assert all(d % 2 for d in X | Z)
    assert all(d % 2 == 0 for d in Y)
    assert min(X) > 462*m and max(X) <= 480*m
    assert min(Y) > 858*m and max(Y) <= 876*m
    assert min(Z) > 1320*m and max(Z) <= 1356*m
    assert len(table) == 1472*m and min(table) == 222*m+1 and max(table) <= 2880*m
    end = 2880*m
    cut = 1320*m
    H = 2574*m
    F = set(range(858*m+1, 960*m+1)).difference(Y)
    def job(d):
        return (222*m < d <= 440*m or d in X or
                (660*m < d <= cut and d not in Y) or
                (cut < d <= cut+36*m and d % 2 and d not in Z))
    for d in range(1, 1716*m+1):
        assert (d in table) == job(d)
    # A common check works even for NO, because the only permitted nominal
    # gap violation lies between a probe's second and third occurrences.
    actual = [0] * (3*len(table)+1)
    due = [0] * (end+1)
    for d, (p, q, r) in table.items():
        assert 0 < p <= d and 0 < q-p <= d and r > q
        if d not in X or witness is not None:
            assert r-q <= d
        for k, t in enumerate((p, q, r), 1):
            assert 0 < t < len(actual) and not actual[t]
            actual[t] = d
            if k*d <= end:
                due[k*d] += 1
    assert all(actual[1:])
    assert len(F) == 96*m and len({d for d in table if d > 1716*m}) == 582*m
    a = 0
    for i, count in enumerate(due):
        a += count
        assert a <= i
        if i in (cut,H) or (i > H and i % 3 == 0):
            assert a == i
        if cut < i <= cut+36*m:
            assert count == (i not in Z)
        if i >= H:
            assert a >= i-1
            if a != i:
                assert i + 1 in table or (i+1)//3 in F
                assert (i+1) % 6 == 0
    for f in F:
        assert actual[f] == f
        if f % 2 == 0:
            assert f-1 in F
    if witness is not None:
        # Decode with no use of the supplied matching.
        left = set()
        right = set()
        targets = set()
        for d in X:
            p, q, r = table[d]
            assert q in Y and r in Z and q+d == r
            a = (480*m+1 - d) // 2
            b = (876*m - q) // 2
            c = (1356*m+1 - r) // 2
            if c <= m:
                assert a+b == c
                left.add(a)
                right.add(b)
                targets.add(c)
        assert left == set(A) and right == set(B) and targets == set(C)
    return len(table)


def main():
    yes = no = strict = jobs = 0
    for n in (1, 2, 3):
        sets = list(combinations(range(1, 7), n))
        for A, B, C in product(sets, repeat=3):
            if sum(A) + sum(B) != sum(C):
                continue
            strict += int(len(set(chain(A, B, C))) == 3*n)
            matches = [v for v in permutations(B)
                       if tuple(sorted(a+b for a, b in zip(A, v))) == C]
            jobs += verify(A, B, C)
            if matches:
                yes += 1
                for v in matches:
                    jobs += verify(A, B, C, v)
            else:
                no += 1
    print('All balanced instances on 1..6, list size 1..3:', yes, 'YES,', no, 'NO,',
          strict, 'pairwise disjoint.')
    print('Total task rows verified:', jobs)
    print('NO inputs checked for cut profile only; the universal reverse implication is not inferred from experiments.')


if __name__ == '__main__':
    main()

