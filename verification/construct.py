#!/usr/bin/env python3
"""Construct the instance and a carrying timetable. All arithmetic is integral.
The non-witness mode builds only a nominal timetable for checking counts."""
from itertools import chain


def band(a, b):
    return range(a + 1, b + 1)


def instance(A, B, C, witness=None):
    assert len(A) == len(B) == len(C) > 0
    assert all(min(U) > 0 and len(set(U)) == len(U) for U in (A, B, C))
    assert sum(A) + sum(B) == sum(C)
    if witness is not None:
        assert sorted(witness) == sorted(B)
        assert sorted(a + b for a, b in zip(A, witness)) == sorted(C)
        B = witness
        C = tuple(a + b for a, b in zip(A, witness))
    L = max(max(A), max(B), max(C))
    pad = tuple(2 * L + j for j in band(0, 6 * L - len(A)))
    D, l, U, W = 480 * L, 218 * L, 858 * L, 660 * L
    H, end, h, cut = 3 * U, 6 * D, 18 * L, 2 * W
    X = tuple(D + 1 - 2 * a for a in chain(A, pad))
    Y = tuple(2 * D - 84 * L - 2 * b for b in chain(B, pad))
    Z = tuple(3 * D - 84 * L + 1 - 2 * c for c in chain(C, (2 * j for j in pad)))
    F = set(band(U, 2 * D)) - set(Y)
    J = set(band(2 * D, cut)) | (set(range(cut + 1, cut + 2 * h, 2)) - set(Z))
    rows = {}

    def give(d, p, q, r):
        assert d not in rows
        rows[d] = (p, q, r)

    for i in band(0, l):
        if i <= l - 6 * L:
            u, j = 0, i + 3 * L
        elif i <= l - 3 * L:
            u, j = 3 * L, i - l + 6 * L
        else:
            u, j = 6 * L, i
        give(l + 4 * L + j, i, l + i + u, W - l + i)
    holes = chain(band(2 * l - 6 * L, 2 * l - 3 * L), band(2 * l, 2 * l + 3 * L))
    for x, p, y, z in zip(X, holes, Y, Z, strict=True):
        give(x, p, y, z)
    E = U - W
    for i in band(0, E):
        q = cut + i + min(i, h)
        r = cut + E + h + i if i <= E - h else 4 * D + 2 * (i - E + h) - 1
        give(W + i, W + i, q, r)
    pinned = {3 * f for f in F}
    for f in F:
        give(f, f, 2 * f, 3 * f)
    for j, d in enumerate(sorted(J), 1):
        give(d, d, 2 * d - int(2 * d in pinned), end + j)
    fresh = set(band(2 * U, end))
    fresh.difference_update(chain.from_iterable(rows.values()))
    for j, t in enumerate(sorted(fresh), 1):
        q = end + len(J) + j
        give(t, t, q, q + len(fresh))
    return rows, (X, Y, Z)

