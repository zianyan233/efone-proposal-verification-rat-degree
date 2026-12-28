"""Exact finite checks for the proposal rule. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("assertions required")


def val(row, bundle):
    return sum(row[t] for t in bundle)


def trim(row, bundle):
    return val(row, bundle) - max((row[t] for t in bundle), default=0)


def fair_row(row, A, a):
    return all(trim(row, B) <= val(row, A[a]) for B in A)


def ef1(V, A):
    return all(fair_row(row, A, a) for a, row in enumerate(V))


def direct(V, A):
    # Independent deletion-based test, including completeness.
    assert sorted(t for B in A for t in B) == list(range(len(V[0])))
    for a, row in enumerate(V):
        for B in A:
            if B and not any(sum(row[t] for t in B if t != s) <=
                             val(row, A[a]) for s in B):
                return False
    return True


def draft(V, order):
    free = set(range(len(V[0])))
    A = [set() for _ in V]
    for k in range(len(V[0])):
        a = order[k % len(order)]
        g = max(free, key=lambda t: (V[a][t], -t))
        A[a].add(g)
        free.remove(g)
    return A


def order_for(n, j, i):
    return [j] + [a for a in range(n) if a not in (j, i)] + [i]


def rule(V):
    n, m = len(V), len(V[0])
    base = list(range(n))
    w = max(map(max, V))
    senders = [a for a in base if w in V[a]]
    if len(senders) != 1 or sum(x > 0 for x in V[senders[0]]) != 1:
        return draft(V, base)
    j = senders[0]
    z = int(w)
    c = z % (2*n*m*n**m)
    c, b = divmod(c, 2)
    c, i = divmod(c, n)
    c, ell = divmod(c, m)
    if i == j:
        return draft(V, base)
    x = V[i][ell]
    if (1-2*b)*(x - (w-z)*(1+x)) < 0:
        A = [set() for _ in V]
        for t in range(m):
            c, a = divmod(c, n)
            A[a].add(t)
        if ef1(V, A):
            return A
    return draft(V, order_for(n, j, i))


def cycle(edge, a):
    seen = []
    while a not in seen:
        seen.append(a)
        a = edge[a]
    return seen[seen.index(a):]


def repair(V, A, i):
    n, m = len(V), len(V[0])
    free = set()
    steps = loops = rotations = 0
    while not fair_row(V[i], A, i):
        nonempty = [k for k in range(n) if A[k]]
        edge = [max(nonempty, key=lambda k: trim(row, A[k])) for row in V]
        C = cycle(edge, i)
        old = val(V[i], A[i])
        T = A.copy()
        for a in C:
            B = A[edge[a]]
            g = max(B, key=lambda t: (V[a][t], -t))
            free.add(g)
            T[a] = B - {g}
        A = T
        steps += 1
        loops += len(C) == 1
        assert steps <= len(free) <= m and val(V[i], A[i]) >= old
        assert all(a == i or fair_row(row, A, a) for a, row in enumerate(V))
    while free:
        edge = {}
        for k in range(n):
            for a, row in enumerate(V):
                if val(row, A[k]) > val(row, A[a]):
                    edge[k] = a
                    break
        if len(edge) < n:
            a = min(set(range(n)) - set(edge))
            g = min(free)
            A[a].add(g)
            free.remove(g)
        else:
            C = cycle(edge, i)
            T = A.copy()
            for a in C:
                T[edge[a]] = A[a]
            A = T
            rotations += 1
            assert rotations <= m*n*n
        assert ef1(V, A)
    return A, steps, loops, rotations


def signal(V, A, i, ell, x, y, floor_bound):
    n, m = len(V), len(V[0])
    code = sum(a*n**t for a, B in enumerate(A) for t in B)
    c = 2*(i+n*(ell+m*code)) + int(x > y)
    theta = (F(x)/(1+x)+F(y)/(1+y))/2
    return (int(floor_bound)+1)*(2*n*m*n**m) + c + theta


def witness(V, i, j, y, g, ell):
    x = V[i]
    assert x[g] > 0 and x[ell] != y[ell]
    unit = [int(t == g) for t in range(len(x))]
    T = list(V)
    T[j] = unit
    L = T.copy()
    L[i] = y
    B = draft(L, order_for(len(V), j, i))
    assert direct(L, B) and g in B[j]
    assert all(val(r, B[a]) >= val(r, B[i]) for a, r in enumerate(L))
    P = [s.copy() for s in B]
    P[j].remove(g)
    P[i].add(g)
    assert all(a == i or fair_row(r, P, a) for a, r in enumerate(T))
    A, steps, loops, rotations = repair(T, P, i)
    assert direct(T, A)
    assert val(x, A[i]) >= val(x, B[i]) + x[g]
    H = max(max(map(max, T)), max(y))
    w = signal(T, A, i, ell, x[ell], y[ell], H)
    T[j] = L[j] = [w*t for t in unit]
    high, low = rule(T), rule(L)
    assert direct(T, high) and direct(L, low)
    assert high == A and low == B and val(x, high[i]) > val(x, low[i])
    return (1, steps, loops, rotations)


def total(rows):
    return tuple(map(sum, zip(*rows)))


def binary(n, m):
    D = list(product(range(2), repeat=m))
    for x in D[1:]:
        for y in D:
            if x != y:
                ell = next(t for t in range(m) if x[t] != y[t])
                for fixed in product(D, repeat=n-2):
                    for g in range(m):
                        if x[g]:
                            yield witness([x, D[0], *fixed], 0, 1, y, g, ell)


def samples():
    r = Random(7531)
    for _ in range(1200):
        n, m = r.randint(2, 6), r.randint(3, 23)
        i, j = r.sample(range(n), 2)
        V = [[F(r.randrange(9), r.randint(1, 7)) for _ in range(m)]
             for _ in range(n)]
        V[i][0] += 1
        y = [F(r.randrange(9), r.randint(1, 7)) for _ in range(m)]
        ell = r.randrange(m)
        if y[ell] == V[i][ell]:
            y[ell] += F(1, 2**128)
        g = r.choice([t for t in range(m) if V[i][t]])
        yield witness(V, i, j, y, g, ell)


def checks():
    print("counts: witnesses, trimming steps, self trims, completion rotations")
    for n, m in [(2, 4), (2, 6), (3, 3), (3, 4), (4, 2)]:
        print("binary", n, m, total(binary(n, m)))
    print("seeded rational", total(samples()))
    for n in range(2, 7):
        for m in range(1, 11):
            u = [1]+[0]*(m-1)
            witness([[2*t for t in u]] + [[0]*m]*(n-1), 0, n-1, u, 0, 0)
    print("reverse singleton gains: 50")
    w = 96 + F(7, 12)
    assert rule([[1, 1], [w, 0]]) == [{0, 1}, set()]
    assert rule([[2, 1], [w, 0]]) == [{1}, {0}]
    print("two-good example: truth 2, deviation 1")
    # A triggered but unfair proposal, a tied maximum, and a dense sender.
    V = [[1, 1, 1], [0, 0, 0]]
    bad = [set(), set(range(3))]
    w = signal(V, bad, 0, 0, 1, 2, 2)
    V[1] = [0, 0, w]
    assert not direct(V, bad) and rule(V) == draft(V, [1, 0])
    for V in ([[1, 1], [1, 0]], [[1, 1], [2, 3]], [[0], [0]]):
        assert rule(V) == draft(V, [0, 1])
    print("fallback checks passed")


if __name__ == "__main__":
    checks()
