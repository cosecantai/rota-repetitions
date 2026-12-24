"""Verify local integer generators on small represented matroids (Python 3.9+).

Row i starts with r_i. Occurrences are addressed by pairs (row, position).
The determinant check is independent of the graph selection. No packages.
"""

from collections import defaultdict, Counter
from itertools import combinations, product
from random import Random


def rank(cols, p):
    pivot = {}
    for c in cols:
        v = list(c)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivot:
                m = pow(v[j], -1, p)
                pivot[j] = [(a * m) % p for a in v]
                break
            v = [(a - v[j] * b) % p for a, b in zip(v, pivot[j])]
    return len(pivot)


class Forest:
    def __init__(self):
        self.parents = {}

    def find(self, x):
        while x in self.parents:
            x = self.parents[x]
        return x

    def add(self, x, y):
        a, b = self.find(x), self.find(y)
        if a == b:
            return False
        self.parents[a] = b
        return True


def det(A):
    # Exact fraction-free elimination.
    if not A:
        return 1
    n = len(A)
    d = s = 1
    for j in range(n - 1):
        i = next((i for i in range(j, n) if A[i][j]), None)
        if i is None:
            return 0
        if i != j:
            A[j], A[i] = A[i], A[j]
            s *= -1
        a = A[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                y = a * A[i][k] - A[j][k] * A[i][j]
                assert y % d == 0
                A[i][k] = y // d
        d = a
    return s * A[-1][-1]


def supports(rows, k):
    return {
        (i, t): tuple(a for a in range(k) if v[a])
        for i in range(k)
        for t, v in enumerate(rows[i])
        if any(v[:k])
    }


def components(supp):
    f = Forest()
    for S in supp.values():
        for j in S[1:]:
            f.add(S[0], j)
    return {e: f.find(S[0]) for e, S in supp.items()}


def local_bases(rows, p, k, supp):
    byrow = [[e for e in supp if e[0] == i and e[1]] for i in range(k)]
    # Contract the unchanged reference positions.
    for m in range(min(3, k) + 1):
        for I in combinations(range(k), m):
            for T in product(*(byrow[i] for i in I)):
                if rank([[rows[i][t][j] for j in I] for i, t in T], p) == m:
                    yield T


def diff(a, b):
    # Each term is a tuple of (node, coefficient).
    z = defaultdict(int, a)
    for v, c in b:
        z[v] -= c
    return (
        [v for v, c in z.items() if abs(c) == 1]
        if all(abs(c) <= 1 for c in z.values())
        else []
    )


def step(rows, p, k, old, new, chosen, stats):
    oldcomp = components(old)
    y = {e: ("y", oldcomp[e]) for e in old}
    g = defaultdict(dict)
    last = k - 1
    for T in local_bases(rows, p, k, new):
        u = defaultdict(int)
        z = 0
        for i, t in T:
            if i == last:
                z = t
            else:
                u[y.get((i, t), ("x", i, t))] += 1
                u[y[i, 0]] -= 1
        w = tuple(sorted((v, c) for v, c in u.items() if c))
        assert (not w) or sorted(c for v, c in w) == [-1, 1]
        g[z].setdefault(w, T)
    assert set(g) == {t for i, t in new if i == last}
    forest = Forest()
    stats["groups"] += len(g)
    for z, witnesses in g.items():
        first = () if () in witnesses else next(iter(witnesses))
        if z:
            chosen.append(witnesses[first])
        seen = [first]
        todo = set(witnesses) - {first}
        while todo:
            found = False
            for w in list(todo):
                for earlier in seen:
                    edge = diff(w, earlier)
                    if len(edge) == 2:
                        if forest.add(*edge):
                            chosen.append(witnesses[w])
                        seen.append(w)
                        todo.remove(w)
                        found = True
                        break
            assert found, (p, k, rows, z, witnesses)
    comp = components(new)
    # Component-sum equations solve integrally for one nonreference
    # element of row zero in each component except the one containing r_0.
    omit = {
        next(e for e in new if e[0] == 0 and comp[e] == c)
        for c in set(comp.values()) - {comp[0, 0]}
    }
    cols = [e for e in new if e[1] and e not in omit]
    assert len(chosen) == len(cols)
    assert all(all(e in new for e in T) and len(T) <= 3 for T in chosen)
    assert abs(det([[int(e in T) for e in cols] for T in chosen])) == 1
    stats["determinants"] += 1


def check(rows, p, stats):
    k = len(rows)
    assert all(rank(row, p) == k for row in rows)
    old, chosen = {}, []
    for a in range(1, k + 1):
        new = supports(rows, a)
        step(rows, p, a, old, new, chosen, stats)
        old = new
    stats["inputs"] += 1


def standard(n):
    return [tuple(int(j == i) for j in range(n)) for i in range(n)]


def main():
    stats = Counter()
    E = standard(3)
    pts = list(product(range(2), repeat=3))[1:]
    options = [
        [(v, a, b) for a, b in combinations(pts, 2) if rank([v, a, b], 2) == 3]
        for v in E
    ]
    for rows in product(*options):
        check(rows, 2, stats)
    print("All anchored binary rank-three basis rows", dict(stats), flush=True)
    stats = Counter()
    rng = Random(972)
    for n in (2, 3, 4, 5, 6, 7):
        E = standard(n)
        for p in (2, 3, 5):
            for trial in range(30):
                rows = []
                for i in range(n):
                    row = [E[i]]
                    while len(row) < n:
                        # Diverse column densities, including isolated components.
                        a = rng.randrange(1, min(n, 1 + trial % n) + 1)
                        S = rng.sample(range(n), a)
                        x = tuple(
                            rng.randrange(1, p) if j in S else 0 for j in range(n)
                        )
                        if rank(row + [x], p) > len(row):
                            row.append(x)
                    if trial % 3 == 1:
                        row.append(rng.choice(row))
                    if trial % 3 == 2:
                        row.append(tuple(rng.randrange(1, p) for _ in range(n)))
                    rows.append(row)
                check(rows, p, stats)
    print("Random spanning rows over the fields of 2, 3 and 5 elements", dict(stats))


if __name__ == "__main__":
    main()
