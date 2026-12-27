#!/usr/bin/env python3
"""Standalone integer certificate for the full-cost list-update lower bound.

Run OMP_NUM_THREADS=1 python3 -B verify.py. No files, packages, or solver needed.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"

from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable assertions")

SIZES = (9, 14, 8, 5, 9)
SPLITS = (1, 190, 51, 41, 45)
M = 10**9
# Observed word, target permutation, integer mass.
ROWS = (
    ("4",     "41235", 799400),
    ("43",    "12345",  56770),
    ("43",    "34125",  56770),
    ("425",   "51234", 227010),
    ("4253",  "13524", 293020),
    ("4253",  "21345",  54096),
    ("4253",  "23451", 149086),
    ("42534", "23451",  69874),
    ("42534", "24135",  44919),
    ("42534", "41352",  24955),
    ("4254",  "24513", 145475),
    ("4254",  "45123",  31625),
)


def pairs(n):
    return n*(n-1)//2


def insert(p, x, j):
    k = p.index(x)
    assert 0 <= j <= k
    return p[:j] + x + p[j:k] + p[k+1:]


class Game:
    """States are all permutations. Every matrix row indexes a starting order."""
    def __init__(self, labels, sizes):
        self.labels = labels
        self.w = dict(zip(labels, sizes))
        assert len(labels) == len(sizes) == len(self.w) and min(sizes) > 0
        self.orders = [''.join(p) for p in permutations(labels)]
        self.index = {s: i for i, s in enumerate(self.orders)}
        assert self.orders[0] == labels
        self.dist = [[sum(self.w[x]*self.w[y] for x, y in combinations(p, 2)
                          if q.index(x) > q.index(y)) for q in self.orders]
                     for p in self.orders]
        self.cost = {}
        for x in labels:
            rows = []
            for i, p in enumerate(self.orders):
                before = p[:p.index(x)]
                rows.append([self.dist[i][j] + self.w[x]*sum(
                    self.w[y] for y in before if q.index(y) < q.index(x))
                    for j, q in enumerate(self.orders)])
            self.cost[x] = rows

    def check_transitions(self):
        # Independently optimize pre-access order s, free insertion j,
        # and the paid path to the terminal order q. Also disable free moves.
        count = 0
        for x in self.labels:
            rank = [self.w[x]*sum(self.w[y] for y in s[:s.index(x)])
                    for s in self.orders]
            free = [[self.index[insert(s, x, j)] for j in range(s.index(x)+1)]
                    for s in self.orders]
            for q, distances in enumerate(self.dist):
                via = [a + min(distances[z] for z in zs) for a, zs in zip(rank, free)]
                paid = [a + d for a, d in zip(rank, distances)]
                for p, pre in enumerate(self.dist):
                    exact = min(d+c for d, c in zip(pre, via))
                    assert self.cost[x][p][q] == exact
                    assert min(d+c for d, c in zip(pre, paid)) == exact
                    count += 1
        return count

    def tree(self, leaves, scale=1):
        # Leaves are (word, mass, terminal vector). This is an unnormalized
        # backward recursion. Scale applies to the transition costs only.
        mass = sum(w for s, w, t in leaves)
        val = [sum(w*t[i] for s, w, t in leaves if not s)
               for i in range(len(self.orders))]
        for x in self.labels:
            child = [(s[1:], w, t) for s, w, t in leaves if s.startswith(x)]
            if child:
                m, prices = self.tree(child, scale)
                for i, row in enumerate(self.cost[x]):
                    val[i] += min(scale*m*c+b for c, b in zip(row, prices))
        return mass, val

    def offline(self, s, t):
        costs = self.dist[0]
        for x in s:
            costs = [min(a+b for a, b in zip(col, costs))
                     for col in zip(*self.cost[x])]
        return costs[self.index[t]]

    def solve(self, rows):
        return self.tree([(s, w, self.dist[self.index[t]]) for s, t, w in rows])


def check_bellman(g, expected):
    # Reconstruct the game without Game.tree or its cost matrices. A paid
    # transition minimizes over the order at access. Two distance transforms
    # via adjacent transpositions implement this directly.
    prefixes = {s[:i] for s, _, _ in ROWS for i in range(len(s)+1)}
    orders = g.orders
    edges = {p: [(p[:i]+p[i+1]+p[i]+p[i+2:], g.w[p[i]]*g.w[p[i+1]])
                 for i in range(len(p)-1)] for p in orders}

    def distance_transform(source, mass):
        # Repeated relaxation. A simple shortest Kendall path uses <= 10 edges.
        v = dict(source)
        for _ in range(pairs(len(g.labels))):
            v = {p: min(v[p], min(v[q]+mass*c for q, c in edges[p])) for p in orders}
        assert all(v[p] <= v[q]+mass*c for p in orders for q, c in edges[p])
        return v

    # Compute terminal distances by walking the adjacent-transposition graph.
    distances = {t: distance_transform({p: 0 if p == t else 10**6 for p in orders}, 1)
                 for _, t, _ in ROWS}
    assert all(g.dist[g.index[t]] == [d[p] for p in orders] for t, d in distances.items())
    vectors = {}
    for u in sorted(prefixes, key=len, reverse=True):
        v = {p: sum(w*distances[t][p] for s, t, w in ROWS if s == u) for p in orders}
        for child in prefixes:
            if not child or child[:-1] != u:
                continue
            x = child[-1]
            mass = sum(w for s, _, w in ROWS if s[:len(child)] == child)
            after = distance_transform(vectors[child], mass)
            at_access = {p: after[p]+mass*g.w[x]*sum(g.w[y] for y in p[:p.index(x)])
                         for p in orders}
            before = distance_transform(at_access, mass)
            for p in orders:
                v[p] += before[p]
        vectors[u] = v
    assert len(vectors) == 8
    assert [vectors[""][p] for p in orders] == expected
    print("Adjacent-swap graph replay agrees at every starting order.")


def macro():
    g = Game("12345", SIZES)
    assert g.check_transitions() == 72000
    assert len(ROWS) == 12 and all(w > 0 and set(s) <= set(g.labels)
                                  and t in g.index for s, t, w in ROWS)
    W, values = g.solve(ROWS)
    check_bellman(g, values)
    V = values[0]
    costs = [g.offline(s, t) for s, t, _ in ROWS]
    assert costs == [155, 339, 339, 605, 789, 789, 789, 899, 899, 899, 675, 675]
    O = sum(w*c for (_, _, w), c in zip(ROWS, costs))
    N = tuple(sum(w*s.count(x) for s, _, w in ROWS) for x in g.labels)
    R = tuple(sum(w for s, _, w in ROWS if x in s) for x in g.labels)
    assert (W, V, O, 2*V-3*O) == (1953000, 1411755240, 936417440, 14258160)
    assert N == (0, 1040060, 749490, 2269848, 1040060)
    assert R == (0, 1040060, 749490, 1953000, 1040060)
    # Paid simulation must work for every initial representative permutation.
    assert all(v + W*d >= V for v, d in zip(values, g.dist[0]))
    # Negative control. Giving away the entire leaf changes the value to O.
    assert sum(g.solve([r])[1][0] for r in ROWS) == O < V
    print("All 72000 transitions verified with and without free moves.")
    print("W, V, O, 2V-3O =", W, V, O, 2*V-3*O)
    return W, V, O, N, R


def reset_probe():
    # One or both items visited, with the sign of the actual boundary price.
    g = Game("ab", (1, 1))
    for k, sign in [(1, -1), (2, 1), (2, -1)]:
        leaves = []
        for runs in product((1, 3), repeat=k):
            target, word = g.labels, ""
            for x, r in zip(g.labels, runs):
                word += x*r
                if r == 3:
                    target = insert(target, x, 0)
            leaves.append((word, 1, [sign*d for d in g.dist[g.index[target]]]))
        mass, values = g.tree(leaves)
        means = [F(v, mass) for v in values]
        if k == 1:
            assert means == [0, 1]
        elif sign == 1:
            assert means == [F(3, 2), F(5, 2)]
        else:
            assert means[0] < F(3, 2)  # wrong sign would fail

    # End price is +I on common chunks and -I across chunks. Work backwards,
    # revealing each new offline order at block boundaries. In each block
    # the order determining which items freeze depends on the unseen runs.
    g = Game("abcd", (1,)*4)
    for mask in range(8):
        cuts = [k for k in range(1, 4) if (mask >> (k-1)) & 1]
        def signed_price(p):
            return sum(1 - 2*any(i < k <= j for k in cuts)
                       for i, j in combinations(range(4), 2)
                       if p.index(g.labels[i]) > p.index(g.labels[j]))
        values = [signed_price(p) for p in g.orders]
        denom = 1
        for k in cuts:  # reverse chronological order
            leaves = []
            for runs in product((1, 3), repeat=k):
                target, word = g.labels, ""
                for x, r in zip(g.labels, runs):
                    word += x*r
                    if r == 3:
                        target = insert(target, x, 0)
                rename = str.maketrans(target, g.labels)
                tail = [values[g.index[p.translate(rename)]] for p in g.orders]
                leaves.append((word, 1, tail))
            mass, values = g.tree(leaves, denom)
            denom *= mass
        v = sum(pairs(k) for k in cuts)
        assert all(2*z >= denom*(3*v+2*d) for z, d in zip(values, g.dist[0]))
    print("Reset signs checked on both pair orientations and all 8 four-item partitions.")


def sweep_probe():
    # Exact small expanded game, including all interleavings and paid responses.
    # Test both a stop/continuation fork and a repeated group.
    groups = dict(zip("12", ("ab", "cd")))
    big = Game("abcd", (1,)*4)
    small = Game("12", (2, 2))
    def expand(s, reverse=""):
        return ''.join(groups[x][::-1] if x in reverse else groups[x] for x in s)
    for rows in [(("2","21",2), ("2","12",1), ("21","21",1)),
                 (("2","21",1), ("212","12",2), ("212","21",1))]:
        W, V = small.solve(rows)
        leaves = []
        for s, t, w in rows:
            for bits in product((0, 1), repeat=2):
                rev = ''.join(x for x, bit in zip("12", bits) if bit and x in s)
                leaves.append((expand(s), expand(t, rev), w))
                assert big.offline(expand(s), expand(t, rev)) <= small.offline(s, t)+len(s)
        mass, vals = big.solve(leaves)
        assert mass == 4*W
        assert vals[0] == 4*V[0]+sum(w*(4*len(s)+2*len(set(s))) for s, _, w in rows)
        for p, val in zip(big.orders, vals):
            cross = sum(p.index(x) > p.index(y) for x in "ab" for y in "cd")
            untouched = sum(w for s, _, w in rows for x in "12"
                            if x not in s and p.index(groups[x][0]) > p.index(groups[x][1]))
            assert val >= vals[0] - mass*cross + 4*untouched
        fixed = [(expand(s), expand(t), w) for s, t, w in rows]
        assert 4*big.solve(fixed)[1][0] < vals[0]
    print("Expanded sweep forks checked from all 24 starts, including fixed-order control.")


def root_floor(x, h):
    lo, hi = 0, 1 << ((x.bit_length()+h-1)//h)
    while hi-lo > 1:
        j = (lo+hi)//2
        if j**h <= x:
            lo = j
        else:
            hi = j
    assert lo**h <= x < (lo+1)**h
    return lo


def certificate(W, V, O, N, R):
    assert len(SIZES) == len(SPLITS) == len(N) == len(R) == 5
    widths = [M*w for w in SIZES]
    cuts = [0]
    D = 0
    for width, h, touch in zip(widths, SPLITS, R):
        a = cuts[-1]
        b = a + width
        for j in range(1, h+1):
            q = root_floor(a**(h-j)*b**j, h)
            assert q > cuts[-1]
            D += touch*pairs(q-cuts[-1])
            cuts.append(q)
        assert cuts[-1] == b
    assert cuts[-1] == 45*10**9 and len(cuts)-2 == 327
    H = 2*sum(cuts[1:-1])
    v = sum(pairs(k) for k in cuts[1:-1])
    assert H == 14739617437610 and v == 100364140179235280431348
    assert D == 2585462198632943332038000
    L = sum(n*b for n, b in zip(N, widths))
    J = sum(n*pairs(b) for n, b in zip(N, widths))
    U = sum(r*pairs(b) for r, b in zip(R, widths))
    assert L == 41266540*M and 2*J == 392810180*M*M-L
    assert J-U == 316848*pairs(5*M)
    B = O*M*M + J + L + W*(v+H)
    A = V*M*M + J + F(U, 2) + L + W*(F(3*v, 2)+H) - D
    G = A - F(3*B, 2)
    assert 2*G == (2*V-3*O)*M*M - (J-U) - L - W*H - 2*D
    assert B == 197143988328853608808074974000
    assert G == 2563303387893418841797000
    assert 10**6*G-13*B == 431539618321927292025338000 > 0
    assert A/B > F(1500013, 1000000)
    # Without hidden reversals the same accounting fails before any reset.
    assert (2*V-3*O)*M*M - J < 0
    print("H, v, D =", H, v, D)
    print("B, G =", B, G)
    print("Exact ratio lower bound", A/B, "> 1.500013")


if __name__ == "__main__":
    data = macro()
    reset_probe()
    sweep_probe()
    certificate(*data)
