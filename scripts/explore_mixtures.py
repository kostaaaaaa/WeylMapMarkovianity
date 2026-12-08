"""Brute-force survey of uniform mixtures of isotropic Weyl semigroups.

For each dimension d, subgroup order K and number of constituents N we enumerate
families of N distinct order-K subgroups of Z_d x Z_d and compare three criteria
for eternal non-Markovianity (ENM):

  orth    : some uncovered alpha is symplectically orthogonal to S_int
            (hypothesis of theorem2_repaired),
  nonneg  : some uncovered alpha has Re w^{-alpha^u} >= 0 on S_int \\ {0}
            (hypothesis of the weaker criterion proved in Theorem2Sharp.lean),
  budget  : some uncovered alpha has
            sum_{u in S_int \\ 0} max(0, -Re w^{-alpha^u}) (m_u - 1) < N - 1,
            where m_u counts the duals containing u (Theorem2Sharp.lean),
  enm     : the rates computed directly from the Fourier formula say ENM.

Rates are computed from gamma_alpha = d^-2 sum_v w^{-alpha^v} mu_v with
lambda_v = X_v + (1 - X_v) e^{-ct}, independently of the closed forms in Lean.
"""
import itertools
import math
import sys

import numpy as np


def symp(u, v, d):
    return (u[1] * v[0] - u[0] * v[1]) % d


def subgroups(d):
    pts = [(a, b) for a in range(d) for b in range(d)]
    seen = set()
    for g1 in pts:
        for g2 in pts:
            S = frozenset(((i * g1[0] + j * g2[0]) % d, (i * g1[1] + j * g2[1]) % d)
                          for i in range(d) for j in range(d))
            seen.add(S)
    return sorted(seen, key=len), pts


def dual(G, pts, d):
    return frozenset(v for v in pts if all(symp(u, v, d) == 0 for u in G))


def analyse(d, fam, pts, ts, c=1.0):
    N = len(fam)
    x = np.full(N, 1.0 / N)
    duals = [dual(G, pts, d) for G in fam]
    sint = {u for u in pts if sum(u in D for D in duals) >= 2}
    covered = set().union(*fam)
    uncov = [a for a in pts if a not in covered]
    X = {v: sum(x[k] for k in range(N) if v in duals[k]) for v in pts}
    e = np.exp(-c * ts)
    mu = {v: -c * (1 - X[v]) * e / (X[v] + (1 - X[v]) * e) for v in pts}
    w = np.exp(2j * math.pi / d)

    def gamma(a):
        s = sum(w ** (-symp(a, v, d)) * mu[v] for v in pts)
        return (s / d ** 2).real

    orth = any(all(symp(a, u, d) == 0 for u in sint) for a in uncov)
    nonneg = any(all(math.cos(2 * math.pi * symp(a, u, d) / d) >= -1e-12
                     for u in sint if u != (0, 0)) for a in uncov)
    enm = any(np.all(gamma(a) < -1e-13) for a in uncov)
    mult = {u: sum(u in D for D in duals) for u in pts}
    def budget(a):
        return sum(max(0.0, -math.cos(2 * math.pi * symp(a, u, d) / d)) * (mult[u] - 1)
                   for u in sint if u != (0, 0))
    bud = any(budget(a) < N - 1 - 1e-12 for a in uncov)
    markov = all(np.all(gamma(a) >= -1e-12) for a in pts if a != (0, 0))
    return orth, nonneg, enm, markov, sint, bud


def main(dims):
    ts = np.concatenate([np.linspace(0.01, 1, 40), np.linspace(1, 40, 80)])
    for d in dims:
        subs, pts = subgroups(d)
        for K in sorted({len(S) for S in subs}):
            if K < 2 or K == d * d:
                continue
            Ks = [S for S in subs if len(S) == K]
            bound = min(math.ceil((d * d - 1) / (K - 1)), len(Ks) + 1)
            for N in range(2, min(bound, 5)):
                stats = dict(total=0, orth=0, nonneg=0, enm=0, markov=0,
                             enm_not_orth=0, enm_not_nonneg=0, nonneg_not_orth=0,
                             budget=0, enm_not_budget=0)
                example = {}
                for fam in itertools.combinations(Ks, N):
                    if N * (K - 1) >= d * d - 1:
                        continue
                    o, nn, en, mk, sint, bd = analyse(d, fam, pts, ts)
                    stats["total"] += 1
                    stats["orth"] += o
                    stats["nonneg"] += nn
                    stats["enm"] += en
                    stats["markov"] += mk
                    assert (not nn) or en, "nonneg criterion must imply ENM"
                    assert (not bd) or en, "budget criterion must imply ENM"
                    stats["budget"] += bd
                    if en and not bd:
                        stats["enm_not_budget"] += 1
                        example.setdefault("enm_not_budget", (fam, sint))
                    if en and not o:
                        stats["enm_not_orth"] += 1
                        example.setdefault("enm_not_orth", (fam, sint))
                    if en and not nn:
                        stats["enm_not_nonneg"] += 1
                        example.setdefault("enm_not_nonneg", (fam, sint))
                    if not en:
                        example.setdefault("not_enm", (fam, sint))
                print(f"d={d} K={K} N={N}: {stats}")
                for k, (fam, sint) in example.items():
                    gens = [sorted(G) for G in fam]
                    print(f"   {k}: S_int={sorted(sint)}")
                    for G in gens:
                        print(f"      G={G}")


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [2, 3, 4])
