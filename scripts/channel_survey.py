"""Per-channel version of the budget survey.

For every uniform family in explore_mixtures.py and every uncovered channel alpha we record
  neg      gamma_alpha(t) < 0 on the whole time grid,
  B        the overlap budget of alpha,
  strict   some u in S_int \\ 0 with Re w^{-alpha^u} < 0 has m_u < N (chord bound not tight).
Times are kept in (0, 12] so that boundary channels, whose rates decay like e^{-t}, stay well
above floating point noise.
The refined conjecture tested here: neg  <=>  B < N - 1  or  (B = N - 1 and strict).
"""
import itertools
import math
import sys

import numpy as np

from explore_mixtures import dual, subgroups, symp


def main(dims):
    ts = np.concatenate([np.linspace(0.01, 1, 40), np.linspace(1, 12, 60)])
    for d in dims:
        subs, pts = subgroups(d)
        tally = dict(channels=0, neg=0, below=0, boundary_strict=0, boundary_tight=0, above=0,
                     mismatch=0)
        for K in sorted({len(S) for S in subs}):
            if K < 2 or K == d * d:
                continue
            Ks = [S for S in subs if len(S) == K]
            for N in range(2, 5):
                if N * (K - 1) >= d * d - 1:
                    continue
                for fam in itertools.combinations(Ks, N):
                    duals = [dual(G, pts, d) for G in fam]
                    mult = {u: sum(u in D for D in duals) for u in pts}
                    sint = [u for u in pts if mult[u] >= 2 and u != (0, 0)]
                    covered = set().union(*fam)
                    X = {v: mult[v] / N for v in pts}
                    e = np.exp(-ts)
                    mu = {v: -(1 - X[v]) * e / (X[v] + (1 - X[v]) * e) for v in pts}
                    w = np.exp(2j * math.pi / d)
                    for a in pts:
                        if a in covered:
                            continue
                        g = (sum(w ** (-symp(a, v, d)) * mu[v] for v in pts) / d ** 2).real
                        neg = bool(np.all(g < -1e-15))
                        eps = {u: max(0.0, -math.cos(2 * math.pi * symp(a, u, d) / d))
                               for u in sint}
                        B = sum(eps[u] * (mult[u] - 1) for u in sint)
                        strict = any(eps[u] > 1e-12 and mult[u] < N for u in sint)
                        tally["channels"] += 1
                        tally["neg"] += neg
                        if B < N - 1 - 1e-9:
                            kind, pred = "below", True
                        elif abs(B - (N - 1)) <= 1e-9:
                            kind = "boundary_strict" if strict else "boundary_tight"
                            pred = strict
                        else:
                            kind, pred = "above", False
                        tally[kind] += 1
                        tally["mismatch"] += pred != neg
        print(f"d={d}: {tally}", flush=True)


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [2, 3, 4, 5])
