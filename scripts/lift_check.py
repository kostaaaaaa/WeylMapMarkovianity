"""Numerical check of the two lifts of a family from Z_d' x Z_d' to Z_d x Z_d, d = s d'.

  image lift      G_k = s G'_k:          gamma_{s a'}(t) = gamma'_{a'}(t), and gamma_a = 0 off s Z_d^2
  preimage lift   G_k = pi^{-1}(G'_k):   gamma_a(t) = (d'/d)^2 gamma'_{pi(a)}(t) when pi(a) != 0
(pi is reduction mod d'). Rates are computed from the Fourier formula, independently of the
profile. Prints the largest deviation over random families.
"""
import random
import sys

import numpy as np

from figure_data import rates, span


def subgroups(d):
    pts = [(a, b) for a in range(d) for b in range(d)]
    return list({span([g1, g2], d) for g1 in pts for g2 in pts})


def main(trials=4, seed=5):
    rng = random.Random(seed)
    ts = np.linspace(0.05, 6, 60)
    worst = 0.0
    for dp, s, N in [(4, 2, 3), (4, 3, 3), (3, 2, 3), (2, 3, 3), (3, 2, 2), (4, 2, 4), (2, 5, 3)]:
        d = dp * s
        subsp = [S for S in subgroups(dp) if 1 < len(S) < dp * dp]
        for _ in range(trials):
            K = rng.choice(sorted({len(S) for S in subsp}))
            cand = [S for S in subsp if len(S) == K]
            if len(cand) < N:
                continue
            famp = rng.sample(cand, N)
            gp, _ = rates(dp, famp, ts)
            fam_a = [frozenset(((s * x) % d, (s * y) % d) for (x, y) in S) for S in famp]
            ga, _ = rates(d, fam_a, ts)
            for (a, b), v in ga.items():
                ref = gp[(a // s, b // s)] if a % s == 0 and b % s == 0 else 0.0
                worst = max(worst, float(np.max(np.abs(v - ref))))
            fam_b = [frozenset((x, y) for x in range(d) for y in range(d)
                               if (x % dp, y % dp) in S) for S in famp]
            gb, _ = rates(d, fam_b, ts)
            for (a, b), v in gb.items():
                ap = (a % dp, b % dp)
                if ap != (0, 0):
                    worst = max(worst, float(np.max(np.abs(v - (dp / d) ** 2 * gp[ap]))))
        print(f"d' = {dp}, s = {s}, N = {N}: largest deviation so far {worst:.2e}", flush=True)
    assert worst < 1e-12


if __name__ == "__main__":
    main(*[int(a) for a in sys.argv[1:]])
