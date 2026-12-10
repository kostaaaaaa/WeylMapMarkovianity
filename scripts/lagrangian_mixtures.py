"""Uniform mixtures of Lagrangian (order d, isotropic) subgroups of Z_d x Z_d.

Every Lagrangian is span{(a, b), (0, d/a)} with a | d and 0 <= b < d/a (Hermite normal form), so
there are sigma(d) of them. For each d we classify, with the exact rates of exact_survey.py:
  all      the uniform mixture of all sigma(d) Lagrangians,
  cyclic   the uniform mixture of the cyclic ones,
  drop1    the mixtures obtained by removing one Lagrangian from `all`.
For composite d there is no Lagrangian spread: by card_le_of_pairwise_bot_of_prime_dvd at most
p + 1 Lagrangians meet pairwise trivially (p the least prime factor of d), and they cover at most
(p + 1)(d - 1) < d^2 - 1 nonzero points.
Usage: python3 lagrangian_mixtures.py [d ...]
"""
import math
import sys

import numpy as np

from exact_survey import analyse


class LagrangianSpace:
    def __init__(self, d):
        self.d = d
        self.pts = [(a, b) for a in range(d) for b in range(d)]
        idx = {p: i for i, p in enumerate(self.pts)}
        P = np.array(self.pts)
        self.W = (np.outer(P[:, 1], P[:, 0]) - np.outer(P[:, 0], P[:, 1])) % d
        self.C = np.cos(2 * math.pi * self.W / d)
        self.orth = self.W == 0
        self.lag = []
        for a in range(1, d + 1):
            if d % a:
                continue
            for b in range(d // a):
                g1, g2 = (a % d, b), (0, d // a)
                S = frozenset(idx[((i * g1[0] + j * g2[0]) % d, (i * g1[1] + j * g2[1]) % d)]
                              for i in range(d) for j in range(d))
                self.lag.append(S)
        assert len(set(self.lag)) == len(self.lag)
        self.mask, self.dual = {}, {}
        for S in self.lag:
            m = np.zeros(len(self.pts), bool)
            m[list(S)] = True
            self.mask[S] = m
            self.dual[S] = m            # a Lagrangian is its own dual

    def cyclic(self, S):
        d = self.d
        return any(len({((k * self.pts[g][0]) % d, (k * self.pts[g][1]) % d) for k in range(d)}) == d
                   for g in S)


def label(enm, mark):
    return "ENM" if enm else ("Markovian" if mark else "NM, not ENM")


def main(dims):
    for d in dims:
        sp = LagrangianSpace(d)
        lag = sp.lag
        cyc = [S for S in lag if sp.cyclic(S)]
        enm, mark, *_ = analyse(sp, tuple(lag))
        enm_c, mark_c, *_ = analyse(sp, tuple(cyc))
        drops = {}
        for i in range(len(lag)):
            e, m, *_ = analyse(sp, tuple(lag[:i] + lag[i + 1:]))
            drops[label(e, m)] = drops.get(label(e, m), 0) + 1
        p = min(q for q in range(2, d + 1) if d % q == 0)
        print(f"d={d:3d} (least prime {p}): all {len(lag):3d} -> {label(enm, mark):12s} "
              f"cyclic {len(cyc):3d} -> {label(enm_c, mark_c):12s} drop-one {drops}", flush=True)


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 25, 27, 32, 49])
