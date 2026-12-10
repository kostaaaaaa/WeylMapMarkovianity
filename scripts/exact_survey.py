"""Survey of uniform mixtures based on the exact rate factorization (WeylOpen/ExactRates.lean).

For uniform weights every decay rate is

    d^2 gamma_a(t) = n_a (d^2/K) F - D Phi_a(e),   e = exp(-ct),
    F = c / (1 + (N-1) e),   D = c (N-1)(1-e) / (1 + (N-1) e),
    Phi_a(e) = 1 + sum_{u in S_int \\ 0} Re w^{-a^u} psi_{m_u}(e),
    psi_m(e) = m (m-1) / ((N-1)(m + (N-m) e)),

so a family is decided by the multiplicities m_u and the phases alone. An uncovered channel is
negative for all t > 0 iff Phi_a > 0 on (0, 1); the family is Markovian iff
(N-1)(1-e) Phi_a(e) <= n_a d^2/K for all a != 0 and e in (0, 1].

Reported per (d, K, N), over all families of N distinct order-K subgroups of Z_d x Z_d (or a
random sample when there are more than CAP of them):
  enm / mark / neither     ENM, Weyl-Markovian, or neither
  budget_mis               uncovered channels where "B < N-1, or B = N-1 with slack" disagrees
                           with eternal negativity (the budget law; with mixed phases it fails)
  budget_mis_nonpos        the same, restricted to channels with nonpositive phases on S_int
                           (proved to be zero: budget_law_of_nonpos_phase)
  asym_mis                 uncovered channels where the large-time sign disagrees with eternal
                           negativity (Conjecture 1 of the note: eventually negative implies
                           eternally negative)
  spread_mod               Markovian families that are spreads modulo a subgroup E
  fam_orth / fam_budget    families certified by the repaired Theorem 2 (an uncovered channel
                           orthogonal to S_int) / by the budget criterion (some uncovered channel
                           with B < N-1, or B = N-1 with slack)
Usage: python3 exact_survey.py DMAX NMAX CAP
"""
import itertools
import math
import random
import sys

import numpy as np

TOL = 1e-9
# Interior grid for e = exp(-ct). The ends e -> 0 (t -> oo) and e = 1 (t = 0) are decided
# analytically from Phi and Phi' there, so that boundary channels (Phi(0) = 0 or Phi(1) = 0) are
# not misread through rounding.
EGRID = np.concatenate([np.geomspace(1e-5, 1e-2, 60), np.linspace(1e-2, 1 - 1e-5, 400)])


def subgroups(d):
    pts = [(a, b) for a in range(d) for b in range(d)]
    idx = {p: i for i, p in enumerate(pts)}
    seen = set()
    for g1 in pts:
        for g2 in pts:
            seen.add(frozenset(idx[((i * g1[0] + j * g2[0]) % d, (i * g1[1] + j * g2[1]) % d)]
                               for i in range(d) for j in range(d)))
    return sorted(seen, key=lambda s: (len(s), sorted(s))), pts


class Space:
    def __init__(self, d):
        self.d = d
        self.subs, self.pts = subgroups(d)
        P = np.array(self.pts)
        # symplectic form  a ^ u = a1 u0 - a0 u1  (rows a, columns u)
        self.W = (np.outer(P[:, 1], P[:, 0]) - np.outer(P[:, 0], P[:, 1])) % d
        self.C = np.cos(2 * math.pi * self.W / d)
        orth = self.W == 0
        self.orth = orth
        self.mask = {}
        self.dual = {}
        for S in self.subs:
            m = np.zeros(len(self.pts), bool)
            m[list(S)] = True
            self.mask[S] = m
            self.dual[S] = orth[:, m].all(axis=1)


def analyse(sp, fam):
    d, n2 = sp.d, len(sp.pts)
    N, K = len(fam), len(fam[0])
    L = d * d // K
    mult = sum(sp.dual[G].astype(int) for G in fam)
    cov = sum(sp.mask[G].astype(int) for G in fam)
    sel = mult >= 2
    sel[0] = False
    ind = np.zeros((n2, N + 1))
    ind[np.nonzero(sel)[0], mult[sel]] = 1
    sig = sp.C @ ind                                     # sigma_m(a)
    ms = np.arange(N + 1)
    coef = np.where(ms >= 2, ms * (ms - 1) / (N - 1), 0.0)
    den = ms[None, :] + (N - ms[None, :]) * EGRID[:, None]
    den[:, :2] = 1
    Phi = 1 + sig @ (coef[None, :] / den).T              # (n2, E)
    Phi0 = 1 + sig @ np.where(ms >= 2, (ms - 1) / (N - 1), 0.0)
    dPhi0 = sig @ np.where(ms >= 2, -coef * (N - ms) / np.maximum(ms, 1) ** 2, 0.0)
    Phi1 = 1 + sig @ np.where(ms >= 2, coef / N, 0.0)
    dPhi1 = sig @ np.where(ms >= 2, -coef * (N - ms) / N ** 2, 0.0)
    unc = [a for a in range(1, n2) if cov[a] == 0]
    chans = []
    for a in unc:
        left = Phi0[a] > TOL or (abs(Phi0[a]) <= TOL and dPhi0[a] > TOL)
        right = Phi1[a] > TOL or (abs(Phi1[a]) <= TOL and dPhi1[a] < -TOL)
        neg = bool(np.all(Phi[a] > TOL)) and left and right
        rho = sp.C[a]
        B = float(np.sum(np.maximum(0, -rho[sel]) * (mult[sel] - 1)))
        slack = bool(np.any((rho < -TOL) & sel & (mult < N)))
        nonpos = bool(np.all(rho[sel] <= TOL))
        budget = B < N - 1 - TOL or (abs(B - (N - 1)) <= TOL and slack)
        asym = Phi0[a] > TOL or (abs(Phi0[a]) <= TOL and dPhi0[a] > TOL)
        orth = bool(np.all(sp.W[a][sel] == 0))
        chans.append(dict(neg=neg, budget=budget, nonpos=nonpos, asym=asym, B=B, orth=orth))
    enm = any(c["neg"] for c in chans)
    lhs = (N - 1) * (1 - EGRID)[None, :] * Phi[1:]
    mark = bool(np.all(lhs <= cov[1:, None] * L + TOL)) and \
        bool(np.all((N - 1) * Phi0[1:] <= cov[1:] * L + TOL)) and \
        bool(np.all(Phi1[1 + np.nonzero(cov[1:] == 0)[0]] <= TOL))
    return enm, mark, chans, mult, cov


def is_spread_mod(sp, fam):
    Ds = [sp.dual[G] for G in fam]
    inters = {tuple(np.nonzero(Ds[i] & Ds[j])[0]) for i, j in itertools.combinations(range(len(fam)), 2)}
    if len(inters) != 1:
        return False
    E = np.zeros(len(sp.pts), bool)
    E[list(next(iter(inters)))] = True
    Eperp = sp.orth[:, E].all(axis=1)
    cov = np.zeros(len(sp.pts), bool)
    for G in fam:
        cov |= sp.mask[G]
    N, K = len(fam), len(fam[0])
    return bool((cov == Eperp).all()) and (N - 1) * int(E.sum()) <= sp.d ** 2 // K


def main(dmax, nmax, cap, seed=1):
    rng = random.Random(seed)
    total = dict(fam=0, enm=0, mark=0, neither=0, fam_orth=0, fam_budget=0, chan=0,
                 budget_mis=0, budget_mis_nonpos=0, asym_mis=0, spread_mod=0)
    for d in range(2, dmax + 1):
        sp = Space(d)
        per_d = dict(total)
        for k in per_d:
            per_d[k] = 0
        for K in sorted({len(S) for S in sp.subs}):
            if K < 2 or K == d * d:
                continue
            Ks = [S for S in sp.subs if len(S) == K]
            for N in range(2, min(len(Ks), nmax) + 1):
                nfam = math.comb(len(Ks), N)
                if nfam <= cap:
                    fams, mode = itertools.combinations(Ks, N), "all"
                else:
                    fams, mode = (tuple(rng.sample(Ks, N)) for _ in range(cap)), "sample"
                st = dict((k, 0) for k in total)
                for fam in fams:
                    enm, mark, chans, mult, cov = analyse(sp, fam)
                    st["fam"] += 1
                    st["enm"] += enm
                    st["mark"] += mark
                    st["neither"] += (not enm) and (not mark)
                    if mark:
                        st["spread_mod"] += is_spread_mod(sp, fam)
                    st["fam_orth"] += any(c["orth"] for c in chans)
                    st["fam_budget"] += any(c["budget"] for c in chans)
                    for c in chans:
                        st["chan"] += 1
                        if c["budget"] != c["neg"]:
                            st["budget_mis"] += 1
                            st["budget_mis_nonpos"] += c["nonpos"]
                        st["asym_mis"] += int(c["asym"] != c["neg"])
                print(f"d={d} K={K} N={N} {mode}/{nfam}: {st}", flush=True)
                for k in st:
                    per_d[k] += st[k]
        print(f"TOTAL d={d}: {per_d}", flush=True)
        for k in total:
            total[k] += per_d[k]
    print(f"TOTAL all: {total}", flush=True)


if __name__ == "__main__":
    args = [int(a) for a in sys.argv[1:]]
    main(*(args or [12, 6, 2000]))
