"""Data files for the pgfplots figures in doc/open_questions.tex.

rates_d4.dat     uncovered rates for d = 4, K = 4, N = 3 mixtures: any channel of the paper's
                 counterexample (budget N - 1 with m_u = N, identically zero), channel (1, 0) of
                 the family <(1,1)>, <(0,1)>, <(2,0),(0,2)> (budget N - 1 with m_u < N, weakly
                 negative) and channel (1, 3) of the same family (budget 1, clearly negative).
mub_prime.dat    the common rate (c - f(1/(p+1)))/p^2 of the complete MUB mixture, p = 2, 3, 5, 7,
                 next to the uncovered rate of the p-way mixture, which is negative.
dephasing.dat    the rate on channel 2u for l = 4 and r = 0.9 (intermediate regime).
lagrangian_d6.dat  rates of the uniform mixture of all 12 Lagrangian subgroups of Z_6 x Z_6, one
                 channel of each order (6, 3, 2).
"""
import math
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "data")


def symp(u, v, d):
    return (u[1] * v[0] - u[0] * v[1]) % d


def span(gens, d):
    S = {(0, 0)}
    frontier = [(0, 0)]
    while frontier:
        a = frontier.pop()
        for g in gens:
            b = ((a[0] + g[0]) % d, (a[1] + g[1]) % d)
            if b not in S:
                S.add(b)
                frontier.append(b)
    return frozenset(S)


def rates(d, fam, ts, c=1.0):
    pts = [(a, b) for a in range(d) for b in range(d)]
    N = len(fam)
    duals = [frozenset(v for v in pts if all(symp(u, v, d) == 0 for u in G)) for G in fam]
    X = {v: sum(1.0 / N for D in duals if v in D) for v in pts}
    e = np.exp(-c * ts)
    mu = {v: -c * (1 - X[v]) * e / (X[v] + (1 - X[v]) * e) for v in pts}
    w = np.exp(2j * math.pi / d)
    out = {}
    for a in pts:
        if a == (0, 0):
            continue
        out[a] = (sum(w ** (-symp(a, v, d)) * mu[v] for v in pts) / d ** 2).real
    covered = set().union(*fam)
    return out, covered


def main():
    os.makedirs(OUT, exist_ok=True)
    ts = np.linspace(0.0, 6.0, 121)
    d = 4
    counter = [span([(1, 0)], d), span([(1, 2)], d), span([(2, 0), (0, 2)], d)]
    family = [span([(1, 1)], d), span([(0, 1)], d), span([(0, 2), (2, 0)], d)]
    g_counter, _ = rates(d, counter, ts)
    g_family, _ = rates(d, family, ts)
    cols = [g_counter[(0, 1)], g_family[(1, 0)], g_family[(1, 3)]]
    with open(os.path.join(OUT, "rates_d4.dat"), "w") as fh:
        fh.write("t counter boundary budgetone\n")
        for i, t in enumerate(ts):
            fh.write(f"{t:.4f} {cols[0][i]:.6e} {cols[1][i]:.6e} {cols[2][i]:.6e}\n")

    with open(os.path.join(OUT, "mub_prime.dat"), "w") as fh:
        fh.write("t " + " ".join(f"full{p} part{p}" for p in (2, 3, 5, 7)) + "\n")
        rows = []
        for p in (2, 3, 5, 7):
            e = np.exp(-ts)
            f = lambda y: y / (y + (1 - y) * e)
            full = (1 - f(1 / (p + 1))) / p ** 2
            part = (1 - p * f(1 / p)) / p ** 2
            rows.append((full, part))
        for i, t in enumerate(ts):
            fh.write(f"{t:.4f} " + " ".join(f"{a[i]:.6e} {b[i]:.6e}" for a, b in rows) + "\n")

    with open(os.path.join(OUT, "dephasing.dat"), "w") as fh:
        fh.write("t gamma2u gammau\n")
        r, l = 0.9, 4
        tt = np.linspace(0.0, 3.0, 301)
        for t in tt:
            p = r * (1 - math.exp(-t))
            dp = r * math.exp(-t)
            den = (1 - p) ** l - (-p) ** l
            if abs(den) < 1e-3:
                continue
            g2 = dp * (-p) ** 1 * (1 - p) ** (l - 3) / den
            g1 = dp * (1 - p) ** (l - 2) / den
            fh.write(f"{t:.4f} {g2:.6e} {g1:.6e}\n")

    extra(np.linspace(0.0, 6.0, 241))


def lagrangians(d):
    out = []
    for a in range(1, d + 1):
        if d % a == 0:
            for b in range(d // a):
                out.append(span([(a % d, b), (0, d // a)], d))
    return out


def extra(ts):
    d = 6
    fam = lagrangians(d)
    assert len(fam) == 12
    g, covered = rates(d, fam, ts)
    with open(os.path.join(OUT, "lagrangian_d6.dat"), "w") as fh:
        fh.write("t ord6 ord3 ord2\n")
        for i, t in enumerate(ts):
            fh.write(f"{t:.4f} {g[(0, 1)][i]:.6e} {g[(0, 2)][i]:.6e} {g[(0, 3)][i]:.6e}\n")


if __name__ == "__main__":
    main()
