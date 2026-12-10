"""Exact certificates for the two counterexamples in the note (rational arithmetic only).

Both examples have phases cos(2 pi k/d) in {0, +-1/2, +-1}, so every quantity below is a rational
number, and positivity of a rational function on (0, 1) is decided with a Sturm sequence.

A. Budget law, converse.  d = 8, K = 4, N = 3,
     G1 = <(2,2)>,  G2 = <(0,2)>,  G3 = <(4,0),(0,4)>,
   the image under x -> 2x of the d = 4 family <(1,1)>, <(0,1)>, <(2,0),(0,2)> of the note.
   Channel (2,6): uncovered, overlap budget B = 4 > N - 1 = 2, yet the profile is the constant 4,
   so by uncovered_eternally_negative_iff (WeylOpen/ExactRates.lean) the rate is negative for every
   t > 0. Channel (2,0): B = 8, profile 4e/(2 + e), also positive on (0, 1).

B. ENM-or-Markovian dichotomy.  d = 6, K = 6, N = 12: all Lagrangian subgroups of Z_6 x Z_6.
   They cover every point, so no channel is uncovered and the mixture is not ENM (mix_ENM_iff).
   On the channel (0,1), at e = exp(-ct) = 1/15, the exact rate is negative: the mixture is
   non-Markovian but not eternally so.
"""
from fractions import Fraction as Fr
import itertools


def exact_cos(k, d):
    n = Fr(12 * k, d)
    if n.denominator != 1:
        raise ValueError("irrational phase")
    table = {0: Fr(1), 2: Fr(1, 2), 3: Fr(0), 4: Fr(-1, 2), 6: Fr(-1), 8: Fr(-1, 2), 9: Fr(0),
             10: Fr(1, 2)}
    n = n.numerator % 12
    if n not in table:
        raise ValueError("irrational phase")
    return table[n]


def symp(u, v, d):
    return (u[1] * v[0] - u[0] * v[1]) % d


def span(gens, d):
    S, frontier = {(0, 0)}, [(0, 0)]
    while frontier:
        a = frontier.pop()
        for g in gens:
            b = ((a[0] + g[0]) % d, (a[1] + g[1]) % d)
            if b not in S:
                S.add(b)
                frontier.append(b)
    return frozenset(S)


def dual(G, d):
    return frozenset((a, b) for a in range(d) for b in range(d)
                     if all(symp(u, (a, b), d) == 0 for u in G))


# --- polynomials over Q, coefficient lists from low to high degree -------------------------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def pmul(p, q):
    if not p or not q:
        return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def pscale(p, c):
    return trim([c * a for a in p])


def peval(p, x):
    return sum(a * x ** i for i, a in enumerate(p))


def pderiv(p):
    return trim([i * p[i] for i in range(1, len(p))])


def prem(p, q):
    p = list(p)
    while len(p) >= len(q) and p:
        c = p[-1] / q[-1]
        shift = len(p) - len(q)
        for i, b in enumerate(q):
            p[i + shift] -= c * b
        p = trim(p)
    return p


def pdiv_linear(p, root):
    """Divide p by (x - root), assuming p(root) = 0."""
    out, carry = [], Fr(0)
    for a in reversed(p):
        carry = carry * root + a
        out.append(carry)
    rem = out.pop()
    assert rem == 0
    return trim(list(reversed(out)))


def sturm_roots(p, a, b):
    """Number of distinct real roots of p in (a, b], for p(a) != 0."""
    seq = [p, pderiv(p)]
    while seq[-1] and len(seq[-1]) > 1:
        r = prem(seq[-2], seq[-1])
        if not r:
            break
        seq.append(pscale(r, -1))

    def changes(x):
        vals = [peval(q, x) for q in seq if q]
        vals = [v for v in vals if v != 0]
        return sum(1 for u, v in zip(vals, vals[1:]) if u * v < 0)
    return changes(a) - changes(b)


def positive_on_open_unit(p):
    """True iff p > 0 on (0, 1). Boundary zeros are divided out first."""
    p = trim(p)
    if not p:
        return False
    while peval(p, Fr(0)) == 0:
        p = pdiv_linear(p, Fr(0))
    while peval(p, Fr(1)) == 0:
        p = pdiv_linear(p, Fr(1))
    return sturm_roots(p, Fr(0), Fr(1)) == 0 and peval(p, Fr(1, 2)) > 0


# --- the exact profile --------------------------------------------------------------------
def family_data(fam, d):
    pts = [(a, b) for a in range(d) for b in range(d)]
    duals = [dual(G, d) for G in fam]
    mult = {u: sum(u in D for D in duals) for u in pts}
    cov = {u: sum(u in G for G in fam) for u in pts}
    S = [u for u in pts if u != (0, 0) and mult[u] >= 2]
    return pts, mult, cov, S


def profile_numerator(alpha, fam, d):
    """Polynomial Q(e) = Phi_alpha(e) * prod_{m=2}^{N-1} (m + (N-m) e)."""
    N = len(fam)
    pts, mult, cov, S = family_data(fam, d)
    sigma = {m: Fr(0) for m in range(2, N + 1)}
    for u in S:
        sigma[mult[u]] += exact_cos(symp(alpha, u, d), d)
    dens = {m: [Fr(m), Fr(N - m)] for m in range(2, N)}
    full = [Fr(1)]
    for m in dens:
        full = pmul(full, dens[m])
    Q = pscale(full, 1 + sigma[N])
    for m in dens:
        rest = [Fr(1)]
        for j in dens:
            if j != m:
                rest = pmul(rest, dens[j])
        Q = padd(Q, pscale(rest, sigma[m] * Fr(m * (m - 1), N - 1)))
    return Q, sigma


def profile(alpha, fam, d, e):
    N = len(fam)
    pts, mult, cov, S = family_data(fam, d)
    return 1 + sum(exact_cos(symp(alpha, u, d), d) * Fr(mult[u] * (mult[u] - 1), N - 1) /
                   (mult[u] + (N - mult[u]) * e) for u in S)


def certificate_A():
    d = 8
    fam = [span([(2, 2)], d), span([(0, 2)], d), span([(4, 0), (0, 4)], d)]
    N, K = len(fam), len(fam[0])
    assert all(len(G) == K for G in fam) and len(set(fam)) == N
    pts, mult, cov, S = family_data(fam, d)
    print("A. d=8, K=4, N=3, G = <(2,2)>, <(0,2)>, <(4,0),(0,4)>")
    print(f"   |S_int \\ 0| = {len(S)}")
    for alpha in [(2, 6), (2, 0)]:
        assert cov[alpha] == 0, "alpha must be uncovered"
        rho = {u: exact_cos(symp(alpha, u, d), d) for u in S}
        B = sum(max(Fr(0), -rho[u]) * (mult[u] - 1) for u in S)
        P = sum(rho[u] * (mult[u] - 1) for u in S)
        Q, sigma = profile_numerator(alpha, fam, d)
        ok = positive_on_open_unit(Q)
        print(f"   alpha = {alpha}: sigma_m = { {m: str(v) for m, v in sigma.items()} }, "
              f"Phi(e) = 1 + sigma_3 + sigma_2/(2 + e)")
        print(f"     budget B = {B}  (N - 1 = {N - 1}),  signed budget P = {P}")
        print(f"     Phi(0) = {profile(alpha, fam, d, Fr(0))}, Phi(1/2) = "
              f"{profile(alpha, fam, d, Fr(1, 2))}, Phi(1) = {profile(alpha, fam, d, Fr(1))}")
        print(f"     Phi > 0 on (0,1) (Sturm, exact): {ok}")
        assert B > N - 1 and ok
    return fam


def lagrangians(d):
    """All Lagrangian subgroups of Z_d^2: span{(a, b), (0, d/a)}, a | d, 0 <= b < d/a."""
    out = []
    for a in range(1, d + 1):
        if d % a:
            continue
        for b in range(d // a):
            out.append(span([(a % d, b), (0, d // a)], d))
    return out


def certificate_B():
    d = 6
    fam = lagrangians(d)
    N, K = len(fam), d
    L = d * d // K
    assert len(set(fam)) == N == 12 and all(len(G) == K and dual(G, d) == G for G in fam)
    pts, mult, cov, S = family_data(fam, d)
    assert all(cov[u] > 0 for u in pts), "every point is covered"
    alpha = (0, 1)
    e = Fr(1, 15)
    n = cov[alpha]
    F = 1 / (1 + (N - 1) * e)
    D = (N - 1) * (1 - e) / (1 + (N - 1) * e)
    rate = n * L * F - D * profile(alpha, fam, d, e)       # = d^2 gamma / c
    print("B. d=6, all 12 Lagrangian subgroups, uniform weights")
    print(f"   uncovered nonzero channels: {sum(1 for u in pts if u != (0, 0) and cov[u] == 0)}")
    print(f"   channel (0,1): n = {n}, at e = 1/15:  d^2 gamma / c = {rate} = {float(rate):.6f}")
    assert rate < 0
    return fam


if __name__ == "__main__":
    certificate_A()
    certificate_B()
    print("both certificates verified")
