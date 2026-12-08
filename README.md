# Open questions around arXiv:2605.23852

Follow-up to the Lean formalization of *Convexity and non-Markovianity of Weyl Maps* (Xu and
Jagadish, v1) in the parent folder. That project proves the paper and records four errata. This
folder takes up the questions the repairs left open, proves new results in Lean, and checks the
rest numerically.

The write-up is `doc/open_questions.pdf` (revtex, two columns, four pages).

## Results

| | Question | Status | Lean |
|---|---|---|---|
| A | What happens in the cases Lemma 3 does not cover? | Closed. Exact phase diagram with three regimes: Markovian iff `ℓ = 2, r ≤ 1/2`; ENM iff `ℓ ≥ 3` and (`ℓ` odd or `r ≤ 1/2`); otherwise non-Markovian but not eternally. Every constituent of Theorem 1 is non-Markovian when `\|G\| ≥ 3`. | `DephasingClassification.lean` |
| B | How far is the repaired Theorem 2 from sharp? | Exact initial rates `γ_α(0) = (c/K) Σ_{α ∈ G_j} x_j`; ENM reduces to uncovered channels; orthogonality relaxes to a nonnegative phase; for uniform weights a quantitative *overlap budget* criterion, including its boundary case. The converse is conjectured and checked numerically. | `Theorem2Sharp.lean` |
| C | Is the Markovian four-way qutrit mixture an accident? | Closed in prime dimension: for `N ≥ 2` distinct order-`p` subgroups with uniform weights, `N ≤ p + 1`, ENM iff `N ≤ p`, Markovian iff `N = p + 1`. Explicit complete MUB family `primeLine`. Abstract Markovianity theorem for spread families in any dimension. | `PrimeMixtures.lean` |

`Examples.lean` instantiates these for the Pauli and qutrit MUB mixtures and an intermediate
`d = 4` dephasing map.

Build status: `lake build WeylOpen` finishes with 0 errors and 0 warnings. The 15 headline
theorems in `checks/Axioms.lean` depend only on `propext`, `Classical.choice`, `Quot.sound`. There
is no `sorry`.

## Numerical survey

`scripts/explore_mixtures.py` enumerates every family of `2 ≤ N ≤ 4` distinct order-`K` subgroups
of `Z_d × Z_d` for `d ≤ 6` with `N(K - 1) < d² - 1` and uniform weights, and decides ENM directly
from the Fourier formula for the rates.

* 970 families: 957 are ENM, the other 13 are Weyl-Markovian. Nothing in between.
* The orthogonality hypothesis of the repaired Theorem 2 certifies 445 of the 957.
* The budget criterion certifies all 957.

`scripts/channel_survey.py` repeats this channel by channel. On all 17,576 uncovered channels, the
rate is negative for all `t > 0` exactly when the budget is below `N - 1`, or equal to `N - 1`
with slack. Results are in `data/`.

## Layout

```
WeylOpen/                   Lean sources
  DephasingClassification   question A
  Theorem2Sharp             question B
  PrimeMixtures             question C
  Examples                  concrete instances
checks/Axioms.lean          axiom audit
scripts/                    survey and figure data (Python 3, numpy)
data/                       survey output and plot tables
doc/open_questions.tex      the note (pdflatex, revtex4-2, pgfplots)
```

The Lake project requires the parent package by path (`..`), with the same pinned toolchain and
dependency revisions (`lean-toolchain`, `lake-manifest.json`).

## Reproducing

```bash
lake exe cache get                        # Mathlib and PaperLib caches
lake build WeylOpen
lake env lean checks/Axioms.lean
python3 scripts/explore_mixtures.py 2 3 4 5 6 > data/survey_d2_to_d6.txt
(cd scripts && python3 channel_survey.py 2 3 4 5 6 > ../data/channel_survey.txt)
python3 scripts/figure_data.py
(cd doc && latexmk -pdf open_questions.tex)
```

The machine used here had 7 GB of memory and no swap. The first `lake build` ran out of memory
while unpacking caches in parallel, and simply rerunning it was enough.

## Not done yet

* Converse of the budget criterion, and the ENM-or-Markovian dichotomy for uniform mixtures:
  numerical evidence only.
* Non-uniform weights beyond the nonnegative-phase relaxation.
* Failure of Markovianity above the threshold `N > d²/K + 1` for exact partitions: argued in the
  note, not formalized.
* Composite and prime-power dimensions: no classification like the prime case.

## Next iteration

1. Converse budget bound: show `M(u, t) ≥ (m_u - 1) D / (N - 1) - o(D)` as `t → ∞`.
2. Threshold failure for spread families, using `f(1/N) → c`.
3. Budget for arbitrary weights, with the secant through the smallest weight on each overlap point.
4. Prime powers `d = p^k`: when do Lagrangian spreads of `Z_{p^k}²` give Markovian mixtures?
5. A compiled survey beyond `d = 6`, `N ≤ 4`.
