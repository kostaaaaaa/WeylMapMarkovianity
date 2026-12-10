# Open questions around arXiv:2605.23852

Follow-up to the Lean formalization of *Convexity and non-Markovianity of Weyl Maps* (Xu and
Jagadish, v1) in the parent folder. That project proves the paper and records four errata. This
folder takes up the questions the repairs left open, proves new results in Lean, and checks the
rest numerically and with exact certificates.

The write-up is `doc/open_questions.pdf` (revtex, two columns, eight pages).

## Results

| | Question | Status | Lean |
|---|---|---|---|
| A | What happens in the cases Lemma 3 does not cover? | Closed. Exact phase diagram with three regimes: Markovian iff `ℓ = 2, r ≤ 1/2`; ENM iff `ℓ ≥ 3` and (`ℓ` odd or `r ≤ 1/2`); otherwise non-Markovian but not eternally. Every constituent of Theorem 1 is non-Markovian when `\|G\| ≥ 3`. | `DephasingClassification.lean` |
| B | How far is the repaired Theorem 2 from sharp? | Exact rates for uniform mixtures: `M(u,t) = ψ_{m_u}(e) D` and `d² γ_α = n_α (d²/K) F - D Φ_α(e)`. An uncovered channel is eternally negative iff `Φ_α > 0` on `(0,1)`. Budget criterion; its converse holds for nonpositive phases, and the signed budget decides the sign at large times. With mixed phases the budget is not sharp: a counterexample in `d = 8` with `B = 4 > N - 1 = 2`, explained by lifting from `d = 4`. A weighted budget covers arbitrary weights. | `Theorem2Sharp.lean`, `ExactRates.lean`, `WeightedBudget.lean` |
| C | Is the Markovian four-way qutrit mixture an accident? Is every uniform mixture ENM or Markovian? | Prime dimension closed: `N ≤ p + 1`, ENM iff `N ≤ p`, Markovian iff `N = p + 1`. Pairwise-trivial subgroups with orders divisible by a prime `q` number at most `q + 1`. So the size hypothesis of the spread theorem is automatic (the threshold-failure question is vacuous), and `Z_d²` has a spread of equal-order subgroups only for prime `d`. Spreads modulo a subgroup are Markovian. The dichotomy fails: the mixture of all 12 Lagrangians of `Z_6²` is NM but not ENM. | `PrimeMixtures.lean`, `Spreads.lean` |

Proved on paper in the note but not in Lean:
* Lemma 6: the endpoint values of `Φ`.
* Proposition 11: image and preimage lifts preserve the rates.
* Corollaries 12, 13, 16(2) and 19.
* Proposition 20.

The two counterexamples (Corollary 12 and Proposition 20) are certified in exact rational
arithmetic by `scripts/certificates.py`.

`Examples.lean` instantiates these results for:
* the Pauli and qutrit MUB mixtures;
* an intermediate `d = 4` dephasing map.

Build status:
* `lake build WeylOpen` finishes with 0 errors and 0 warnings.
* The 30 headline theorems in `checks/Axioms.lean` depend only on `propext`, `Classical.choice` and
  `Quot.sound`.
* There is no `sorry`.

## Numerical evidence

The `scripts/exact_survey.py` script uses the exact rate formula. It covers every family of
`2 ≤ N ≤ 6` distinct order-`K` subgroups of `Z_d²` with `d ≤ 12`. For pairs `(K, N)` with more
than 2000 families it uses 2000 random ones. Totals:

* 36,475 families: 36,386 are ENM, 89 are Markovian, and none is neither.
* The orthogonality hypothesis of the repaired Theorem 2 certifies 12,652 families. The budget
  criterion certifies 33,327.
* The budget criterion is complete for `d ≤ 7`, `d = 9` and `d = 11`. In `d = 8, 10, 12` it misses
  479,685 eternally negative channels, all with mixed phases.
* "Eventually negative implies eternally negative" (Conjecture 1) holds on all 2,438,606
  uncovered channels.
* 82 of the 89 Markovian families are spreads modulo a subgroup. The other seven all have `N = 6`.

`scripts/lagrangian_mixtures.py` checks three kinds of Lagrangian mixtures:
* the complete mixture and the mixture of all cyclic Lagrangians are Markovian for every prime
  power tested: `d = 4, 8, 9, 16, 25, 27, 32, 49`;
* both are NM but not ENM for `d = 6, 10, 12, 14, 15, 18, 20, 21` (Conjecture 2);
* removing one Lagrangian can give an ENM, Markovian or intermediate mixture.

`scripts/lift_check.py` confirms the two lifting identities to `4e-16`.

The older surveys (`explore_mixtures.py`, `channel_survey.py`, `d ≤ 6`, `N ≤ 4`) integrate the
Fourier formula directly. Their counts agree with the exact survey. All outputs are in `data/`.

## Layout

```
WeylOpen/                   Lean sources
  DephasingClassification   question A
  Theorem2Sharp             question B: initial rates, ENM reduction, budget criterion
  ExactRates                question B: exact factorization, criterion, budget law, signed budget
  WeightedBudget            question B: arbitrary weights
  PrimeMixtures             question C: prime classification, spread theorem
  Spreads                   question C: spread bound, spreads modulo a subgroup
  Examples                  concrete instances
checks/Axioms.lean          axiom audit (30 theorems)
scripts/                    surveys, certificates, figure data (Python 3, numpy)
  exact_survey.py           survey via the exact profile (Table I of the note)
  certificates.py           exact rational certificates for the two counterexamples
  lagrangian_mixtures.py    complete, cyclic and omit-one Lagrangian mixtures (Table II)
  lift_check.py             numerical check of the lifting proposition
  explore_mixtures.py       first survey, direct integration (d ≤ 6, N ≤ 4)
  channel_survey.py         first survey, channel by channel
  figure_data.py            tables for the figures
data/                       survey output and plot tables
doc/open_questions.tex      the note (pdflatex, revtex4-2, pgfplots)
```

The Lake project requires the parent package by path (`..`). It uses the same pinned toolchain
and dependency revisions (`lean-toolchain`, `lake-manifest.json`).

## Reproducing

```bash
lake exe cache get                        # Mathlib and PaperLib caches
lake build WeylOpen
lake env lean checks/Axioms.lean
python3 scripts/exact_survey.py 12 6 2000 > data/exact_survey.txt
python3 scripts/certificates.py > data/certificates.txt
python3 scripts/lagrangian_mixtures.py > data/lagrangian_mixtures.txt
python3 scripts/lift_check.py > data/lift_check.txt
python3 scripts/explore_mixtures.py 2 3 4 5 6 > data/survey_d2_to_d6.txt
(cd scripts && python3 channel_survey.py 2 3 4 5 6 > ../data/channel_survey.txt)
python3 scripts/figure_data.py
(cd doc && latexmk -pdf open_questions.tex)
```

The machine used here had 7 GB of memory and no swap. The first `lake build` ran out of memory
while unpacking caches in parallel, and simply rerunning it was enough.

## Not done yet

* Lean proofs of the lifting proposition, the `N ≤ 3` criterion and the partition corollary. All
  three are short on paper.
* A Lean certificate for the two counterexamples. They are currently certified in exact rational
  arithmetic only.
* Conjecture 1, "eventually negative implies eternally negative". It is proved for `N ≤ 3` and
  for nonpositive phases, and holds on the whole survey.
* Conjecture 2: complete Lagrangian mixtures are Markovian iff `d` is a prime power.
* The seven Markovian families with `N = 6` that are not spreads modulo a subgroup.

## Next iteration

1. Formalize Proposition 11 (lifts), using that the two lifts act on `S_int`, `m_u` and the phases
   fiber by fiber. Then derive the `d = 8` counterexample in Lean from the `d = 4` family.
2. Formalize Corollary 13: the profile is monotone for `N ≤ 3`, and
   `ENM ⟺ ⋃(G_i + G_j) ⊄ ⋃ G_k`.
3. Attack Conjecture 1 for `N = 4` by writing `Φ` as `1 + σ_4 + Σ_{m=2,3} σ_m ψ_m(e)` and
   bounding the possible `(σ_2, σ_3, σ_4)` with character sums over the `H_ij` and `H_ijk`.
4. Conjecture 2 for `d = p^k`: describe the overlap structure of the cyclic Lagrangians, which
   correspond to the points of the projective line over `Z_{p^k}`, and evaluate `Φ`.
5. Search for "neither" families with `7 ≤ N < 12`, to find the smallest counterexample to the
   dichotomy.
