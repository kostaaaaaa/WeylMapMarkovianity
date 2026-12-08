import Papers.arxiv_2605_23852.SemigroupMixtures

/-!
# Open question B: how far is the repaired Theorem 2 from being sharp?

The repaired Theorem 2 asks for an uncovered channel `α` that is symplectically orthogonal to the
whole dual overlap set `S_int`. An exhaustive search over `d ≤ 6` (see `scripts/`) shows this is far
from necessary: in `d = 4, K = 4, N = 4` only 3 of the 35 uniform mixtures satisfy it, yet all 35
are eternally non-Markovian. This file proves three refinements.

1. `decayRate_mixWeights_initial`: the initial rates are `γ_α(0) = (c/K) Σ_{j : α ∈ G_j} x_j`.
   Covered channels therefore start strictly positive, and ENM of a mixture is equivalent to some
   uncovered channel staying negative for all `t > 0` (`mix_ENM_iff`).
2. `theorem2_of_nonneg_phase`: orthogonality can be weakened to `Re ω^{-α∧u} ≥ 0` on `S_int`.
3. `theorem2_budget`: for uniform weights a quantitative criterion. With `m_u` the number of duals
   containing `u`, the mixture is ENM as soon as some uncovered `α` satisfies
   `Σ_{u ∈ S_int \ 0} max(0, -Re ω^{-α∧u}) (m_u - 1) < N - 1`.
   The proof uses the chord bound for the concave rate function `f(y) = cy / (y + (1-y)e^{-ct})`.
   `theorem2_budget_general` also admits budget exactly `N - 1` when the chord bound has slack.
   In the search above the budget criterion coincides with ENM on every one of the 970 families,
   and the paper's `d = 4` counterexample sits exactly on the boundary (budget `= N - 1`, no
   slack, all uncovered rates identically zero). Channel by channel, budget below `N - 1` or on
   the boundary with slack matched the numerical sign of `γ_α` on all 17576 uncovered channels.
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

section InitialRates

variable {d K N : ℕ} [NeZero d] {G : Fin N → AddSubgroup (PhaseSpace d)} {x : Fin N → ℝ}

omit [NeZero d] in
theorem overlapGap_at_time_zero (G : Fin N → AddSubgroup (PhaseSpace d)) (x : Fin N → ℝ)
    (c : ℝ) (u : PhaseSpace d) : overlapGap d N G x c u 0 = 0 := by
  classical
  rw [overlapGap_def, dualWeightSum_def]
  simp only [rateAuxFunc_at_zero, Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Exact initial decay rates of a semigroup mixture. -/
theorem decayRate_mixWeights_initial (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (c : ℝ) {α : PhaseSpace d} (hα : α ≠ 0)
    [∀ j, Decidable (α ∈ G j)] :
    decayRate d (mixWeights d K N G x c 0) (mixWeightsDeriv d K N G x c 0) α =
      c / K * ∑ j, if α ∈ G j then x j else 0 := by
  rw [decayRate_mixWeights_covered d K N G hx0 hx1 hK hcard c 0 hα]
  simp only [overlapGap_at_time_zero, mul_zero, Finset.sum_const_zero, sub_zero,
    rateAuxFunc_at_zero]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j, (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) * (c * x j) =
      (d : ℝ) ^ 2 / K * c * (if α ∈ G j then x j else 0) - c * x j := by
    intro j
    rw [card_sympDual_eq_sq_div d K hK (hcard j)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hx1]
  field_simp
  ring

theorem decayRate_mixWeights_initial_pos_of_mem (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k, Nat.card (G k) = K) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) {k : Fin N} (hk : α ∈ G k) :
    0 < decayRate d (mixWeights d K N G x c 0) (mixWeightsDeriv d K N G x c 0) α := by
  classical
  rw [decayRate_mixWeights_initial (fun k ↦ (hx0 k).le) hx1 hK hcard c hα]
  refine mul_pos (div_pos hc (by exact_mod_cast (by omega : 0 < K))) ?_
  calc (0 : ℝ) < x k := hx0 k
    _ = if α ∈ G k then x k else 0 := (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
    _ ≤ ∑ j, if α ∈ G j then x j else 0 :=
      Finset.single_le_sum (f := fun j ↦ if α ∈ G j then x j else 0)
        (fun j _ ↦ by split_ifs <;> simp [(hx0 j).le]) (Finset.mem_univ k)

/-- Eternal non-Markovianity of a mixture is decided on the uncovered channels alone, where the
initial rate vanishes automatically. -/
theorem mix_ENM_iff (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) {c : ℝ} (hc : 0 < c) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G x c) ↔
      ∃ α : PhaseSpace d, α ≠ 0 ∧ (∀ k, α ∉ G k) ∧ ∀ t, 0 < t →
        decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) α < 0 := by
  classical
  rw [isWeylEternallyNonMarkovian_iff_of_hasDerivAt d (p' := mixWeightsDeriv d K N G x c)
    (fun t _ u ↦ hasDerivAt_mixWeights d K N G x c t u)]
  constructor
  · rintro ⟨α, hα, h0, hneg⟩
    refine ⟨α, hα, fun k hk ↦ ?_, hneg⟩
    have := decayRate_mixWeights_initial_pos_of_mem hx0 hx1 hK hcard hc hα hk
    linarith
  · rintro ⟨α, hα, hunc, hneg⟩
    refine ⟨α, hα, ?_, hneg⟩
    rw [decayRate_mixWeights_initial (fun k ↦ (hx0 k).le) hx1 hK hcard c hα]
    simp [hunc]

end InitialRates

section NonnegPhase

/-- Theorem 2 with orthogonality to `S_int` weakened to a nonnegative phase. -/
theorem theorem2_of_nonneg_phase (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k, Nat.card (G k) = K)
    (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    (hα : ∃ α : PhaseSpace d, α ≠ 0 ∧ (∀ k, α ∉ G k) ∧
      ∀ u ∈ dualOverlapSet d N G, 0 ≤ (WeylHeisenberg.rootOfUnity (-sympInner α u)).re) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G x c) := by
  obtain ⟨α, hα0, hunc, hre⟩ := hα
  rw [mix_ENM_iff hx0 hx1 hK hcard hc]
  refine ⟨α, hα0, hunc, fun t ht ↦ ?_⟩
  rw [decayRate_mixWeights_uncovered d K N G (fun k ↦ (hx0 k).le) hx1 hK hcard c t hα0 hunc]
  have hfirst : c - ∑ k, rateAuxFunc c t (x k) < 0 :=
    sub_neg.mpr (sum_rateAuxFunc_gt_of_pos hN hc ht hx0 hx1)
  have hsecond : 0 ≤ ∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapGap d N G x c u t :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (hre u (Finset.mem_erase.mp hu).2)
      (overlapGap_nonneg d N G (fun k ↦ (hx0 k).le) hx1 hc.le ht.le u)
  have hd : 0 < 1 / (d : ℝ) ^ 2 := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  exact mul_neg_of_pos_of_neg hd (by linarith)

end NonnegPhase

section Budget

/-- The gap between the concave rate function and its chord on `[a, 1]`, in closed form. -/
theorem rateAuxFunc_sub_chord {c t a y : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hy0 : 0 ≤ y)
    (hy : y ≤ 1) :
    rateAuxFunc c t y - (rateAuxFunc c t a + (y - a) / (1 - a) * (c - rateAuxFunc c t a)) =
      c * Real.exp (-c * t) * (1 - Real.exp (-c * t)) * (y - a) * (1 - y) /
        ((y + (1 - y) * Real.exp (-c * t)) * (a + (1 - a) * Real.exp (-c * t))) := by
  rw [rateAuxFunc_def, rateAuxFunc_def]
  set e := Real.exp (-c * t)
  have he0 : 0 < e := Real.exp_pos _
  have hDa : 0 < a + (1 - a) * e := by nlinarith
  have hDy : 0 < y + (1 - y) * e := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp
    · nlinarith
  have h1a : (1 - a) ≠ 0 := by linarith
  field_simp
  ring

/-- Chord bound for the concave rate function on `[a, 1]`. -/
theorem rateAuxFunc_chord {c t a y : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ha : 0 < a) (hay : a ≤ y)
    (hy : y ≤ 1) (ha1 : a < 1) :
    rateAuxFunc c t a + (y - a) / (1 - a) * (c - rateAuxFunc c t a) ≤ rateAuxFunc c t y := by
  have key := rateAuxFunc_sub_chord (c := c) (t := t) ha.le ha1 (ha.le.trans hay) hy
  have he0 : 0 < Real.exp (-c * t) := Real.exp_pos _
  have he1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnn : 0 ≤ c * Real.exp (-c * t) * (1 - Real.exp (-c * t)) * (y - a) * (1 - y) /
      ((y + (1 - y) * Real.exp (-c * t)) * (a + (1 - a) * Real.exp (-c * t))) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc he0.le) (by linarith))
        (by linarith)) (by linarith)
    · exact mul_nonneg (by nlinarith) (by nlinarith)
  linarith

/-- Strict chord bound in the interior, for `c, t > 0`. -/
theorem rateAuxFunc_chord_strict {c t a y : ℝ} (hc : 0 < c) (ht : 0 < t) (ha : 0 < a)
    (hay : a < y) (hy : y < 1) :
    rateAuxFunc c t a + (y - a) / (1 - a) * (c - rateAuxFunc c t a) < rateAuxFunc c t y := by
  have key := rateAuxFunc_sub_chord (c := c) (t := t) ha.le (hay.trans hy) (ha.le.trans hay.le)
    hy.le
  have he0 : 0 < Real.exp (-c * t) := Real.exp_pos _
  have he1 : Real.exp (-c * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos : 0 < c * Real.exp (-c * t) * (1 - Real.exp (-c * t)) * (y - a) * (1 - y) /
      ((y + (1 - y) * Real.exp (-c * t)) * (a + (1 - a) * Real.exp (-c * t))) := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (mul_pos hc he0) (by linarith)) (by linarith))
        (by linarith)
    · exact mul_pos (by nlinarith) (by nlinarith)
  linarith

variable {d K N : ℕ} [NeZero d]

/-- Number of constituent duals containing `u`. -/
noncomputable def dualMult (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (u : PhaseSpace d) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦ u ∈ sympDual (G k)).card

omit [NeZero d] in
theorem dualWeightSum_uniform (G : Fin N → AddSubgroup (PhaseSpace d)) (u : PhaseSpace d) :
    dualWeightSum d N G (fun _ ↦ 1 / (N : ℝ)) u = dualMult d N G u / N := by
  classical
  rw [dualWeightSum_def, dualMult, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

omit [NeZero d] in
theorem overlapGap_uniform (G : Fin N → AddSubgroup (PhaseSpace d)) (c t : ℝ)
    (u : PhaseSpace d) :
    overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t =
      dualMult d N G u * rateAuxFunc c t (1 / N) - rateAuxFunc c t (dualMult d N G u / N) := by
  classical
  rw [overlapGap_def, dualWeightSum_uniform, dualMult, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

theorem two_le_dualMult {G : Fin N → AddSubgroup (PhaseSpace d)} {u : PhaseSpace d}
    (hu : u ∈ dualOverlapSet d N G) : 2 ≤ dualMult d N G u := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := mem_dualOverlapSet.mp hu
  rw [dualMult]
  exact Finset.one_lt_card.mpr ⟨i, by simpa using hi, j, by simpa using hj, hij⟩

omit [NeZero d] in
theorem dualMult_le (G : Fin N → AddSubgroup (PhaseSpace d)) (u : PhaseSpace d) :
    dualMult d N G u ≤ N := by
  classical
  rw [dualMult]
  exact (Finset.card_filter_le _ _).trans (by simp)

omit [NeZero d] in
/-- For uniform weights the overlap gap at `u` is at most a `(m_u - 1)/(N - 1)` fraction of the
leading defect `N f(1/N) - c`. -/
theorem overlapGap_uniform_le (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N) {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) {u : PhaseSpace d} (hm : 1 ≤ dualMult d N G u) :
    overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t ≤
      ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (N * rateAuxFunc c t (1 / N) - c) := by
  rw [overlapGap_uniform]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm1 : (1 : ℝ) ≤ dualMult d N G u := by exact_mod_cast hm
  have hmN : (dualMult d N G u : ℝ) ≤ N := by exact_mod_cast dualMult_le G u
  have hchord := rateAuxFunc_chord (a := 1 / (N : ℝ)) (y := dualMult d N G u / N) hc ht
    (by positivity) (div_le_div_of_nonneg_right hm1 (by linarith))
    ((div_le_one (by linarith)).mpr hmN) ((div_lt_one (by linarith)).mpr (by linarith))
  have hfrac : ((dualMult d N G u : ℝ) / N - 1 / N) / (1 - 1 / N) =
      ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) := by
    field_simp
  rw [hfrac] at hchord
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have expand : ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (N * rateAuxFunc c t (1 / N) - c) =
      ((dualMult d N G u : ℝ) - 1) * rateAuxFunc c t (1 / N) -
        ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (c - rateAuxFunc c t (1 / N)) := by
    field_simp
    ring
  rw [expand]
  linarith

omit [NeZero d] in
/-- Strict form of `overlapGap_uniform_le` when `u` lies in some but not all of the duals. -/
theorem overlapGap_uniform_lt (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) {u : PhaseSpace d} (hm : 2 ≤ dualMult d N G u)
    (hmN : dualMult d N G u < N) :
    overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t <
      ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (N * rateAuxFunc c t (1 / N) - c) := by
  rw [overlapGap_uniform]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm2 : (2 : ℝ) ≤ dualMult d N G u := by exact_mod_cast hm
  have hmN' : (dualMult d N G u : ℝ) < N := by exact_mod_cast hmN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hchord := rateAuxFunc_chord_strict (a := 1 / (N : ℝ)) (y := dualMult d N G u / N) hc ht
    (by positivity) (div_lt_div_of_pos_right (by linarith) hNpos)
    ((div_lt_one hNpos).mpr hmN')
  have hfrac : ((dualMult d N G u : ℝ) / N - 1 / N) / (1 - 1 / N) =
      ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) := by
    field_simp
  rw [hfrac] at hchord
  have expand : ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (N * rateAuxFunc c t (1 / N) - c) =
      ((dualMult d N G u : ℝ) - 1) * rateAuxFunc c t (1 / N) -
        ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (c - rateAuxFunc c t (1 / N)) := by
    field_simp
    ring
  rw [expand]
  linarith

/-- Overlap budget of the channel `α`. -/
noncomputable def overlapBudget (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (α : PhaseSpace d) : ℝ :=
  ∑ u ∈ (dualOverlapSet d N G).erase 0,
    max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) * ((dualMult d N G u : ℝ) - 1)

/-- The boundary condition: some overlap point with negative phase lies in fewer than `N` duals,
so the chord bound is strict there. -/
def BudgetSlack (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (α : PhaseSpace d) : Prop :=
  ∃ u ∈ (dualOverlapSet d N G).erase 0,
    0 < -(WeylHeisenberg.rootOfUnity (-sympInner α u)).re ∧ dualMult d N G u < N

/-- **Budget criterion.** A uniform mixture of `N ≥ 2` isotropic semigroups is eternally
non-Markovian as soon as one uncovered channel has overlap budget below `N - 1`, or exactly
`N - 1` with some slack in the chord bound. -/
theorem theorem2_budget_general (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hbudget : overlapBudget d N G α < N - 1 ∨
      (overlapBudget d N G α ≤ N - 1 ∧ BudgetSlack d N G α)) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : ∀ _k : Fin N, (0 : ℝ) < 1 / N := fun _ ↦ by positivity
  have hx1 : ∑ _k : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [mix_ENM_iff hx0 hx1 hK hcard hc]
  refine ⟨α, hα, hunc, fun t ht ↦ ?_⟩
  rw [decayRate_mixWeights_uncovered d K N G (fun k ↦ (hx0 k).le) hx1 hK hcard c t hα hunc]
  set F := rateAuxFunc c t (1 / N)
  set D := N * F - c with hDdef
  have hsumF : ∑ _k : Fin N, rateAuxFunc c t (1 / N) = N * F := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : 0 < D := by
    have := sum_rateAuxFunc_gt_of_pos hN hc ht hx0 hx1
    rw [hsumF] at this
    linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hterm : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      -((WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
          overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t) ≤
        max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
          ((dualMult d N G u : ℝ) - 1) * (D / (N - 1)) := by
    intro u hu
    have hm := two_le_dualMult (Finset.mem_erase.mp hu).2
    have hM0 := overlapGap_nonneg d N G (fun k ↦ (hx0 k).le) hx1 hc.le ht.le u
    have hM1 := overlapGap_uniform_le G hN hc.le ht.le (u := u) (by omega)
    set ρ := (WeylHeisenberg.rootOfUnity (-sympInner α u)).re
    set M := overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t
    have hmax : -ρ ≤ max 0 (-ρ) := le_max_right _ _
    have hmax0 : 0 ≤ max 0 (-ρ) := le_max_left _ _
    have hM1' : M ≤ ((dualMult d N G u : ℝ) - 1) * (D / (N - 1)) := by
      rw [hDdef]
      convert hM1 using 1
      ring
    calc -(ρ * M) = (-ρ) * M := by ring
      _ ≤ max 0 (-ρ) * M := mul_le_mul_of_nonneg_right hmax hM0
      _ ≤ max 0 (-ρ) * (((dualMult d N G u : ℝ) - 1) * (D / (N - 1))) :=
          mul_le_mul_of_nonneg_left hM1' hmax0
      _ = _ := by ring
  have hsum_eq : -∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
        overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t =
      ∑ u ∈ (dualOverlapSet d N G).erase 0,
        -((WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
          overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t) := by rw [Finset.sum_neg_distrib]
  have hbudget_eq : overlapBudget d N G α * (D / (N - 1)) =
      ∑ u ∈ (dualOverlapSet d N G).erase 0,
        max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
          ((dualMult d N G u : ℝ) - 1) * (D / (N - 1)) := by
    rw [overlapBudget, Finset.sum_mul]
  have hbound : -∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
        overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t < D := by
    rw [hsum_eq]
    rcases hbudget with hlt | ⟨hle, u₀, hu₀, hρ₀, hm₀⟩
    · have hB : overlapBudget d N G α * (D / (N - 1)) < D := by
        rw [mul_div_assoc', div_lt_iff₀ hN1]
        nlinarith
      exact lt_of_le_of_lt (hbudget_eq ▸ Finset.sum_le_sum hterm) hB
    · have hB : overlapBudget d N G α * (D / (N - 1)) ≤ D := by
        rw [mul_div_assoc', div_le_iff₀ hN1]
        nlinarith
      have hstrict : -((WeylHeisenberg.rootOfUnity (-sympInner α u₀)).re *
            overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u₀ t) <
          max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u₀)).re) *
            ((dualMult d N G u₀ : ℝ) - 1) * (D / (N - 1)) := by
        have hm := two_le_dualMult (Finset.mem_erase.mp hu₀).2
        have hlt := overlapGap_uniform_lt G hN hc ht hm hm₀
        rw [max_eq_right hρ₀.le]
        have hlt' : overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u₀ t <
            ((dualMult d N G u₀ : ℝ) - 1) * (D / (N - 1)) := by
          rw [hDdef]
          convert hlt using 1
          ring
        nlinarith
      exact lt_of_lt_of_le (hbudget_eq ▸ Finset.sum_lt_sum hterm ⟨u₀, hu₀, hstrict⟩) hB
  have hd : 0 < 1 / (d : ℝ) ^ 2 := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  refine mul_neg_of_pos_of_neg hd ?_
  rw [hsumF]
  linarith

/-- The budget criterion in its simplest form. -/
theorem theorem2_budget (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hbudget : overlapBudget d N G α < N - 1) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) :=
  theorem2_budget_general G hK hcard hN hc hα hunc (Or.inl hbudget)

/-- The budget criterion contains the repaired Theorem 2 for uniform weights: an orthogonal
uncovered channel has zero budget. -/
theorem overlapBudget_eq_zero_of_orth (G : Fin N → AddSubgroup (PhaseSpace d))
    {α : PhaseSpace d} (horth : ∀ u ∈ dualOverlapSet d N G, sympInner α u = 0) :
    overlapBudget d N G α = 0 := by
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [horth u (Finset.mem_erase.mp hu).2, neg_zero, WeylHeisenberg.rootOfUnity_zero,
    Complex.one_re]
  simp

end Budget

end WeylOpen
