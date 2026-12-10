import WeylOpen.Theorem2Sharp

/-!
# An overlap budget for arbitrary weights

The budget criterion of `Theorem2Sharp` uses uniform weights. For arbitrary positive weights the
uniform chord bound fails (the ratio `M(u, t) / D(t)` can exceed `(m_u - 1)/(N - 1)`), but a
weighted version holds at every time. Write `g(y) = f(y)/y = c/(y + (1 - y) e^{-ct})`, let
`b < 1` bound every weight from above and `a_u > 0` bound from below the weights of the duals
containing `u`. Then

* `f(x_k) ≤ x_k g(a_u)` for those weights, since `g` is decreasing;
* the chord of `f` from `a_u` to `1` lies below `f(X_u)`;
* `D(t) = Σ_k f(x_k) - c = Σ_k x_k (g(x_k) - c) ≥ g(b) - c`;
* `(g(a) - c)/(1 - a) ≤ b/(a(1 - b)) · (g(b) - c)` for `a ≤ b`.

Together: `M(u, t) ≤ β_u D(t)` with `β_u = (X_u - a_u) b / (a_u (1 - b))`
(`overlapGap_le_weighted`). For uniform weights `a_u = b = 1/N` and `β_u = (m_u - 1)/(N - 1)`, the
uniform chord bound. The weighted budget `Σ_{u ∈ S_int \ 0} max(0, -Re ω^{-α∧u}) β_u < 1` on an
uncovered channel then forces eternal non-Markovianity (`theorem2_weighted_budget`).
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

section Auxiliary

variable {c t : ℝ}

/-- `f(y) ≤ y c/(a + (1 - a) e^{-ct})` for `a ≤ y`: the slope `f(y)/y` decreases. -/
theorem rateAuxFunc_le_mul_slope (hc : 0 ≤ c) (ht : 0 ≤ t) {a y : ℝ} (ha : 0 < a)
    (hay : a ≤ y) :
    rateAuxFunc c t y ≤ y * (c / (a + (1 - a) * Real.exp (-c * t))) := by
  rw [rateAuxFunc_def]
  set e := Real.exp (-c * t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hDa : 0 < a + (1 - a) * e := by nlinarith
  have hDy : 0 < y + (1 - y) * e := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hDy hDa]
  have : 0 ≤ c * y * ((y - a) * (1 - e)) :=
    mul_nonneg (mul_nonneg hc (by linarith)) (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- `D(t) ≥ g(b) - c` whenever every weight is at most `b`. -/
theorem sum_rateAuxFunc_sub_ge {N : ℕ} (hc : 0 ≤ c) (ht : 0 ≤ t) {x : Fin N → ℝ}
    (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) {b : ℝ} (hb : ∀ k, x k ≤ b) (hb1 : b ≤ 1) :
    c / (b + (1 - b) * Real.exp (-c * t)) - c ≤ ∑ k, rateAuxFunc c t (x k) - c := by
  set e := Real.exp (-c * t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : ∀ k, x k * (c / (b + (1 - b) * e) - c) ≤ rateAuxFunc c t (x k) - c * x k := by
    intro k
    have hxk := hx0 k
    have hxb := hb k
    have hDb : 0 < b + (1 - b) * e := by nlinarith
    have hDx : 0 < x k + (1 - x k) * e := by nlinarith
    rw [rateAuxFunc_def]
    rw [show c * x k / (x k + (1 - x k) * e) - c * x k = x k * (c / (x k + (1 - x k) * e) - c) by
      field_simp]
    refine mul_le_mul_of_nonneg_left ?_ hxk.le
    have : c / (b + (1 - b) * e) ≤ c / (x k + (1 - x k) * e) :=
      div_le_div_of_nonneg_left hc hDx (by nlinarith)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [← Finset.sum_mul, hx1, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1,
    mul_one] at hsum
  exact hsum

/-- `(g(a) - c)/(1 - a) ≤ b/(a(1 - b)) · (g(b) - c)` for `0 < a ≤ b < 1`. -/
theorem slope_ratio_le (hc : 0 ≤ c) (ht : 0 ≤ t) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b < 1) :
    (c / (a + (1 - a) * Real.exp (-c * t)) - c) / (1 - a) ≤
      b / (a * (1 - b)) * (c / (b + (1 - b) * Real.exp (-c * t)) - c) := by
  set e := Real.exp (-c * t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hDa : 0 < a + (1 - a) * e := by nlinarith
  have hDb : 0 < b + (1 - b) * e := by nlinarith
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hL : (c / (a + (1 - a) * e) - c) / (1 - a) = c * (1 - e) / (a + (1 - a) * e) := by
    field_simp
    ring
  have hR : b / (a * (1 - b)) * (c / (b + (1 - b) * e) - c) =
      c * (1 - e) * b / (a * (b + (1 - b) * e)) := by
    field_simp
    ring
  rw [hL, hR, div_le_div_iff₀ hDa (by positivity)]
  have : 0 ≤ c * (1 - e) := mul_nonneg hc (by linarith)
  have : 0 ≤ c * (1 - e) * ((b - a) * e) := by
    have : 0 ≤ b - a := by linarith
    positivity
  nlinarith

end Auxiliary

section Weighted

variable {d K N : ℕ} [NeZero d]

omit [NeZero d] in
/-- **Weighted overlap bound.** `M(u, t) ≤ (X_u - a) b / (a (1 - b)) · D(t)` when `a > 0` bounds
from below the weights of the duals containing `u`, `b < 1` bounds every weight from above, and
`u` lies in at least one dual. -/
theorem overlapGap_le_weighted (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {u : PhaseSpace d} {a b : ℝ} (ha : 0 < a) (hau : ∀ k, u ∈ sympDual (G k) → a ≤ x k)
    (hb : ∀ k, x k ≤ b) (hb1 : b < 1) (hmem : ∃ k, u ∈ sympDual (G k)) :
    overlapGap d N G x c u t ≤
      (dualWeightSum d N G x u - a) * b / (a * (1 - b)) *
        (∑ k, rateAuxFunc c t (x k) - c) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hmem
  set X := dualWeightSum d N G x u with hXdef
  have hX : X = ∑ k, if u ∈ sympDual (G k) then x k else 0 := by
    rw [hXdef, dualWeightSum_def]
  have hab : a ≤ b := (hau k₀ hk₀).trans (hb k₀)
  have hXa : a ≤ X := by
    rw [hX]
    calc a ≤ x k₀ := hau k₀ hk₀
      _ = if u ∈ sympDual (G k₀) then x k₀ else 0 := by simp [hk₀]
      _ ≤ _ := Finset.single_le_sum (f := fun k ↦ if u ∈ sympDual (G k) then x k else 0)
          (fun k _ ↦ by split_ifs <;> simp [(hx0 k).le]) (Finset.mem_univ k₀)
  have hX1 : X ≤ 1 := by
    rw [hX, ← hx1]
    exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp [(hx0 k).le]
  have ha1 : a < 1 := lt_of_le_of_lt hab hb1
  -- step 1: the sum of slopes
  have hsum : (∑ k, if u ∈ sympDual (G k) then rateAuxFunc c t (x k) else 0) ≤
      X * (c / (a + (1 - a) * Real.exp (-c * t))) := by
    rw [hX, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · exact rateAuxFunc_le_mul_slope hc ht ha (hau k hk)
    · simp
  -- step 2: chord bound at X
  have hchord := rateAuxFunc_chord (c := c) (t := t) hc ht ha hXa hX1 ha1
  have hfa : rateAuxFunc c t a = a * (c / (a + (1 - a) * Real.exp (-c * t))) := by
    rw [rateAuxFunc_def, mul_div_assoc', mul_comm a c]
  have hM : overlapGap d N G x c u t ≤
      (X - a) * ((c / (a + (1 - a) * Real.exp (-c * t)) - c) / (1 - a)) := by
    rw [overlapGap_def]
    have h1a : (1 - a) ≠ 0 := by linarith
    have : X * (c / (a + (1 - a) * Real.exp (-c * t))) -
        (rateAuxFunc c t a + (X - a) / (1 - a) * (c - rateAuxFunc c t a)) =
        (X - a) * ((c / (a + (1 - a) * Real.exp (-c * t)) - c) / (1 - a)) := by
      rw [hfa]
      field_simp
      ring
    change (∑ k, if u ∈ sympDual (G k) then rateAuxFunc c t (x k) else 0) -
      rateAuxFunc c t X ≤ _
    linarith
  -- step 3: compare with D
  have hD := sum_rateAuxFunc_sub_ge hc ht hx0 hx1 hb hb1.le
  have hratio := slope_ratio_le hc ht ha hab hb1
  have hXa0 : 0 ≤ X - a := by linarith
  have hb0 : 0 ≤ b / (a * (1 - b)) := div_nonneg (ha.le.trans hab) (mul_nonneg ha.le (by linarith))
  calc overlapGap d N G x c u t
      ≤ (X - a) * ((c / (a + (1 - a) * Real.exp (-c * t)) - c) / (1 - a)) := hM
    _ ≤ (X - a) * (b / (a * (1 - b)) * (c / (b + (1 - b) * Real.exp (-c * t)) - c)) :=
        mul_le_mul_of_nonneg_left hratio hXa0
    _ ≤ (X - a) * (b / (a * (1 - b)) * (∑ k, rateAuxFunc c t (x k) - c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hb0) hXa0
    _ = _ := by ring

/-- Weighted overlap budget of the channel `α`, for lower bounds `a u` and an upper bound `b`. -/
noncomputable def weightedBudget (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (a : PhaseSpace d → ℝ) (b : ℝ) (α : PhaseSpace d) : ℝ :=
  ∑ u ∈ (dualOverlapSet d N G).erase 0,
    max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
      ((dualWeightSum d N G x u - a u) * b / (a u * (1 - b)))

/-- **Weighted budget criterion.** For positive weights bounded above by `b < 1` and lower bounds
`a u > 0` on the weights of the duals through each overlap point, an uncovered channel with
weighted budget below `1` makes the mixture eternally non-Markovian. -/
theorem theorem2_weighted_budget (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k, Nat.card (G k) = K)
    (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) {a : PhaseSpace d → ℝ} {b : ℝ}
    (ha : ∀ u ∈ (dualOverlapSet d N G).erase 0, 0 < a u ∧ ∀ k, u ∈ sympDual (G k) → a u ≤ x k)
    (hb : ∀ k, x k ≤ b) (hb1 : b < 1)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hbudget : weightedBudget d N G x a b α < 1) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G x c) := by
  rw [mix_ENM_iff hx0 hx1 hK hcard hc]
  refine ⟨α, hα, hunc, fun t ht ↦ ?_⟩
  rw [decayRate_mixWeights_uncovered d K N G (fun k ↦ (hx0 k).le) hx1 hK hcard c t hα hunc]
  set D := ∑ k, rateAuxFunc c t (x k) - c with hDdef
  have hD : 0 < D := by
    have := sum_rateAuxFunc_gt_of_pos hN hc ht hx0 hx1
    linarith
  have hterm : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      -((WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapGap d N G x c u t) ≤
        max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
          ((dualWeightSum d N G x u - a u) * b / (a u * (1 - b))) * D := by
    intro u hu
    obtain ⟨hau0, hau⟩ := ha u hu
    obtain ⟨i, j, _, hi, _⟩ := mem_dualOverlapSet.mp (Finset.mem_erase.mp hu).2
    have hM0 := overlapGap_nonneg d N G (fun k ↦ (hx0 k).le) hx1 hc.le ht.le u
    have hM1 := overlapGap_le_weighted G hx0 hx1 hc.le ht.le hau0 hau hb hb1 ⟨i, hi⟩
    set ρ := (WeylHeisenberg.rootOfUnity (-sympInner α u)).re
    set M := overlapGap d N G x c u t
    have hmax : -ρ ≤ max 0 (-ρ) := le_max_right _ _
    have hmax0 : 0 ≤ max 0 (-ρ) := le_max_left _ _
    calc -(ρ * M) = (-ρ) * M := by ring
      _ ≤ max 0 (-ρ) * M := mul_le_mul_of_nonneg_right hmax hM0
      _ ≤ max 0 (-ρ) * ((dualWeightSum d N G x u - a u) * b / (a u * (1 - b)) * D) :=
          mul_le_mul_of_nonneg_left hM1 hmax0
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  change -_ ≤ weightedBudget d N G x a b α * D at hsum
  have hd : 0 < 1 / (d : ℝ) ^ 2 := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  refine mul_neg_of_pos_of_neg hd ?_
  have : weightedBudget d N G x a b α * D < D := by nlinarith
  linarith

/-- For uniform weights, with `a u = b = 1/N`, the weighted budget is the uniform budget divided by
`N - 1`. -/
theorem weightedBudget_uniform (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N)
    (α : PhaseSpace d) :
    weightedBudget d N G (fun _ ↦ 1 / (N : ℝ)) (fun _ ↦ 1 / (N : ℝ)) (1 / N) α =
      overlapBudget d N G α / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [weightedBudget, overlapBudget, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [dualWeightSum_uniform]
  field_simp

end Weighted

end WeylOpen
