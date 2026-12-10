import WeylOpen.Theorem2Sharp
import WeylOpen.DephasingClassification

/-!
# Exact rates of uniform mixtures

For uniform weights `x_k = 1/N` the overlap gap factors exactly through the leading defect
`D(t) = N f(1/N) - c`:

  `M(u, t) = ψ_{m_u}(e^{-ct}) D(t)`,   `ψ_m(e) = m (m - 1) / ((N - 1)(m + (N - m) e))`,

where `m_u` counts the duals containing `u` (`overlapGap_uniform_eq`). Every decay rate is then

  `d² γ_α = n_α (d²/K) f(1/N) - D(t) Φ_α(e^{-ct})`,   `Φ_α(e) = 1 + Σ_{u ∈ S_int \ 0} Re ω^{-α∧u} ψ_{m_u}(e)`,

with `n_α` the number of constituents containing `α` (`decayRate_uniform_eq`). For an uncovered
channel the sign of `γ_α(t)` is the opposite of the sign of the profile `Φ_α`, so

* `uncovered_eternally_negative_iff`: `γ_α < 0` for all `t > 0` iff `Φ_α > 0` on `(0, 1)`.
* `budget_law_of_nonpos_phase`: if every phase `Re ω^{-α∧u}` on `S_int \ 0` is nonpositive, the
  channel is eternally negative iff its overlap budget is below `N - 1`, or equal to `N - 1` with
  slack. This is the converse of `theorem2_budget_general` in that case.
* `exists_pos_rate_of_signedBudget_lt` and `eventually_neg_of_signedBudget_gt`: in general the
  large-time sign is governed by the signed budget `P_α = Σ_{u ∈ S_int \ 0} Re ω^{-α∧u} (m_u - 1)`,
  since `Φ_α(e) → 1 + P_α/(N - 1)` as `e → 0`.
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

section Weight

/-- The overlap weight `ψ_m(e) = m (m - 1) / ((N - 1)(m + (N - m) e))`. -/
noncomputable def overlapWeight (N m : ℕ) (e : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) / (((N : ℝ) - 1) * ((m : ℝ) + ((N : ℝ) - m) * e))

variable {N m : ℕ} {e : ℝ}

theorem overlapWeight_den_pos (hN : 1 ≤ N) (hmN : m ≤ N) (he : 0 < e) :
    0 < (m : ℝ) + ((N : ℝ) - m) * e := by
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, sub_zero, zero_add]
    positivity
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

theorem overlapWeight_self (hN : 2 ≤ N) (e : ℝ) : overlapWeight N N e = 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [overlapWeight, sub_self, zero_mul, add_zero]
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (N : ℝ) ≠ 0 := by linarith
  field_simp

theorem overlapWeight_nonneg (hN : 2 ≤ N) (hmN : m ≤ N) (he : 0 < e) :
    0 ≤ overlapWeight N m e := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden := overlapWeight_den_pos (by omega) hmN he
  have hnum : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  exact div_nonneg hnum (mul_nonneg (by linarith) hden.le)

/-- `ψ_m(e) = ((m - 1)/(N - 1)) · m/(m + (N - m) e)`. -/
theorem overlapWeight_eq (hN : 2 ≤ N) (hmN : m ≤ N) (he : 0 < e) :
    overlapWeight N m e =
      ((m : ℝ) - 1) / ((N : ℝ) - 1) * ((m : ℝ) / ((m : ℝ) + ((N : ℝ) - m) * e)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden := overlapWeight_den_pos (by omega) hmN he
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [overlapWeight]
  field_simp

/-- Upper bound `ψ_m(e) ≤ (m - 1)/(N - 1)`, the value at `e = 0`. -/
theorem overlapWeight_le (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) (he : 0 < e) :
    overlapWeight N m e ≤ ((m : ℝ) - 1) / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hden := overlapWeight_den_pos (by omega) hmN he
  rw [overlapWeight_eq hN hmN he]
  have hw : 0 ≤ ((m : ℝ) - 1) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hfrac : (m : ℝ) / ((m : ℝ) + ((N : ℝ) - m) * e) ≤ 1 :=
    (div_le_one hden).mpr (by nlinarith)
  calc ((m : ℝ) - 1) / ((N : ℝ) - 1) * ((m : ℝ) / ((m : ℝ) + ((N : ℝ) - m) * e))
      ≤ ((m : ℝ) - 1) / ((N : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left hfrac hw
    _ = _ := mul_one _

/-- Strict upper bound for `2 ≤ m < N` and `e > 0`. -/
theorem overlapWeight_lt (hm : 2 ≤ m) (hmN : m < N) (he : 0 < e) :
    overlapWeight N m e < ((m : ℝ) - 1) / ((N : ℝ) - 1) := by
  have hN : 2 ≤ N := by omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) < N := by exact_mod_cast hmN
  have hden := overlapWeight_den_pos (N := N) (m := m) (by omega) hmN.le he
  rw [overlapWeight_eq hN hmN.le he]
  have hw : 0 < ((m : ℝ) - 1) / ((N : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hfrac : (m : ℝ) / ((m : ℝ) + ((N : ℝ) - m) * e) < 1 :=
    (div_lt_one hden).mpr (by nlinarith)
  calc ((m : ℝ) - 1) / ((N : ℝ) - 1) * ((m : ℝ) / ((m : ℝ) + ((N : ℝ) - m) * e))
      < ((m : ℝ) - 1) / ((N : ℝ) - 1) * 1 := mul_lt_mul_of_pos_left hfrac hw
    _ = _ := mul_one _

/-- Lower bound `ψ_m(e) ≥ ((m - 1)/(N - 1))(1 - N e)`: `ψ_m(e) → (m - 1)/(N - 1)` as `e → 0`. -/
theorem le_overlapWeight (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) (he : 0 < e) :
    ((m : ℝ) - 1) / ((N : ℝ) - 1) * (1 - N * e) ≤ overlapWeight N m e := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hden := overlapWeight_den_pos (by omega) hmN he
  rw [overlapWeight_eq hN hmN he]
  have hw : 0 ≤ ((m : ℝ) - 1) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [le_div_iff₀ hden]
  have h1 : 0 ≤ (N : ℝ) * e * (((N : ℝ) - m) * e) := by
    have : 0 ≤ (N : ℝ) - m := by linarith
    positivity
  have h2 : 0 ≤ ((N : ℝ) * m - ((N : ℝ) - m)) * e := mul_nonneg (by nlinarith) he.le
  nlinarith

end Weight

section Factorization

variable {d K N : ℕ} [NeZero d]

/-- `f(m/n) = c m / (m + (n - m) e^{-ct})`. -/
theorem rateAuxFunc_div {c t m n : ℝ} (hn : n ≠ 0) (_hden : m + (n - m) * Real.exp (-c * t) ≠ 0) :
    rateAuxFunc c t (m / n) = c * m / (m + (n - m) * Real.exp (-c * t)) := by
  rw [rateAuxFunc_def]
  have h : m / n + (1 - m / n) * Real.exp (-c * t) =
      (m + (n - m) * Real.exp (-c * t)) / n := by
    field_simp
  rw [h]
  field_simp

omit [NeZero d] in
/-- **Exact factorization of the overlap gap** for uniform weights:
`M(u, t) = ψ_{m_u}(e^{-ct}) · (N f(1/N) - c)`. -/
theorem overlapGap_uniform_eq (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N) (c t : ℝ)
    (u : PhaseSpace d) :
    overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t =
      overlapWeight N (dualMult d N G u) (Real.exp (-c * t)) *
        (N * rateAuxFunc c t (1 / N) - c) := by
  rw [overlapGap_uniform]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : 0 < Real.exp (-c * t) := Real.exp_pos _
  have hmN : dualMult d N G u ≤ N := dualMult_le G u
  have hden := overlapWeight_den_pos (by omega) hmN he
  have hden1 := overlapWeight_den_pos (N := N) (m := 1) (by omega) (by omega) he
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hF : rateAuxFunc c t (1 / N) =
      c * 1 / (1 + ((N : ℝ) - 1) * Real.exp (-c * t)) := by
    have := rateAuxFunc_div (c := c) (t := t) (m := 1) hNne (by simpa using hden1.ne')
    simpa using this
  have hM : rateAuxFunc c t ((dualMult d N G u : ℝ) / N) =
      c * (dualMult d N G u : ℝ) / ((dualMult d N G u : ℝ) +
        ((N : ℝ) - dualMult d N G u) * Real.exp (-c * t)) :=
    rateAuxFunc_div hNne hden.ne'
  rw [hF, hM, overlapWeight]
  simp only [Nat.cast_one] at hden1
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 →
      A = 1 + ((N : ℝ) - 1) * Real.exp (-c * t) →
      B = (dualMult d N G u : ℝ) + ((N : ℝ) - dualMult d N G u) * Real.exp (-c * t) →
      (dualMult d N G u : ℝ) * (c * 1 / A) - c * (dualMult d N G u : ℝ) / B =
        (dualMult d N G u : ℝ) * ((dualMult d N G u : ℝ) - 1) / (((N : ℝ) - 1) * B) *
          ((N : ℝ) * (c * 1 / A) - c) := by
    intro A B hA hB hAe hBe
    field_simp
    subst hAe hBe
    ring
  exact key _ _ hden1.ne' hden.ne' rfl rfl

/-- The rate profile `Φ_α(e) = 1 + Σ_{u ∈ S_int \ 0} Re ω^{-α∧u} ψ_{m_u}(e)`. -/
noncomputable def rateProfile (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (α : PhaseSpace d) (e : ℝ) : ℝ :=
  1 + ∑ u ∈ (dualOverlapSet d N G).erase 0,
    (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapWeight N (dualMult d N G u) e

theorem uniform_weights_nonneg (N : ℕ) : ∀ _k : Fin N, (0 : ℝ) ≤ 1 / N :=
  fun _ ↦ by positivity

theorem uniform_weights_sum {N : ℕ} (hN : 1 ≤ N) : ∑ _k : Fin N, (1 / (N : ℝ)) = 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem overlap_sum_uniform_eq (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N) (c t : ℝ)
    (α : PhaseSpace d) :
    ∑ u ∈ (dualOverlapSet d N G).erase 0,
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
          overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t =
      (rateProfile d N G α (Real.exp (-c * t)) - 1) * (N * rateAuxFunc c t (1 / N) - c) := by
  rw [rateProfile, add_sub_cancel_left, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [overlapGap_uniform_eq G hN c t u]
  ring

/-- **Exact decay rates of a uniform mixture.** With `n_α` the number of constituents containing
`α`: `d² γ_α = n_α (d²/K) f(1/N) - (N f(1/N) - c) Φ_α(e^{-ct})`. -/
theorem decayRate_uniform_eq (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) (c t : ℝ) {α : PhaseSpace d} (hα : α ≠ 0)
    [DecidablePred (α ∈ G ·)] :
    decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α =
      (1 / (d : ℝ) ^ 2) *
        ((Finset.univ.filter (α ∈ G ·)).card * ((d : ℝ) ^ 2 / K) * rateAuxFunc c t (1 / N) -
          (N * rateAuxFunc c t (1 / N) - c) * rateProfile d N G α (Real.exp (-c * t))) := by
  rw [decayRate_mixWeights_covered d K N G (uniform_weights_nonneg N)
    (uniform_weights_sum (by omega)) hK hcard c t hα, overlap_sum_uniform_eq G hN c t α]
  congr 1
  set F := rateAuxFunc c t (1 / N)
  have hterm : ∀ j : Fin N,
      (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) * F =
        (if α ∈ G j then (d : ℝ) ^ 2 / K * F else 0) - F := by
    intro j
    rw [card_sympDual_eq_sq_div d K hK (hcard j)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- Exact rate of an uncovered channel: `d² γ_α = -(N f(1/N) - c) Φ_α(e^{-ct})`. -/
theorem decayRate_uniform_uncovered_eq (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) (c t : ℝ) {α : PhaseSpace d} (hα : α ≠ 0)
    (hunc : ∀ k, α ∉ G k) :
    decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α =
      -(1 / (d : ℝ) ^ 2) *
        ((N * rateAuxFunc c t (1 / N) - c) * rateProfile d N G α (Real.exp (-c * t))) := by
  classical
  rw [decayRate_uniform_eq G hK hcard hN c t hα]
  have h0 : (Finset.univ.filter (α ∈ G ·)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ hunc k)
  rw [h0]
  ring

/-- The leading defect `D(t) = N f(1/N) - c` is positive for `t > 0`. -/
theorem uniform_defect_pos (hN : 2 ≤ N) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < (N : ℝ) * rateAuxFunc c t (1 / N) - c := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h := sum_rateAuxFunc_gt_of_pos hN hc ht (x := fun _ : Fin N ↦ 1 / (N : ℝ))
    (fun _ ↦ by positivity) (uniform_weights_sum (by omega))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

end Factorization

section Criterion

variable {d K N : ℕ} [NeZero d]

/-- For `t > 0` an uncovered rate is negative iff the profile is positive. -/
theorem uncovered_rate_neg_iff (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k) :
    decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α < 0 ↔
      0 < rateProfile d N G α (Real.exp (-c * t)) := by
  rw [decayRate_uniform_uncovered_eq G hK hcard hN c t hα hunc]
  have hD := uniform_defect_pos hN hc ht
  have hd : 0 < 1 / (d : ℝ) ^ 2 := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : 0 ≤ -(1 / (d : ℝ) ^ 2) * (((N : ℝ) * rateAuxFunc c t (1 / N) - c) *
        rateProfile d N G α (Real.exp (-c * t))) := by
      have := mul_nonpos_of_nonneg_of_nonpos hD.le hle
      nlinarith
    linarith
  · intro h
    have := mul_pos hD h
    nlinarith

/-- For `t > 0` an uncovered rate is positive iff the profile is negative. -/
theorem uncovered_rate_pos_iff (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k) :
    0 < decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α ↔
      rateProfile d N G α (Real.exp (-c * t)) < 0 := by
  rw [decayRate_uniform_uncovered_eq G hK hcard hN c t hα hunc]
  have hD := uniform_defect_pos hN hc ht
  have hd : 0 < 1 / (d : ℝ) ^ 2 := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := mul_nonneg hD.le hle
    nlinarith
  · intro h
    have := mul_neg_of_pos_of_neg hD h
    nlinarith

theorem exp_neg_mem_Ioo {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < Real.exp (-c * t) ∧ Real.exp (-c * t) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- **Exact criterion.** An uncovered channel is negative for all `t > 0` iff its profile is
positive on `(0, 1)`. -/
theorem uncovered_eternally_negative_iff (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k) :
    (∀ t, 0 < t → decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α < 0) ↔
      ∀ e, 0 < e → e < 1 → 0 < rateProfile d N G α e := by
  constructor
  · intro h e he0 he1
    obtain ⟨t, ht, hte⟩ := exists_time_exp_eq hc he0 he1
    have := (uncovered_rate_neg_iff G hK hcard hN hc ht hα hunc).mp (h t ht)
    rwa [hte] at this
  · intro h t ht
    obtain ⟨he0, he1⟩ := exp_neg_mem_Ioo hc ht
    exact (uncovered_rate_neg_iff G hK hcard hN hc ht hα hunc).mpr (h _ he0 he1)

/-- Eternal non-Markovianity of a uniform mixture, decided by the profiles of the uncovered
channels. -/
theorem uniform_ENM_iff (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) ↔
      ∃ α : PhaseSpace d, α ≠ 0 ∧ (∀ k, α ∉ G k) ∧
        ∀ e, 0 < e → e < 1 → 0 < rateProfile d N G α e := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [mix_ENM_iff (fun _ ↦ by positivity) (uniform_weights_sum (by omega)) hK hcard hc]
  constructor
  · rintro ⟨α, hα, hunc, h⟩
    exact ⟨α, hα, hunc, (uncovered_eternally_negative_iff G hK hcard hN hc hα hunc).mp h⟩
  · rintro ⟨α, hα, hunc, h⟩
    exact ⟨α, hα, hunc, (uncovered_eternally_negative_iff G hK hcard hN hc hα hunc).mpr h⟩

end Criterion

section BudgetLaw

variable {d K N : ℕ} [NeZero d]

/-- The budget criterion, read on the profile: budget below `N - 1`, or `N - 1` with slack, makes
the profile positive for every `e > 0`. No sign condition on the phases is needed. -/
theorem rateProfile_pos_of_budget (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N)
    {α : PhaseSpace d} {e : ℝ} (he : 0 < e)
    (hbudget : overlapBudget d N G α < N - 1 ∨
      (overlapBudget d N G α ≤ N - 1 ∧ BudgetSlack d N G α)) :
    0 < rateProfile d N G α e := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hterm : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      -(max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
          ((dualMult d N G u : ℝ) - 1)) / ((N : ℝ) - 1) ≤
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
          overlapWeight N (dualMult d N G u) e := by
    intro u hu
    have hm := two_le_dualMult (Finset.mem_erase.mp hu).2
    have hψ0 := overlapWeight_nonneg hN (dualMult_le G u) he (N := N) (m := dualMult d N G u)
    have hψ1 := overlapWeight_le hN (by omega) (dualMult_le G u) he (m := dualMult d N G u)
    set ρ := (WeylHeisenberg.rootOfUnity (-sympInner α u)).re
    set ψ := overlapWeight N (dualMult d N G u) e
    have hmax : -ρ ≤ max 0 (-ρ) := le_max_right _ _
    have hmax0 : 0 ≤ max 0 (-ρ) := le_max_left _ _
    have h1 : -(max 0 (-ρ)) * ψ ≤ ρ * ψ := mul_le_mul_of_nonneg_right (by linarith) hψ0
    have h2 : max 0 (-ρ) * ψ ≤ max 0 (-ρ) * (((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hψ1 hmax0
    rw [neg_div, mul_div_assoc]
    linarith
  have hsum : ∑ u ∈ (dualOverlapSet d N G).erase 0,
      -(max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re) *
          ((dualMult d N G u : ℝ) - 1)) / ((N : ℝ) - 1) =
      -overlapBudget d N G α / ((N : ℝ) - 1) := by
    rw [overlapBudget, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [rateProfile]
  rcases hbudget with hlt | ⟨hle, u₀, hu₀, hρ₀, hm₀⟩
  · have hle := Finset.sum_le_sum hterm
    rw [hsum] at hle
    have : -overlapBudget d N G α / ((N : ℝ) - 1) > -1 := by
      rw [gt_iff_lt, lt_div_iff₀ hN1]
      linarith
    linarith
  · have hstrict : -(max 0 (-(WeylHeisenberg.rootOfUnity (-sympInner α u₀)).re) *
          ((dualMult d N G u₀ : ℝ) - 1)) / ((N : ℝ) - 1) <
        (WeylHeisenberg.rootOfUnity (-sympInner α u₀)).re *
          overlapWeight N (dualMult d N G u₀) e := by
      have hm := two_le_dualMult (Finset.mem_erase.mp hu₀).2
      have hψ1 := overlapWeight_lt hm hm₀ he
      set ρ := (WeylHeisenberg.rootOfUnity (-sympInner α u₀)).re
      rw [max_eq_right hρ₀.le, neg_div, mul_div_assoc]
      nlinarith
    have hlt := Finset.sum_lt_sum hterm ⟨u₀, hu₀, hstrict⟩
    rw [hsum] at hlt
    have : -overlapBudget d N G α / ((N : ℝ) - 1) ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hN1]
      linarith
    linarith

/-- With nonpositive phases the budget equals `-Σ Re ω^{-α∧u} (m_u - 1)`. -/
theorem overlapBudget_eq_of_nonpos (G : Fin N → AddSubgroup (PhaseSpace d)) {α : PhaseSpace d}
    (hneg : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re ≤ 0) :
    overlapBudget d N G α = ∑ u ∈ (dualOverlapSet d N G).erase 0,
      -(WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1) := by
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [max_eq_right (by linarith [hneg u hu])]

/-- Boundary without slack: with nonpositive phases and budget exactly `N - 1`, the profile
vanishes identically, so the uncovered rate is identically zero. -/
theorem rateProfile_eq_zero_of_tight (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N)
    {α : PhaseSpace d}
    (hneg : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re ≤ 0)
    (hB : overlapBudget d N G α = N - 1) (hns : ¬ BudgetSlack d N G α) (e : ℝ) :
    rateProfile d N G α e = 0 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  simp only [BudgetSlack, not_exists, not_and, not_lt] at hns
  have hterm : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapWeight N (dualMult d N G u) e =
        -(-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1)) /
          ((N : ℝ) - 1) := by
    intro u hu
    rcases (hneg u hu).lt_or_eq with hlt | heq
    · have hmN : dualMult d N G u = N :=
        le_antisymm (dualMult_le G u) (hns u hu (by linarith))
      rw [hmN, overlapWeight_self hN]
      field_simp
    · rw [heq]
      simp
  rw [rateProfile, Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← overlapBudget_eq_of_nonpos G hneg, hB]
  field_simp
  ring

/-- With nonpositive phases a positive profile on `(0, 1)` forces the budget condition. -/
theorem budget_of_rateProfile_pos (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N)
    {α : PhaseSpace d}
    (hneg : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re ≤ 0)
    (hpos : ∀ e, 0 < e → e < 1 → 0 < rateProfile d N G α e) :
    overlapBudget d N G α < N - 1 ∨
      (overlapBudget d N G α ≤ N - 1 ∧ BudgetSlack d N G α) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hBeq := overlapBudget_eq_of_nonpos G hneg
  have hle : overlapBudget d N G α ≤ N - 1 := by
    by_contra hgt
    push Not at hgt
    set B := overlapBudget d N G α with hBdef
    have hB0 : 0 < B := by linarith
    set e₀ := (B - (N - 1)) / (N * B) with he₀def
    have he₀ : 0 < e₀ := div_pos (by linarith) (by positivity)
    have he₀1 : e₀ < 1 := by
      rw [he₀def, div_lt_one (by positivity)]
      nlinarith
    have hNe : 1 - (N : ℝ) * e₀ = (N - 1) / B := by
      rw [he₀def]
      field_simp
      ring
    have hterm : ∀ u ∈ (dualOverlapSet d N G).erase 0,
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
            overlapWeight N (dualMult d N G u) e₀ ≤
          -(-(WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1)) *
            ((1 - N * e₀) / ((N : ℝ) - 1)) := by
      intro u hu
      have hm := two_le_dualMult (Finset.mem_erase.mp hu).2
      have hlow := le_overlapWeight hN (by omega) (dualMult_le G u) he₀ (m := dualMult d N G u)
      have hρ := hneg u hu
      have := mul_le_mul_of_nonpos_left hlow hρ
      calc _ ≤ (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
            (((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) * (1 - N * e₀)) := this
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hBeq, hNe] at hsum
    have hval : -B * ((N - 1) / B / ((N : ℝ) - 1)) = -1 := by
      field_simp
    rw [hval] at hsum
    have := hpos e₀ he₀ he₀1
    rw [rateProfile] at this
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨hle, ?_⟩
    by_contra hns
    have h0 := rateProfile_eq_zero_of_tight G hN hneg heq hns (1 / 2)
    have := hpos (1 / 2) (by norm_num) (by norm_num)
    linarith

/-- **Budget law for nonpositive phases.** If every phase on `S_int \ 0` is nonpositive, an
uncovered channel is negative for all `t > 0` iff its budget is below `N - 1`, or equal to `N - 1`
with slack. -/
theorem budget_law_of_nonpos_phase (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hneg : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re ≤ 0) :
    (∀ t, 0 < t → decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α < 0) ↔
      (overlapBudget d N G α < N - 1 ∨
        (overlapBudget d N G α ≤ N - 1 ∧ BudgetSlack d N G α)) := by
  rw [uncovered_eternally_negative_iff G hK hcard hN hc hα hunc]
  exact ⟨budget_of_rateProfile_pos G hN hneg,
    fun h e he _ ↦ rateProfile_pos_of_budget G hN he h⟩

/-- On the boundary without slack (nonpositive phases) the uncovered rate vanishes for all
`t`; the paper's `d = 4` counterexample is an instance. -/
theorem decayRate_eq_zero_of_tight (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) (c t : ℝ)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hneg : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re ≤ 0)
    (hB : overlapBudget d N G α = N - 1) (hns : ¬ BudgetSlack d N G α) :
    decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α = 0 := by
  rw [decayRate_uniform_uncovered_eq G hK hcard hN c t hα hunc,
    rateProfile_eq_zero_of_tight G hN hneg hB hns]
  ring

end BudgetLaw

section SignedBudget

variable {d K N : ℕ} [NeZero d]

/-- Signed budget `P_α = Σ_{u ∈ S_int \ 0} Re ω^{-α∧u} (m_u - 1)`. -/
noncomputable def signedBudget (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (α : PhaseSpace d) : ℝ :=
  ∑ u ∈ (dualOverlapSet d N G).erase 0,
    (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1)

/-- Total variation `A_α = Σ_{u ∈ S_int \ 0} |Re ω^{-α∧u}| (m_u - 1)`. -/
noncomputable def absBudget (d N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (α : PhaseSpace d) : ℝ :=
  ∑ u ∈ (dualOverlapSet d N G).erase 0,
    |(WeylHeisenberg.rootOfUnity (-sympInner α u)).re| * ((dualMult d N G u : ℝ) - 1)

theorem absBudget_nonneg (G : Fin N → AddSubgroup (PhaseSpace d)) (α : PhaseSpace d) :
    0 ≤ absBudget d N G α := by
  refine Finset.sum_nonneg fun u hu ↦ mul_nonneg (abs_nonneg _) ?_
  have hm := two_le_dualMult (Finset.mem_erase.mp hu).2
  have : (2 : ℝ) ≤ dualMult d N G u := by exact_mod_cast hm
  linarith

/-- Two-sided estimate `|Φ_α(e) - (1 + P_α/(N - 1))| ≤ N e A_α/(N - 1)`. -/
theorem rateProfile_near_signed (G : Fin N → AddSubgroup (PhaseSpace d)) (hN : 2 ≤ N)
    (α : PhaseSpace d) {e : ℝ} (he : 0 < e) :
    1 + (signedBudget d N G α - N * e * absBudget d N G α) / ((N : ℝ) - 1) ≤
        rateProfile d N G α e ∧
      rateProfile d N G α e ≤
        1 + (signedBudget d N G α + N * e * absBudget d N G α) / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hbound : ∀ u ∈ (dualOverlapSet d N G).erase 0,
      |(WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapWeight N (dualMult d N G u) e -
          (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1) /
            ((N : ℝ) - 1)| ≤
        |(WeylHeisenberg.rootOfUnity (-sympInner α u)).re| * ((dualMult d N G u : ℝ) - 1) *
          (N * e) / ((N : ℝ) - 1) := by
    intro u hu
    have hm := two_le_dualMult (Finset.mem_erase.mp hu).2
    have hlow := le_overlapWeight hN (by omega) (dualMult_le G u) he (m := dualMult d N G u)
    have hup := overlapWeight_le hN (by omega) (dualMult_le G u) he (m := dualMult d N G u)
    set ρ := (WeylHeisenberg.rootOfUnity (-sympInner α u)).re
    set ψ := overlapWeight N (dualMult d N G u) e
    set w := ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1)
    have hw : 0 ≤ w := div_nonneg (by have : (2 : ℝ) ≤ dualMult d N G u := by exact_mod_cast hm
                                      linarith) (by linarith)
    have habs : |ψ - w| ≤ w * (N * e) := by
      rw [abs_le]
      constructor <;> nlinarith
    have heq : ρ * ψ - ρ * ((dualMult d N G u : ℝ) - 1) / ((N : ℝ) - 1) = ρ * (ψ - w) := by
      simp only [w]
      ring
    rw [heq, abs_mul]
    calc |ρ| * |ψ - w| ≤ |ρ| * (w * (N * e)) := mul_le_mul_of_nonneg_left habs (abs_nonneg ρ)
      _ = _ := by simp only [w]; ring
  have hsumP : ∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * ((dualMult d N G u : ℝ) - 1) /
        ((N : ℝ) - 1) = signedBudget d N G α / ((N : ℝ) - 1) := by
    rw [signedBudget, Finset.sum_div]
  have hsumA : ∑ u ∈ (dualOverlapSet d N G).erase 0,
      |(WeylHeisenberg.rootOfUnity (-sympInner α u)).re| * ((dualMult d N G u : ℝ) - 1) *
        (N * e) / ((N : ℝ) - 1) = N * e * absBudget d N G α / ((N : ℝ) - 1) := by
    rw [absBudget, ← Finset.sum_div, ← Finset.sum_mul]
    ring
  have hup : ∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapWeight N (dualMult d N G u) e ≤
      signedBudget d N G α / ((N : ℝ) - 1) + N * e * absBudget d N G α / ((N : ℝ) - 1) := by
    rw [← hsumP, ← hsumA, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu ↦ by linarith [(abs_le.mp (hbound u hu)).2]
  have hlo : signedBudget d N G α / ((N : ℝ) - 1) - N * e * absBudget d N G α / ((N : ℝ) - 1) ≤
      ∑ u ∈ (dualOverlapSet d N G).erase 0,
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapWeight N (dualMult d N G u) e := by
    rw [← hsumP, ← hsumA, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun u hu ↦ by linarith [(abs_le.mp (hbound u hu)).1]
  rw [rateProfile, add_div, sub_div]
  constructor <;> linarith

/-- If `N - 1 + P_α < 0` the uncovered rate becomes positive: the channel is not eternally
negative. -/
theorem exists_pos_rate_of_signedBudget_lt (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hP : (N : ℝ) - 1 + signedBudget d N G α < 0) :
    ∃ t, 0 < t ∧ 0 < decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set δ := -((N : ℝ) - 1 + signedBudget d N G α) with hδ
  have hδ0 : 0 < δ := by linarith
  set A := absBudget d N G α
  have hA : 0 ≤ A := absBudget_nonneg G α
  set e := δ / (2 * (N * A + δ))
  have hden : 0 < 2 * (N * A + δ) := by positivity
  have he0 : 0 < e := div_pos hδ0 hden
  have he1 : e < 1 := by
    rw [div_lt_one hden]
    nlinarith
  have hNeA : N * e * A < δ := by
    have : N * e * A = δ * (N * A) / (2 * (N * A + δ)) := by
      simp only [e]
      ring
    rw [this, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨t, ht, hte⟩ := exists_time_exp_eq hc he0 he1
  refine ⟨t, ht, (uncovered_rate_pos_iff G hK hcard hN hc ht hα hunc).mpr ?_⟩
  rw [hte]
  have hup := (rateProfile_near_signed G hN α he0).2
  have : (signedBudget d N G α + N * e * A) / ((N : ℝ) - 1) < -1 := by
    rw [div_lt_iff₀ hN1]
    linarith
  linarith

/-- If `N - 1 + P_α > 0` the uncovered rate is negative for all large times. -/
theorem eventually_neg_of_signedBudget_gt (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    {α : PhaseSpace d} (hα : α ≠ 0) (hunc : ∀ k, α ∉ G k)
    (hP : 0 < (N : ℝ) - 1 + signedBudget d N G α) :
    ∃ T, 0 < T ∧ ∀ t, T ≤ t → decayRate d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c t)
        (mixWeightsDeriv d K N G (fun _ ↦ 1 / (N : ℝ)) c t) α < 0 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set δ := (N : ℝ) - 1 + signedBudget d N G α with hδ
  set A := absBudget d N G α
  have hA : 0 ≤ A := absBudget_nonneg G α
  set e₀ := δ / (2 * (N * A + δ))
  have hden : 0 < 2 * (N * A + δ) := by positivity
  have he0 : 0 < e₀ := div_pos hP hden
  have he1 : e₀ < 1 := by
    rw [div_lt_one hden]
    nlinarith
  have hNeA : N * e₀ * A < δ := by
    have : N * e₀ * A = δ * (N * A) / (2 * (N * A + δ)) := by
      simp only [e₀]
      ring
    rw [this, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨T, hT, hTe⟩ := exists_time_exp_eq hc he0 he1
  refine ⟨T, hT, fun t hTt ↦ ?_⟩
  have ht : 0 < t := lt_of_lt_of_le hT hTt
  rw [uncovered_rate_neg_iff G hK hcard hN hc ht hα hunc]
  have hle : Real.exp (-c * t) ≤ e₀ := by
    rw [← hTe]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hpos := Real.exp_pos (-c * t)
  have hlow := (rateProfile_near_signed G hN α hpos).1
  have hmono : N * Real.exp (-c * t) * A ≤ N * e₀ * A := by
    have : (0 : ℝ) ≤ N := by linarith
    have := mul_le_mul_of_nonneg_left hle this
    exact mul_le_mul_of_nonneg_right this hA
  have : -1 < (signedBudget d N G α - N * Real.exp (-c * t) * A) / ((N : ℝ) - 1) := by
    rw [lt_div_iff₀ hN1]
    linarith
  linarith

end SignedBudget

end WeylOpen
