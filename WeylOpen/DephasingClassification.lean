import Papers.arxiv_2605_23852.IrreducibleENM

/-!
# Open question A: the full phase diagram of Weyl dephasing maps

Lemma 3 of the paper (in its repaired form) gives sufficient conditions for eternal
non-Markovianity of `ℰ_u^p(t)` with `p(t) = r (1 - e^{-ct})`. Here we close the remaining cases
and obtain an exact classification in terms of the cyclic order `ℓ` of `u` and the amplitude `r`:

* Weyl-Markovian            iff `ℓ = 2` and `r ≤ 1/2`,
* eternally non-Markovian   iff `ℓ ≥ 3` and (`ℓ` odd or `r ≤ 1/2`),
* non-Markovian, not ENM    iff `ℓ` even and `r > 1/2`.

The third regime is new. There some rate is negative, but no single channel stays negative for
all `t > 0`: the map passes through the non-invertible point `p(t) = 1/2`, before which `2u` has a
negative rate (`ℓ ≥ 4`) and after which `u` does. As a consequence every constituent in the
convex decomposition of Theorem 1 is non-Markovian as soon as `|G| ≥ 3`.
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

/-- Derivative of `expRiseParam r c`. -/
noncomputable def riseDeriv (r c t : ℝ) : ℝ := r * (c * Real.exp (-c * t))

theorem hasDerivAt_rise (r c t : ℝ) :
    HasDerivAt (expRiseParam r c) (riseDeriv r c t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub h1.exp using 1
    ring
  have h3 := h2.const_mul r
  exact h3

theorem riseDeriv_pos {r c t : ℝ} (hr : 0 < r) (hc : 0 < c) : 0 < riseDeriv r c t :=
  mul_pos hr (mul_pos hc (Real.exp_pos _))

/-- Every level `e ∈ (0, 1)` of `e^{-ct}` is reached at a strictly positive time. -/
theorem exists_time_exp_eq {c e : ℝ} (hc : 0 < c) (he0 : 0 < e) (he1 : e < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-c * t) = e := by
  refine ⟨-Real.log e / c, div_pos (neg_pos.mpr (Real.log_neg he0 he1)) hc, ?_⟩
  rw [show -c * (-Real.log e / c) = Real.log e by field_simp, Real.exp_log he0]

theorem two_le_cyclicOrder_of_ne_zero' {d : ℕ} [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0) :
    2 ≤ cyclicOrder d u := by
  rw [← card_zmultiples_eq_cyclicOrder]
  have hne : AddSubgroup.zmultiples u ≠ ⊥ := fun h ↦
    hu (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_zmultiples u))
  exact (AddSubgroup.one_lt_card_iff_ne_bot _).mpr hne

/-- For `ℓ ≥ 3` the channel `2u` has a strictly negative rate whenever `0 < q < 1/2`. -/
theorem decayRate_two_smul_neg {d : ℕ} [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0)
    (hℓ : 3 ≤ cyclicOrder d u) {q q' : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2) (hq' : 0 < q') :
    decayRate d (dephasingWeights d u q) (dephasingWeightsDeriv d u q') (2 • u) < 0 := by
  have hlt : q < 1 - q := by linarith
  have hpow : q ^ cyclicOrder d u < (1 - q) ^ cyclicOrder d u :=
    pow_lt_pow_left₀ hlt hq0.le (by omega)
  have habs : (-q) ^ cyclicOrder d u ≤ q ^ cyclicOrder d u := by
    have h := le_abs_self ((-q) ^ cyclicOrder d u)
    rwa [abs_pow, abs_neg, abs_of_pos hq0] at h
  have hden : 0 < (1 - q) ^ cyclicOrder d u - (-q) ^ cyclicOrder d u := by linarith
  rw [decayRate_dephasingWeights_zsmul d hu q q' (by norm_num) (by omega) hq0 (by linarith)
    hden.ne']
  refine div_neg_of_neg_of_pos ?_ hden
  have h1 : 0 < (1 - q) ^ (cyclicOrder d u - 1 - 2) := pow_pos (by linarith) _
  have h2 : q' * (-q) ^ (2 - 1) < 0 := by
    rw [show 2 - 1 = 1 from rfl, pow_one]
    nlinarith
  exact mul_neg_of_neg_of_pos h2 h1

/-- For `ℓ = 2` the only nontrivial rate is `q' / (1 - 2q)`, negative once `q > 1/2`. -/
theorem decayRate_self_neg_of_order_two {d : ℕ} [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0)
    (hℓ : cyclicOrder d u = 2) {q q' : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hq' : 0 < q') :
    decayRate d (dephasingWeights d u q) (dephasingWeightsDeriv d u q') u < 0 := by
  have hden : (1 - q) ^ cyclicOrder d u - (-q) ^ cyclicOrder d u = 1 - 2 * q := by
    rw [hℓ]; ring
  have h := decayRate_dephasingWeights_zsmul d hu q q' le_rfl (by omega) (by linarith) hq1
    (by rw [hden]; linarith)
  rw [one_nsmul, hden, hℓ] at h
  rw [h]
  refine div_neg_of_pos_of_neg ?_ (by linarith)
  simpa using hq'

section Classification

variable {d : ℕ} [NeZero d] {u : PhaseSpace d} {r c : ℝ}

/-- The dephasing family `t ↦ ℰ_u^p(t)` with `p(t) = r (1 - e^{-ct})`, as a weight trajectory. -/
noncomputable abbrev dephasingFamily (d : ℕ) (u : PhaseSpace d) (r c : ℝ) :
    ℝ → PhaseSpace d → ℝ :=
  fun t ↦ dephasingWeights d u (expRiseParam r c t)

omit [NeZero d] in
theorem hasDerivAt_dephasingFamily (u : PhaseSpace d) (r c t : ℝ) (v : PhaseSpace d) :
    HasDerivAt (fun s ↦ dephasingFamily d u r c s v)
      (dephasingWeightsDeriv d u (riseDeriv r c t) v) t :=
  hasDerivAt_dephasingWeights d u (hasDerivAt_rise r c t) v

/-- Outside the single Markovian corner `ℓ = 2, r ≤ 1/2` the dephasing map is non-Markovian. -/
theorem dephasing_isWeylNonMarkovian (hu : u ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c)
    (h : ¬ (cyclicOrder d u = 2 ∧ r ≤ 1 / 2)) :
    IsWeylNonMarkovian d (dephasingFamily d u r c) := by
  rw [isWeylNonMarkovian_iff_of_hasDerivAt d (p' := fun t ↦ dephasingWeightsDeriv d u
    (riseDeriv r c t)) (fun t _ v ↦ hasDerivAt_dephasingFamily u r c t v)]
  have hℓ := two_le_cyclicOrder_of_ne_zero' hu
  rcases Nat.lt_or_ge (cyclicOrder d u) 3 with hℓ2 | hℓ3
  · have hord : cyclicOrder d u = 2 := by omega
    have hr : 1 / 2 < r := by
      by_contra hr
      exact h ⟨hord, not_lt.mp hr⟩
    obtain ⟨t, ht, hexp⟩ := exists_time_exp_eq (e := (2 * r - 1) / (4 * r)) hc
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    have hp : expRiseParam r c t = (2 * r + 1) / 4 := by
      rw [expRiseParam_def, hexp]
      field_simp
      ring
    refine ⟨t, ht, u, hu, ?_⟩
    show decayRate d (dephasingWeights d u (expRiseParam r c t)) _ _ < 0
    rw [hp]
    exact decayRate_self_neg_of_order_two hu hord (by linarith) (by linarith)
      (riseDeriv_pos hr0 hc)
  · obtain ⟨t, ht, hexp⟩ := exists_time_exp_eq (e := 3 / 4) hc (by norm_num) (by norm_num)
    have hp : expRiseParam r c t = r / 4 := by
      rw [expRiseParam_def, hexp]
      ring
    have h2u : 2 • u ≠ 0 := by
      intro h0
      have hcard := card_zmultiples_eq_cyclicOrder u
      have hord : addOrderOf u ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h0
      have hle : addOrderOf u ≤ 2 := Nat.le_of_dvd (by norm_num) hord
      rw [Nat.card_zmultiples] at hcard
      omega
    refine ⟨t, ht, 2 • u, h2u, ?_⟩
    show decayRate d (dephasingWeights d u (expRiseParam r c t)) _ _ < 0
    rw [hp]
    exact decayRate_two_smul_neg hu hℓ3 (by positivity) (by linarith) (riseDeriv_pos hr0 hc)

/-- Exact Markovian region of the dephasing family. -/
theorem dephasing_isWeylMarkovian_iff (hu : u ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) :
    IsWeylMarkovian d (dephasingFamily d u r c) ↔ cyclicOrder d u = 2 ∧ r ≤ 1 / 2 := by
  refine ⟨fun hM ↦ ?_, fun h ↦ isWeylMarkovian_of_cyclicOrder_eq_two d h.1 hr0 h.2 hc⟩
  by_contra h
  exact (dephasing_isWeylNonMarkovian hu hr0 hr1 hc h).not_isWeylMarkovian hM

/-- Exact eternally non-Markovian region of the dephasing family. -/
theorem dephasing_ENM_iff (hu : u ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) :
    IsWeylEternallyNonMarkovian d (dephasingFamily d u r c) ↔
      3 ≤ cyclicOrder d u ∧ (Odd (cyclicOrder d u) ∨ r ≤ 1 / 2) := by
  have hℓ := two_le_cyclicOrder_of_ne_zero' hu
  constructor
  · intro hE
    have hsuper : ¬ (Even (cyclicOrder d u) ∧ 1 / 2 < r) := fun h ↦
      not_ENM_of_even_cyclicOrder_of_half_lt d hu h.1 h.2 hr1 hc hE
    have h3 : 3 ≤ cyclicOrder d u := by
      by_contra h3
      have hord : cyclicOrder d u = 2 := by omega
      rcases le_or_gt r (1 / 2) with hr | hr
      · exact not_ENM_of_cyclicOrder_eq_two d hord hr0 hr hc hE
      · exact hsuper ⟨hord ▸ even_two, hr⟩
    refine ⟨h3, ?_⟩
    rcases Nat.even_or_odd (cyclicOrder d u) with he | ho
    · exact Or.inr (not_lt.mp fun hr ↦ hsuper ⟨he, hr⟩)
    · exact Or.inl ho
  · rintro ⟨h3, ho | hr⟩
    · exact lem_ENM_Weyl_dephasing_repaired d hu hr0 hr1 hc (Or.inl ⟨ho, h3⟩)
    · rcases Nat.even_or_odd (cyclicOrder d u) with he | ho
      · have h4 : 4 ≤ cyclicOrder d u := by
          obtain ⟨k, hk⟩ := he
          omega
        exact lem_ENM_Weyl_dephasing_repaired d hu hr0 hr1 hc (Or.inr ⟨he, h4, hr⟩)
      · exact lem_ENM_Weyl_dephasing_repaired d hu hr0 hr1 hc (Or.inl ⟨ho, h3⟩)

/-- The intermediate regime: non-Markovian but not eternally so. -/
theorem dephasing_intermediate_iff (hu : u ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) :
    (IsWeylNonMarkovian d (dephasingFamily d u r c) ∧
        ¬ IsWeylEternallyNonMarkovian d (dephasingFamily d u r c)) ↔
      Even (cyclicOrder d u) ∧ 1 / 2 < r := by
  have hℓ := two_le_cyclicOrder_of_ne_zero' hu
  rw [dephasing_ENM_iff hu hr0 hr1 hc]
  constructor
  · rintro ⟨hNM, hE⟩
    have hnot : ¬ (cyclicOrder d u = 2 ∧ r ≤ 1 / 2) := fun h ↦
      hNM.not_isWeylMarkovian ((dephasing_isWeylMarkovian_iff hu hr0 hr1 hc).mpr h)
    rcases Nat.even_or_odd (cyclicOrder d u) with he | ho
    · refine ⟨he, not_le.mp fun hr ↦ ?_⟩
      rcases Nat.lt_or_ge (cyclicOrder d u) 3 with h2 | h3
      · exact hnot ⟨by omega, hr⟩
      · exact hE ⟨h3, Or.inr hr⟩
    · have h3 : 3 ≤ cyclicOrder d u := by
        rcases Nat.lt_or_ge (cyclicOrder d u) 3 with h2 | h3
        · have : cyclicOrder d u = 2 := by omega
          rw [this] at ho
          exact absurd ho (by decide)
        · exact h3
      exact absurd ⟨h3, Or.inl ho⟩ hE
  · rintro ⟨he, hr⟩
    refine ⟨dephasing_isWeylNonMarkovian hu hr0 hr1 hc fun h ↦ by linarith [h.2], ?_⟩
    rintro ⟨_, ho | hr'⟩
    · exact (Nat.not_even_iff_odd.mpr ho) he
    · linarith

/-- The three regimes are exhaustive and mutually exclusive. -/
theorem dephasing_trichotomy (hu : u ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) :
    IsWeylMarkovian d (dephasingFamily d u r c) ∨
      IsWeylEternallyNonMarkovian d (dephasingFamily d u r c) ∨
      (IsWeylNonMarkovian d (dephasingFamily d u r c) ∧
        ¬ IsWeylEternallyNonMarkovian d (dephasingFamily d u r c)) := by
  by_cases hM : cyclicOrder d u = 2 ∧ r ≤ 1 / 2
  · exact Or.inl ((dephasing_isWeylMarkovian_iff hu hr0 hr1 hc).mpr hM)
  · by_cases hE : IsWeylEternallyNonMarkovian d (dephasingFamily d u r c)
    · exact Or.inr (Or.inl hE)
    · exact Or.inr (Or.inr ⟨dephasing_isWeylNonMarkovian hu hr0 hr1 hc hM, hE⟩)

end Classification

/-- Strengthening of Theorem 1: when `|G| ≥ 3`, every Weyl dephasing constituent of the isotropic
semigroup is non-Markovian, whatever the parity of its cyclic order. Only the odd ones are
eternally so. -/
theorem theorem1_every_constituent_nonMarkovian {d : ℕ} [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 3 ≤ Nat.card G) {c : ℝ} (hc : 0 < c)
    {u : PhaseSpace d} (hu : u ≠ 0) :
    IsWeylNonMarkovian d
      (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) := by
  have hK : (3 : ℝ) ≤ Nat.card G := by exact_mod_cast hG
  have hfun : (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) =
      dephasingFamily d u (((Nat.card G : ℝ) - 1) / Nat.card G) c := by
    funext t
    rfl
  rw [hfun]
  refine dephasing_isWeylNonMarkovian hu (div_pos (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith)) hc fun h ↦ ?_
  have := h.2
  rw [div_le_iff₀ (by linarith)] at this
  linarith

end WeylOpen
