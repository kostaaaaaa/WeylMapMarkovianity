import WeylOpen.Theorem2Sharp

/-!
# Open question C: where does eternal non-Markovianity stop?

Theorem 2 covers `N < min{(d² - 1)/(K - 1), 𝒩(K)}` and Section V shows by hand that the uniform
four-way qutrit mixture is Markovian. We explain that example structurally and extend it to every
prime dimension.

* `mix_markovian_of_spread`: if the duals of the constituents meet pairwise trivially, every
  nonzero channel is covered, and `N ≤ d²/K + 1`, then the uniform mixture is Weyl-Markovian.
* `prime_mixture_classification`: for prime `d = p` and `N ≥ 2` distinct subgroups of order `p`
  with uniform weights, necessarily `N ≤ p + 1`, the mixture is eternally non-Markovian iff
  `N ≤ p`, and Weyl-Markovian iff `N = p + 1`. There is no intermediate regime.
* `primeLine`: the `p + 1` lines through the origin of `𝔽_p²`, which realise the case `N = p + 1`
  (a complete set of mutually unbiased bases).
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

section Counting

variable {d K N : ℕ} [NeZero d]

/-- Two distinct subgroups of prime order meet trivially. -/
theorem inf_eq_bot_of_card_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    {A B : AddSubgroup (PhaseSpace p)} (hA : Nat.card A = p) (hB : Nat.card B = p)
    (hne : A ≠ B) : A ⊓ B = ⊥ := by
  have hdvd : Nat.card (A ⊓ B : AddSubgroup (PhaseSpace p)) ∣ p :=
    (AddSubgroup.card_dvd_of_le inf_le_left).trans hA.dvd
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpe
  · exact AddSubgroup.eq_bot_of_card_eq _ h1
  · have h1 : A ⊓ B = A := AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hpe, hA])
    have h2 : A ⊓ B = B := AddSubgroup.eq_of_le_of_card_ge inf_le_right (by rw [hpe, hB])
    exact absurd (h1.symm.trans h2) hne

theorem card_sympDual_of_card_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    {A : AddSubgroup (PhaseSpace p)} (hA : Nat.card A = p) : Nat.card (sympDual A) = p := by
  have h := card_mul_card_sympDual A
  rw [hA, sq] at h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

/-- Counting nonzero points: subgroups of order `K` meeting pairwise trivially satisfy
`N (K - 1) ≤ d² - 1`, and in the equality case they cover every nonzero point. -/
theorem card_le_and_cover_of_pairwise_bot (G : Fin N → AddSubgroup (PhaseSpace d))
    (hcard : ∀ k, Nat.card (G k) = K) (hdisj : ∀ i j, i ≠ j → G i ⊓ G j = ⊥) :
    N * (K - 1) ≤ d ^ 2 - 1 ∧
      (N * (K - 1) = d ^ 2 - 1 → ∀ α : PhaseSpace d, α ≠ 0 → ∃ k, α ∈ G k) := by
  classical
  let S : Finset (PhaseSpace d) := Finset.univ.biUnion fun k ↦ subgroupNonzeroFinset (G k)
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
      i ≠ j → Disjoint (subgroupNonzeroFinset (G i)) (subgroupNonzeroFinset (G j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro u hi hj
    rw [mem_subgroupNonzeroFinset] at hi hj
    have hbot : u ∈ G i ⊓ G j := ⟨hi.1, hj.1⟩
    rw [hdisj i j hij, AddSubgroup.mem_bot] at hbot
    exact hi.2 hbot
  have hS : S.card = N * (K - 1) := by
    rw [Finset.card_biUnion hpair]
    simp only [card_subgroupNonzeroFinset, hcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsub : S ⊆ Finset.univ.erase 0 := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_erase.mpr ⟨(mem_subgroupNonzeroFinset.mp hk).2, Finset.mem_univ _⟩
  have huniv : (Finset.univ.erase (0 : PhaseSpace d)).card = d ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  refine ⟨hS ▸ huniv ▸ Finset.card_le_card hsub, fun heq α hα ↦ ?_⟩
  have hSeq : S = Finset.univ.erase 0 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [huniv, hS, heq])
  have hmem : α ∈ S := hSeq ▸ Finset.mem_erase.mpr ⟨hα, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨k, (mem_subgroupNonzeroFinset.mp hk).1⟩

end Counting

section Spread

variable {d K N : ℕ} [NeZero d]

/-- Uniform mixtures over a dual spread are Markovian below the size threshold `d²/K + 1`. -/
theorem mix_markovian_of_spread (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 1 ≤ N)
    (hdisj : ∀ i j, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥)
    (hcover : ∀ α : PhaseSpace d, α ≠ 0 → ∃ k, α ∈ G k)
    (hsize : (N : ℝ) ≤ (d : ℝ) ^ 2 / K + 1) {c : ℝ} (hc : 0 ≤ c) :
    IsWeylMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : ∀ _k : Fin N, (0 : ℝ) ≤ 1 / N := fun _ ↦ by positivity
  have hx1 : ∑ _k : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [isWeylMarkovian_iff_of_hasDerivAt d (p' := mixWeightsDeriv d K N G _ c)
    (fun t _ u ↦ hasDerivAt_mixWeights d K N G _ c t u)]
  intro t ht α hα
  obtain ⟨k, hk⟩ := hcover α hα
  rw [decayRate_mixWeights_covered d K N G hx0 hx1 hK hcard c t hα]
  have hover : ∑ u ∈ (dualOverlapSet d N G).erase 0,
      (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
        overlapGap d N G (fun _ ↦ 1 / (N : ℝ)) c u t = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨hu0, hmem⟩ := Finset.mem_erase.mp hu
    obtain ⟨i, j, hij, hi, hj⟩ := mem_dualOverlapSet.mp hmem
    have hbot : u ∈ sympDual (G i) ⊓ sympDual (G j) := ⟨hi, hj⟩
    rw [hdisj i j hij, AddSubgroup.mem_bot] at hbot
    exact absurd hbot hu0
  rw [hover, sub_zero]
  set F := rateAuxFunc c t (1 / N)
  have hF0 : 0 ≤ F := rateAuxFunc_nonneg hc t (by positivity) ((div_le_one (by linarith)).mpr hN')
  have hFc : F ≤ c := rateAuxFunc_le_self hc ht (by positivity) ((div_le_one (by linarith)).mpr hN')
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hterm : ∀ j, (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) * F =
      (if α ∈ G j then (d : ℝ) ^ 2 / K * F else 0) - F := by
    intro j
    rw [card_sympDual_eq_sq_div d K hK (hcard j)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsingle : (d : ℝ) ^ 2 / K * F ≤ ∑ j, if α ∈ G j then (d : ℝ) ^ 2 / K * F else 0 := by
    have h := Finset.single_le_sum (f := fun j ↦ if α ∈ G j then (d : ℝ) ^ 2 / K * F else 0)
      (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ k)
    simpa [hk] using h
  have hsizeF : ((N : ℝ) - (d : ℝ) ^ 2 / K) * F ≤ F := by
    nlinarith
  apply mul_nonneg (by positivity)
  nlinarith

end Spread

section Prime

/-- Complete classification of uniform mixtures of isotropic semigroups in prime dimension. -/
theorem prime_mixture_classification {p : ℕ} [NeZero p] (hp : p.Prime) {N : ℕ}
    (G : Fin N → AddSubgroup (PhaseSpace p)) (hinj : Function.Injective G)
    (hcard : ∀ k, Nat.card (G k) = p) (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) :
    N ≤ p + 1 ∧
      (IsWeylEternallyNonMarkovian p (mixWeights p p N G (fun _ ↦ 1 / (N : ℝ)) c) ↔ N ≤ p) ∧
      (IsWeylMarkovian p (mixWeights p p N G (fun _ ↦ 1 / (N : ℝ)) c) ↔ N = p + 1) := by
  have hp2 := hp.two_le
  have hdisj : ∀ i j, i ≠ j → G i ⊓ G j = ⊥ := fun i j hij ↦
    inf_eq_bot_of_card_prime hp (hcard i) (hcard j) (hinj.ne hij)
  obtain ⟨hle, hcov⟩ := card_le_and_cover_of_pairwise_bot G hcard hdisj
  have hsq : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    zify [show 1 ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
    ring
  have hNle : N ≤ p + 1 := by
    rw [hsq] at hle
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  have hENM : N ≤ p → IsWeylEternallyNonMarkovian p
      (mixWeights p p N G (fun _ ↦ 1 / (N : ℝ)) c) := by
    intro hNp
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact theorem2_of_prime_dim p N hp G hinj (fun _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      hcard ⟨hN, by omega⟩ hc
  have hMark : N = p + 1 → IsWeylMarkovian p (mixWeights p p N G (fun _ ↦ 1 / (N : ℝ)) c) := by
    intro hNp
    have hdual : ∀ i j, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥ := by
      intro i j hij
      refine inf_eq_bot_of_card_prime hp (card_sympDual_of_card_prime hp (hcard i))
        (card_sympDual_of_card_prime hp (hcard j)) fun h ↦ hinj.ne hij ?_
      rw [← sympDual_sympDual (G i), h, sympDual_sympDual]
    refine mix_markovian_of_spread G hp2 hcard (by omega) hdual
      (hcov (by rw [hNp, hsq])) ?_ hc.le
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hNp, Nat.cast_add, Nat.cast_one, sq, mul_div_assoc, div_self hp0, mul_one]
  refine ⟨hNle, ⟨fun hE ↦ ?_, hENM⟩, ⟨fun hM ↦ ?_, hMark⟩⟩
  · by_contra hNp
    exact hE.isWeylNonMarkovian.not_isWeylMarkovian (hMark (by omega))
  · by_contra hNp
    exact (hENM (by omega)).isWeylNonMarkovian.not_isWeylMarkovian hM

end Prime

section Lines

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p + 1` lines through the origin of `𝔽_p²`: the slopes `k < p` and the vertical line. -/
noncomputable def primeLine (k : Fin (p + 1)) : AddSubgroup (PhaseSpace p) :=
  if (k : ℕ) < p then AddSubgroup.zmultiples ((1 : ZMod p), ((k : ℕ) : ZMod p))
  else AddSubgroup.zmultiples ((0 : ZMod p), (1 : ZMod p))

variable {p}

theorem card_zmultiples_of_ne_zero {v : PhaseSpace p} (hv : v ≠ 0) :
    Nat.card (AddSubgroup.zmultiples v) = p := by
  rw [Nat.card_zmultiples]
  refine addOrderOf_eq_prime ?_ hv
  ext <;> simp

theorem card_primeLine (k : Fin (p + 1)) : Nat.card (primeLine p k) = p := by
  unfold primeLine
  split_ifs
  · exact card_zmultiples_of_ne_zero fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · exact card_zmultiples_of_ne_zero fun h ↦ one_ne_zero (congrArg Prod.snd h)

theorem primeLine_injective : Function.Injective (primeLine p) := by
  have hslope : ∀ {i j : Fin (p + 1)}, (i : ℕ) < p → primeLine p i = primeLine p j →
      (j : ℕ) < p ∧ ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := by
    intro i j hi h
    have hmem : ((1 : ZMod p), ((i : ℕ) : ZMod p)) ∈ primeLine p j := by
      rw [← h]
      simp only [primeLine, hi, ↓reduceIte]
      exact AddSubgroup.mem_zmultiples _
    unfold primeLine at hmem
    split_ifs at hmem with hj
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 : (n : ZMod p) = 1 := by simpa using congrArg Prod.fst hn
      have h2 := congrArg Prod.snd hn
      change n • ((j : ℕ) : ZMod p) = ((i : ℕ) : ZMod p) at h2
      rw [zsmul_eq_mul, h1, one_mul] at h2
      exact ⟨hj, h2.symm⟩
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have h1 := congrArg Prod.fst hn
      simp at h1
  intro i j h
  apply Fin.ext
  by_cases hi : (i : ℕ) < p
  · obtain ⟨hj, hij⟩ := hslope hi h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
    exact hij
  · by_cases hj : (j : ℕ) < p
    · exact absurd (hslope hj h.symm).1 hi
    · omega

/-- **Complete MUB mixture.** In every prime dimension the uniform mixture of the `p + 1`
isotropic Weyl semigroups attached to the lines of `𝔽_p²` is Weyl-Markovian, generalising the
uniform four-way qutrit mixture of Section V and the three Pauli semigroups for qubits. -/
theorem completeMUB_isWeylMarkovian {c : ℝ} (hc : 0 < c) :
    IsWeylMarkovian p
      (mixWeights p p (p + 1) (primeLine p) (fun _ ↦ 1 / ((p + 1 : ℕ) : ℝ)) c) :=
  ((prime_mixture_classification hp.out (primeLine p) primeLine_injective card_primeLine
    (by have := hp.out.two_le; omega) hc).2.2).mpr rfl

/-- Dropping any line breaks Markovianity for good: the uniform mixture of `N` of these lines is
eternally non-Markovian for every `2 ≤ N ≤ p`. -/
theorem partialMUB_ENM {N : ℕ} (hN : 2 ≤ N) (hNp : N ≤ p) (e : Fin N ↪ Fin (p + 1)) {c : ℝ}
    (hc : 0 < c) :
    IsWeylEternallyNonMarkovian p
      (mixWeights p p N (primeLine p ∘ e) (fun _ ↦ 1 / (N : ℝ)) c) :=
  ((prime_mixture_classification hp.out (primeLine p ∘ e)
    (primeLine_injective.comp e.injective) (fun k ↦ card_primeLine (e k)) hN hc).2.1).mpr hNp

end Lines

end WeylOpen
