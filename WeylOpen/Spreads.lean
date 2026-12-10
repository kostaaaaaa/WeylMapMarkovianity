import WeylOpen.PrimeMixtures
import WeylOpen.ExactRates

/-!
# Spreads: the size bound is automatic, and spreads modulo a subgroup

`mix_markovian_of_spread` assumes `N ≤ d²/K + 1`. That hypothesis is redundant.

* `card_le_of_pairwise_bot_of_prime_dvd`: if `N` subgroups of `Z_d²` meet pairwise trivially and
  a prime `q` divides each of their orders, then `N ≤ q + 1`. Each subgroup contains a cyclic
  subgroup of order `q` (Cauchy), these lie in the `q`-torsion, which has at most `q²` points
  because `Z_d` is cyclic, and they meet pairwise trivially.
* `card_le_minFac_add_one_of_pairwise_bot`: with all orders equal to `L ≥ 2`,
  `N ≤ minFac L + 1 ≤ L + 1`. Applied to the duals (`L = d²/K`) this is the size hypothesis.
* `mix_markovian_of_spread'`: the spread theorem without it.

A spread modulo a subgroup `E` is a family with `E ≤ G_k^⊥` for all `k`, pairwise dual
intersections inside `E`, and constituents covering `E^⊥ \ 0`. Then `S_int = E`, every
`u ∈ E` lies in all `N` duals, and the profile collapses to the character sum
`Φ_α = Σ_{u ∈ E} Re ω^{-α∧u} = |E| [α ∈ E^⊥]`. Hence (`mix_markovian_of_spread_mod`) the uniform
mixture is Markovian as soon as `(N - 1)|E| ≤ d²/K`. For `E = ⊥` this is the spread theorem. In
the survey of `scripts/exact_survey.py` (`d ≤ 12`, `N ≤ 6`), 82 of the 89 Markovian uniform
families are of this form; the other seven all have `N = 6`.
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

section Torsion

variable {d : ℕ} [NeZero d]

/-- The `q`-torsion of `Z_d²` has at most `q²` points, because `Z_d` is cyclic. -/
theorem card_torsion_le {q : ℕ} (hq : 0 < q) :
    (Finset.univ.filter fun u : PhaseSpace d ↦ q • u = 0).card ≤ q ^ 2 := by
  classical
  have h1 : (Finset.univ.filter fun a : ZMod d ↦ q • a = 0).card ≤ q := by
    convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod d) hq
  calc (Finset.univ.filter fun u : PhaseSpace d ↦ q • u = 0).card
      ≤ ((Finset.univ.filter fun a : ZMod d ↦ q • a = 0) ×ˢ
          (Finset.univ.filter fun a : ZMod d ↦ q • a = 0)).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simpa using congrArg Prod.fst hu, by simpa using congrArg Prod.snd hu⟩
    _ = _ := Finset.card_product _ _
    _ ≤ q * q := Nat.mul_le_mul h1 h1
    _ = q ^ 2 := (sq q).symm

/-- **Spread bound.** Subgroups of `Z_d²` that meet pairwise trivially and whose orders are all
divisible by a prime `q` number at most `q + 1`. -/
theorem card_le_of_pairwise_bot_of_prime_dvd {N q : ℕ} (hq : q.Prime)
    (H : Fin N → AddSubgroup (PhaseSpace d)) (hdvd : ∀ k, q ∣ Nat.card (H k))
    (hdisj : ∀ i j, i ≠ j → H i ⊓ H j = ⊥) : N ≤ q + 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hv : ∀ k, ∃ v : H k, addOrderOf v = q := fun k ↦
    exists_prime_addOrderOf_dvd_card' q (hdvd k)
  choose v hv using hv
  let w : Fin N → PhaseSpace d := fun k ↦ (v k : PhaseSpace d)
  have hw : ∀ k, addOrderOf (w k) = q := fun k ↦ by
    rw [← hv k]
    exact AddSubgroup.addOrderOf_coe (v k)
  let C : Fin N → AddSubgroup (PhaseSpace d) := fun k ↦ AddSubgroup.zmultiples (w k)
  have hCcard : ∀ k, Nat.card (C k) = q := fun k ↦ by
    simp only [C]
    rw [Nat.card_zmultiples, hw k]
  have hCle : ∀ k, C k ≤ H k := fun k ↦ AddSubgroup.zmultiples_le_of_mem (v k).2
  have hCtors : ∀ k, ∀ u ∈ C k, q • u = 0 := by
    intro k u hu
    have := addOrderOf_dvd_of_mem_zmultiples hu
    rw [hw k] at this
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp this
  let S : Finset (PhaseSpace d) := Finset.univ.biUnion fun k ↦ subgroupNonzeroFinset (C k)
  have hpair : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
      i ≠ j → Disjoint (subgroupNonzeroFinset (C i)) (subgroupNonzeroFinset (C j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro u hi hj
    rw [mem_subgroupNonzeroFinset] at hi hj
    have hbot : u ∈ H i ⊓ H j := ⟨hCle i hi.1, hCle j hj.1⟩
    rw [hdisj i j hij, AddSubgroup.mem_bot] at hbot
    exact hi.2 hbot
  have hS : S.card = N * (q - 1) := by
    rw [Finset.card_biUnion hpair]
    simp only [card_subgroupNonzeroFinset, hCcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  set T := Finset.univ.filter fun u : PhaseSpace d ↦ q • u = 0 with hTdef
  have hsub : S ⊆ T.erase 0 := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    rw [mem_subgroupNonzeroFinset] at hk
    exact Finset.mem_erase.mpr ⟨hk.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCtors k u hk.1⟩⟩
  have hT0 : (0 : PhaseSpace d) ∈ T := by simp [T]
  have hTcard := card_torsion_le (d := d) hq.pos
  have h1 : N * (q - 1) ≤ q ^ 2 - 1 := by
    calc N * (q - 1) = S.card := hS.symm
      _ ≤ (T.erase 0).card := Finset.card_le_card hsub
      _ = T.card - 1 := Finset.card_erase_of_mem hT0
      _ ≤ q ^ 2 - 1 := Nat.sub_le_sub_right hTcard 1
  have hq2 := hq.two_le
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
    ring
  rw [hsq] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-- Pairwise trivially intersecting subgroups of order `L ≥ 2` number at most `minFac L + 1`. -/
theorem card_le_minFac_add_one_of_pairwise_bot {N L : ℕ} (hL : 2 ≤ L)
    (H : Fin N → AddSubgroup (PhaseSpace d)) (hcard : ∀ k, Nat.card (H k) = L)
    (hdisj : ∀ i j, i ≠ j → H i ⊓ H j = ⊥) : N ≤ L.minFac + 1 :=
  card_le_of_pairwise_bot_of_prime_dvd (Nat.minFac_prime (by omega)) H
    (fun k ↦ (hcard k) ▸ Nat.minFac_dvd L) hdisj

theorem card_le_add_one_of_pairwise_bot {N L : ℕ} (hL : 2 ≤ L)
    (H : Fin N → AddSubgroup (PhaseSpace d)) (hcard : ∀ k, Nat.card (H k) = L)
    (hdisj : ∀ i j, i ≠ j → H i ⊓ H j = ⊥) : N ≤ L + 1 := by
  have h := card_le_minFac_add_one_of_pairwise_bot hL H hcard hdisj
  have := Nat.minFac_le (by omega : 0 < L)
  omega

end Torsion

section SpreadSize

variable {d K N : ℕ} [NeZero d]

/-- The dual of an order-`K` subgroup has order `d²/K`. -/
theorem card_sympDual_eq_div {G : AddSubgroup (PhaseSpace d)} (hK : 0 < K)
    (hcard : Nat.card G = K) : Nat.card (sympDual G) = d ^ 2 / K := by
  have h := card_mul_card_sympDual G
  rw [hcard] at h
  rw [← h, Nat.mul_div_cancel_left _ hK]

/-- **The size hypothesis of the spread theorem is automatic**: if the duals of `N` subgroups of
order `K < d²` meet pairwise trivially, then `N ≤ minFac (d²/K) + 1 ≤ d²/K + 1`. -/
theorem card_le_of_pairwise_bot_duals (G : Fin N → AddSubgroup (PhaseSpace d))
    (hK : 0 < K) (hKd : K < d ^ 2) (hcard : ∀ k, Nat.card (G k) = K)
    (hdisj : ∀ i j, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥) :
    N ≤ (d ^ 2 / K).minFac + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · omega
  have hmul := card_mul_card_sympDual (G ⟨0, hN⟩)
  rw [hcard] at hmul
  have hL : 2 ≤ d ^ 2 / K := by
    rw [← hmul, Nat.mul_div_cancel_left _ hK]
    by_contra h
    push Not at h
    have h1 : Nat.card (sympDual (G ⟨0, hN⟩)) ≤ 1 := by omega
    have h2 : K * Nat.card (sympDual (G ⟨0, hN⟩)) ≤ K * 1 := Nat.mul_le_mul_left K h1
    omega
  exact card_le_minFac_add_one_of_pairwise_bot hL (fun k ↦ sympDual (G k))
    (fun k ↦ card_sympDual_eq_div hK (hcard k)) hdisj

/-- **Spread theorem without the size hypothesis.** If the duals meet pairwise trivially and
every nonzero channel is covered, the uniform mixture is Weyl-Markovian. -/
theorem mix_markovian_of_spread' (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hKd : K < d ^ 2) (hcard : ∀ k, Nat.card (G k) = K) (hN : 1 ≤ N)
    (hdisj : ∀ i j, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥)
    (hcover : ∀ α : PhaseSpace d, α ≠ 0 → ∃ k, α ∈ G k) {c : ℝ} (hc : 0 ≤ c) :
    IsWeylMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) := by
  refine mix_markovian_of_spread G hK hcard hN hdisj hcover ?_ hc
  have hb := card_le_of_pairwise_bot_duals G (by omega) hKd hcard hdisj
  have hpos : 0 < d ^ 2 / K := Nat.div_pos hKd.le (by omega)
  have hmin := Nat.minFac_le hpos
  have hNL : N ≤ d ^ 2 / K + 1 := by omega
  have hmul := card_mul_card_sympDual (G ⟨0, by omega⟩)
  rw [hcard] at hmul
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hdiv : ((d ^ 2 / K : ℕ) : ℝ) = (d : ℝ) ^ 2 / K := by
    rw [Nat.cast_div (Dvd.intro _ hmul) hK0]
    push_cast
    ring
  calc (N : ℝ) ≤ ((d ^ 2 / K + 1 : ℕ) : ℝ) := by exact_mod_cast hNL
    _ = (d : ℝ) ^ 2 / K + 1 := by push_cast; rw [hdiv]

end SpreadSize

section SpreadMod

variable {d K N : ℕ} [NeZero d]

/-- Character sum of the phases over a subgroup: `Σ_{u ∈ E} Re ω^{-α∧u} = |E| [α ∈ E^⊥]`. -/
theorem sum_phase_subgroup (E : AddSubgroup (PhaseSpace d)) (α : PhaseSpace d)
    [DecidablePred (· ∈ E)] [Decidable (α ∈ sympDual E)] :
    ∑ u ∈ Finset.univ.filter (· ∈ E), (WeylHeisenberg.rootOfUnity (-sympInner α u)).re =
      if α ∈ sympDual E then (Nat.card E : ℝ) else 0 := by
  have hsub : ∑ u ∈ Finset.univ.filter (· ∈ E), WeylHeisenberg.rootOfUnity (-sympInner α u) =
      ∑ u : E, WeylHeisenberg.rootOfUnity (sympInner u.1 α) := by
    rw [Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (p := (· ∈ E)) (by simp)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sympInner_skew α u, neg_neg]
  have h := sum_rootOfUnity_sympInner_subgroup E α
  rw [← Complex.re_sum, hsub, h]
  split_ifs <;> simp

/-- **Spreads modulo a subgroup.** Suppose `E ≤ G_k^⊥` for every `k`, distinct duals meet inside
`E`, and the constituents cover `E^⊥ \ 0`. Then the profile is `|E| [α ∈ E^⊥]` and the uniform
mixture is Weyl-Markovian as soon as `(N - 1)|E| ≤ d²/K`. -/
theorem mix_markovian_of_spread_mod (G : Fin N → AddSubgroup (PhaseSpace d)) (hK : 2 ≤ K)
    (hcard : ∀ k, Nat.card (G k) = K) (hN : 2 ≤ N) (E : AddSubgroup (PhaseSpace d))
    (hE : ∀ k, E ≤ sympDual (G k))
    (hint : ∀ i j, i ≠ j → sympDual (G i) ⊓ sympDual (G j) ≤ E)
    (hcover : ∀ α : PhaseSpace d, α ≠ 0 → α ∈ sympDual E → ∃ k, α ∈ G k)
    (hsize : ((N : ℝ) - 1) * Nat.card E ≤ (d : ℝ) ^ 2 / K) {c : ℝ} (hc : 0 ≤ c) :
    IsWeylMarkovian d (mixWeights d K N G (fun _ ↦ 1 / (N : ℝ)) c) := by
  classical
  rw [isWeylMarkovian_iff_of_hasDerivAt d (p' := mixWeightsDeriv d K N G _ c)
    (fun t _ u ↦ hasDerivAt_mixWeights d K N G _ c t u)]
  intro t ht α hα
  rw [decayRate_uniform_eq G hK hcard hN c t hα]
  have hS : (dualOverlapSet d N G).erase 0 = (Finset.univ.filter (· ∈ E)).erase 0 := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_dualOverlapSet]
    constructor
    · rintro ⟨hu0, i, j, hij, hi, hj⟩
      exact ⟨hu0, hint i j hij ⟨hi, hj⟩⟩
    · rintro ⟨hu0, huE⟩
      refine ⟨hu0, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hE _ huE, hE _ huE⟩
      simp [Fin.ext_iff]
  have hmult : ∀ u ∈ E, dualMult d N G u = N := by
    intro u hu
    rw [dualMult, Finset.filter_true_of_mem (fun k _ ↦ hE k hu), Finset.card_univ,
      Fintype.card_fin]
  have hprof : rateProfile d N G α (Real.exp (-c * t)) =
      if α ∈ sympDual E then (Nat.card E : ℝ) else 0 := by
    rw [rateProfile, hS]
    have hterm : ∀ u ∈ (Finset.univ.filter (· ∈ E)).erase 0,
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
            overlapWeight N (dualMult d N G u) (Real.exp (-c * t)) =
          (WeylHeisenberg.rootOfUnity (-sympInner α u)).re := by
      intro u hu
      rw [hmult u (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2, overlapWeight_self hN,
        mul_one]
    rw [Finset.sum_congr rfl hterm, ← sum_phase_subgroup E α,
      ← Finset.add_sum_erase _ _ (show (0 : PhaseSpace d) ∈ Finset.univ.filter (· ∈ E) by
        simp [E.zero_mem])]
    simp [sympInner_zero_right]
  rw [hprof]
  set F := rateAuxFunc c t (1 / N)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hF0 : 0 ≤ F := rateAuxFunc_nonneg hc t (by positivity) ((div_le_one (by linarith)).mpr
    (by linarith))
  have hFc : F ≤ c := rateAuxFunc_le_self hc ht (by positivity) ((div_le_one (by linarith)).mpr
    (by linarith))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hL : 0 ≤ (d : ℝ) ^ 2 / K := by positivity
  apply mul_nonneg (by positivity)
  split_ifs with hαE
  · obtain ⟨k, hk⟩ := hcover α hα hαE
    have hn : (1 : ℝ) ≤ (Finset.univ.filter (α ∈ G ·)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨k, by simp [hk]⟩
    have hE0 : (0 : ℝ) ≤ Nat.card E := Nat.cast_nonneg _
    have h1 : (d : ℝ) ^ 2 / K * F ≤
        (Finset.univ.filter (α ∈ G ·)).card * ((d : ℝ) ^ 2 / K) * F := by
      have := mul_le_mul_of_nonneg_right hn (mul_nonneg hL hF0)
      linarith
    have h2 : 0 ≤ F * ((d : ℝ) ^ 2 / K - ((N : ℝ) - 1) * Nat.card E) :=
      mul_nonneg hF0 (by linarith)
    have h3 : 0 ≤ (c - F) * Nat.card E := mul_nonneg (by linarith) hE0
    nlinarith
  · have : 0 ≤ (Finset.univ.filter (α ∈ G ·)).card * ((d : ℝ) ^ 2 / K) * F := by positivity
    linarith

end SpreadMod

end WeylOpen
