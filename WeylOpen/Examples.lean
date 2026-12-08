import WeylOpen.DephasingClassification
import WeylOpen.PrimeMixtures

/-!
# Concrete instances

Small sanity checks tying the general statements back to familiar cases.
-/

namespace WeylOpen

open Papers.arxiv_2605_23852

/-- The uniform mixture of the three Pauli dephasing semigroups is Weyl-Markovian. -/
example {c : ℝ} (hc : 0 < c) :
    IsWeylMarkovian 2 (mixWeights 2 2 3 (primeLine 2) (fun _ ↦ 1 / ((2 + 1 : ℕ) : ℝ)) c) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact completeMUB_isWeylMarkovian hc

/-- The uniform four-way qutrit mixture of Section V, recovered from the prime classification. -/
example {c : ℝ} (hc : 0 < c) :
    IsWeylMarkovian 3 (mixWeights 3 3 4 (primeLine 3) (fun _ ↦ 1 / ((3 + 1 : ℕ) : ℝ)) c) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact completeMUB_isWeylMarkovian hc

theorem cyclicOrder_zero_one_four : cyclicOrder 4 ((0 : ZMod 4), (1 : ZMod 4)) = 4 := by
  decide

/-- An intermediate dephasing map: `d = 4`, `u = (0, 1)` of order four and amplitude `9/10`. It is
non-Markovian but not eternally so, a case left open by Lemma 3. -/
example : IsWeylNonMarkovian 4 (dephasingFamily 4 ((0 : ZMod 4), (1 : ZMod 4)) (9 / 10) 1) ∧
    ¬ IsWeylEternallyNonMarkovian 4
      (dephasingFamily 4 ((0 : ZMod 4), (1 : ZMod 4)) (9 / 10) 1) :=
  (dephasing_intermediate_iff (by decide) (by norm_num) (by norm_num) one_pos).mpr
    ⟨by rw [cyclicOrder_zero_one_four]; decide, by norm_num⟩

end WeylOpen
