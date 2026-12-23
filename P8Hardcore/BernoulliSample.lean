import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace P8Hardcore

noncomputable section
open Classical

variable {V : Type*}

/-- The probability of one sample from independent Bernoulli trials on S. -/
def bernoulliWeight (S : Finset V) (ρ : V → ℝ) (Z : Finset V) : ℝ :=
  (∏ a ∈ Z, ρ a) * ∏ a ∈ S \ Z, (1 - ρ a)

theorem bernoulliWeight_nonneg (S : Finset V) (ρ : V → ℝ)
    (hρ : ∀ a, 0 ≤ ρ a ∧ ρ a ≤ 1) (Z : Finset V) : 0 ≤ bernoulliWeight S ρ Z :=
  mul_nonneg (Finset.prod_nonneg fun a _ => (hρ a).1)
    (Finset.prod_nonneg fun a _ => sub_nonneg.mpr (hρ a).2)

theorem bernoulliWeight_sum (S : Finset V) (ρ : V → ℝ) :
    (∑ Z ∈ S.powerset, bernoulliWeight S ρ Z) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

private theorem exp_filter_card (Z B : Finset V) :
    Real.exp ((Z.filter (· ∈ B)).card : ℝ) =
      ∏ a ∈ Z, Real.exp (if a ∈ B then 1 else 0) := by
  rw [← Real.exp_sum, Finset.sum_boole]

/-- Exponential moment with the event that one specified site is selected
kept inside the expectation. -/
theorem bernoulli_selected_exp_moment (S B : Finset V) (ρ : V → ℝ)
    (j : V) (hj : j ∈ S) :
    (∑ Z ∈ S.powerset, if j ∈ Z then
      bernoulliWeight S ρ Z * Real.exp ((Z.filter (· ∈ B)).card : ℝ) else 0) =
    ρ j * Real.exp (if j ∈ B then 1 else 0) *
      ∏ a ∈ S.erase j, (ρ a * Real.exp (if a ∈ B then 1 else 0) + (1 - ρ a)) := by
  let f (a : V) := ρ a * Real.exp (if a ∈ B then 1 else 0)
  let g (a : V) := if a = j then 0 else 1 - ρ a
  calc
    _ = ∑ Z ∈ S.powerset, (∏ a ∈ Z, f a) * ∏ a ∈ S \ Z, g a := by
      apply Finset.sum_congr rfl
      intro Z hZ
      by_cases hz : j ∈ Z
      · rw [if_pos hz, exp_filter_card, bernoulliWeight]
        have hg : (∏ a ∈ S \ Z, g a) = ∏ a ∈ S \ Z, (1 - ρ a) :=
          Finset.prod_congr rfl fun a ha => by
            have hn : a ≠ j := fun e => (Finset.mem_sdiff.mp ha).2 (e.symm ▸ hz)
            simp [g, hn]
        rw [hg]
        simp only [f, Finset.prod_mul_distrib]
        ring
      · rw [if_neg hz, Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hj, hz⟩)]
        · rw [mul_zero]
        · simp [g]
    _ = ∏ a ∈ S, (f a + g a) := (Finset.prod_add f g S).symm
    _ = _ := by
      rw [← Finset.mul_prod_erase S _ hj]
      simp only [g, if_pos rfl, add_zero]
      congr 1
      exact Finset.prod_congr rfl fun a ha => by simp [f, g, (Finset.mem_erase.mp ha).1]

theorem bernoulli_selected_probability (S : Finset V) (ρ : V → ℝ)
    (j : V) (hj : j ∈ S) :
    (∑ Z ∈ S.powerset, if j ∈ Z then bernoulliWeight S ρ Z else 0) = ρ j := by
  simpa using bernoulli_selected_exp_moment S ∅ ρ j hj

/-- An exponential upper bound on the joint event that j is selected and
the number of selected sites in B exceeds the threshold. -/
theorem bernoulli_selected_tail (S B : Finset V) (ρ : V → ℝ)
    (hρ : ∀ a, 0 ≤ ρ a ∧ ρ a ≤ 1) (j : V) (hj : j ∈ S) (D : ℝ) :
    (∑ Z ∈ S.powerset, if j ∈ Z ∧ D < ((Z.filter (· ∈ B)).card : ℝ)
      then bernoulliWeight S ρ Z else 0) ≤
      ρ j * Real.exp (1 - D + (Real.exp 1 - 1) * ∑ a ∈ S.filter (· ∈ B), ρ a) := by
  let c := Real.exp 1 - 1
  have hc : 0 ≤ c := sub_nonneg.mpr
    (Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr zero_le_one))
  have he (a : V) : ρ a * Real.exp (if a ∈ B then 1 else 0) + (1 - ρ a) ≤
      Real.exp (if a ∈ B then c * ρ a else 0) := by
    by_cases ha : a ∈ B
    · simp only [if_pos ha]
      have h := Real.add_one_le_exp (c * ρ a)
      dsimp [c] at h
      linarith
    · simp [ha]
  have hs : (∑ a ∈ S.erase j, if a ∈ B then c * ρ a else 0) ≤
      c * ∑ a ∈ S.filter (· ∈ B), ρ a := by
    simp only [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _)) fun a _ _ => (hρ a).1) hc
  have hp : (∏ a ∈ S.erase j, (ρ a * Real.exp (if a ∈ B then 1 else 0) + (1 - ρ a))) ≤
      Real.exp (c * ∑ a ∈ S.filter (· ∈ B), ρ a) := by
    refine (Finset.prod_le_prod (fun a _ => add_nonneg
      (mul_nonneg (hρ a).1 (Real.exp_nonneg _)) (sub_nonneg.mpr (hρ a).2)) (fun a _ => he a)).trans ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr hs
  have hjexp : Real.exp (if j ∈ B then 1 else 0) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by split <;> norm_num)
  calc
    _ ≤ Real.exp (-D) * ∑ Z ∈ S.powerset, if j ∈ Z then
        bernoulliWeight S ρ Z * Real.exp ((Z.filter (· ∈ B)).card : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Z _
      have hz := bernoulliWeight_nonneg S ρ hρ Z
      by_cases hm : j ∈ Z
      · rw [if_pos hm]
        by_cases ht : D < ((Z.filter (· ∈ B)).card : ℝ)
        · rw [if_pos ⟨hm, ht⟩, mul_left_comm, ← Real.exp_add]
          exact le_mul_of_one_le_right hz (Real.one_le_exp_iff.mpr (by linarith))
        · rw [if_neg (fun h => ht h.2)]
          exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hz (Real.exp_nonneg _))
      · simp [hm]
    _ ≤ Real.exp (-D) * (ρ j * Real.exp 1 *
        Real.exp (c * ∑ a ∈ S.filter (· ∈ B), ρ a)) := by
      rw [bernoulli_selected_exp_moment S B ρ j hj]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hjexp (hρ j).1) hp
          (Finset.prod_nonneg fun a _ => add_nonneg
            (mul_nonneg (hρ a).1 (Real.exp_nonneg _)) (sub_nonneg.mpr (hρ a).2))
          (mul_nonneg (hρ j).1 (Real.exp_nonneg _)))
        (Real.exp_nonneg _)
    _ = _ := by
      rw [show 1 - D + c * ∑ a ∈ S.filter (· ∈ B), ρ a =
        -D + (1 + c * ∑ a ∈ S.filter (· ∈ B), ρ a) by ring]
      rw [Real.exp_add, Real.exp_add]
      ring

end
end P8Hardcore
