import Transition.GeometryVacancyProducts

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B K C : Type} [Fintype A] [Fintype K] [Fintype C]
variable {d : ℕ} [Nonempty K] [NeZero d] {b : ℝ}

def conditionalMean (p : C → ℝ) (U : (Fin d → C) → ℝ) :=
  expectation (colorWeight p) U

theorem block_relative (p : C → ℝ) (U : (Fin d → C) → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hb : 0 < b) (hm : b ≤ conditionalMean p U) :
    (∑ g : K × Fin d → C, if blockDeviation p U (conditionalMean p U/10) g
      then colorWeight p g else 0) ≤ 2*exp (-(Fintype.card K:ℝ)*b/440) := by
  have hv : expectation (colorWeight p) (fun x => U x ^ 2) ≤ conditionalMean p U := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (show U x^2 ≤ U x by rw [sq]; exact mul_le_of_le_one_right (hU x).1 (hU x).2)
      (prod_nonneg fun _ _ => hp _)
  have hm' := hb.trans_le hm
  refine (block_bound p U hp hone (M:=1) one_pos hm'.le
    (show 0 < conditionalMean p U/10 by positivity)
    (fun x => by rw [abs_of_nonneg (hU x).1]; exact (hU x).2) hv).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr (Nat.cast_nonneg (Fintype.card K)))) (by norm_num : (0:ℝ) ≤ 440))
  field_simp
  <;> ring

theorem outside_relative (e : B ⊕ (K × Fin d) ≃ A) (f : B → C) (blank : C)
    (U : (Fin d → C) → ℝ) (hU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (hb : 0 < b) :
    (∑ p : P8Hardcore.Pairing A, if
      b ≤ conditionalMean (slotLaw e f blank p) U ∧
      blockDeviation (slotLaw e f blank p) U (conditionalMean (slotLaw e f blank p) U/10)
        (outside e f blank p) then (1:ℝ) else 0) / Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card (K × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card K:ℝ)*b/440)) := by
  let test (p : P8Hardcore.Pairing A) (g : K × Fin d → C) :=
    b ≤ conditionalMean (slotLaw e f blank p) U ∧
      blockDeviation (slotLaw e f blank p) U (conditionalMean (slotLaw e f blank p) U/10) g
  have hs (p σ) : test (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) = test p := by
    funext g
    unfold test slotLaw
    rw [outside_relabel,empirical_perm]
  refine (le_of_eq ?_).trans (outside_condition e f blank test hs
    (r:=2*exp (-(Fintype.card K:ℝ)*b/440)) (by positivity) ?_)
  · apply congrArg (· / (Fintype.card (P8Hardcore.Pairing A):ℝ))
    apply sum_congr rfl
    intro p _
    unfold test
    split_ifs <;> rfl
  intro p
  by_cases hp : b ≤ conditionalMean (slotLaw e f blank p) U
  · simp only [test,hp,true_and]
    refine (le_of_eq ?_).trans (block_relative (K:=K) (slotLaw e f blank p) U
      (fun c => by unfold slotLaw empirical; positivity)
      (empirical_sum _) hU hb hp)
    apply sum_congr (congrArg (fun I : Fintype (K × Fin d → C) => @univ _ I)
      (Subsingleton.elim _ _))
    intro g _
    rfl
  · simp only [test,hp,false_and,if_false,sum_const_zero]
    positivity
end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_relative

