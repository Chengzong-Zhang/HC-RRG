import Transition.GeometryVacancyFieldLarge
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {κ : ℝ}

theorem middle_slack (hk : 0 < κ) (hk' : κ ≤ β/100) :
    ∀ᶠ d in atTop, power d (-β/5)+√(y d β) ≤ 0.01 ∧
    power d (-κ/3)+2*y d β+3*L d*(power d (-β/5)+√(y d β)) ≤ power d (-2*(κ/10)) ∧
    power d (-β/5) ≤ power d (-2*(κ/10)) := by
  filter_upwards [large_degree,slack (by positivity : 0 < κ/10)] with d hd hh
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd.1
  have hp : 0 < (d:ℝ) := by linarith
  have hL : 1 ≤ L d := by linarith [hd.2]
  have h₁ : power d (-β/5) ≤ power d (-κ/3) :=
    rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₂ : y d β ≤ power d (-κ/3) :=
    rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₃ : √(y d β) ≤ power d (-κ/3) := by
    rw [sqrt_eq_rpow,y,power,← Real.rpow_mul hp.le]
    exact rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₄ : 0 ≤ power d (-κ/3) := rpow_nonneg hp.le _
  have h₅ : power d (-2*(κ/10)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos h₀ (by linarith)
  have hh' : power d (κ/10)*power d (-κ/3) ≤ power d (-2*(κ/10)) := by
    unfold power
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have hb := (mul_le_mul_of_nonneg_right hh.le h₄).trans hh'
  have hw := mul_le_mul_of_nonneg_right (show 1 ≤ L d^2 from one_le_pow₀ hL) h₄
  have hx := mul_le_mul_of_nonneg_right (show L d ≤ L d^2 by nlinarith) h₄
  refine ⟨?_,?_,rpow_le_rpow_of_exponent_le h₀ (by linarith)⟩
  · linarith only [hb,hw,h₅,h₁,h₃,h₄]
  · linarith only [hb,hw,hx,h₄,h₂,mul_le_mul_of_nonneg_left (add_le_add h₁ h₃)
      (by linarith : 0 ≤ L d)]

theorem logistic_shift {a b δ : ℝ} (hδ : 0 ≤ δ) (h₀ : a-b ≤ δ) :
    h a-h b ≤ δ := by
  by_cases hab : a ≤ b
  · refine (sub_nonpos.mpr ?_).trans hδ
    rw [h,h,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [exp_le_exp.mpr hab]
  have ht := logistic_difference a (sub_pos.mpr (not_le.mp hab))
  rw [sub_sub_cancel] at ht
  exact ht.trans h₀

end
end Transition.Field
#print axioms Transition.Field.middle_slack
#print axioms Transition.Field.logistic_shift
