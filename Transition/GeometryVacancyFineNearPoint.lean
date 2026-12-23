import Transition.GeometryVacancyFineNearCrop
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


def factor (d : ℕ) (l : ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) :=
  l*exp (-M d H p)
def cost (d : ℕ) (G : Graph n) (l : ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) (i : Fin n) :=
  8*power d (-0.245)*(L d+row G (Field.low (· ∈ H) p) i)+2*mismatch G l p i

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem factor_bounds : 0.99 ≤ factor d l H p ∧ factor d l H p ≤ 1.05 := by
  unfold factor
  have h₁ : 0.999 ≤ exp (-M d H p) := by
    linarith only [W.small_mass.2,Real.add_one_le_exp (-M d H p)]
  have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr W.small_mass.1.le)
  exact ⟨le_trans (by norm_num : (0.99:ℝ) ≤ 0.999*0.999)
    (mul_le_mul W.hlo h₁ (by norm_num) W.e.activity.le),
    (mul_le_of_le_one_right W.e.activity.le h₂).trans W.e.bounded⟩

theorem pointwise_lower (i : Fin n) :
    factor d l H p*(crop d G H p i*(1-(row G (Field.low (· ∈ H) p) i-M d H p)-cost d G l H p i)) ≤
      Field.low (· ∈ H) p i := by
  by_cases hi : i ∈ H
  · have hh : crop d G H p i = 0 := by
      have hp : 0 ≤ Hit.M₀ d := rpow_nonneg W.q.hp.le _
      simp only [crop,Hit.R,raw,not_not.mpr hi,if_false,min_eq_left hp]
    rw [hh,zero_mul,mul_zero]
    exact (W.m_bounds i).1
  have h₀ := low_equation W.e W.q W.low i hi
  let A := raw G H (high (· ∈ H) p) i
  let u := M d H p-log (l*A/p i)
  have h₁ : 1-(row G (Field.low (· ∈ H) p) i-M d H p)-cost d G l H p i ≤ exp u := by
    apply le_trans _ (Real.add_one_le_exp u)
    unfold u A cost
    linarith only [h₀.2.2]
  have h₂ : 0 ≤ factor d l H p := by linarith only [W.factor_bounds.1]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (W.R_bounds i).1) h₂).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show crop d G H p i ≤ A from min_le_left _ _) (exp_nonneg _))
      h₂).trans_eq ?_
  have hl := W.e.activity
  have hp := (W.e.sites i).1
  have ha : 0 < A := h₀.1
  rw [show Field.low (· ∈ H) p i = p i from if_neg hi,factor]
  unfold u
  rw [exp_sub,exp_log (div_pos (mul_pos hl ha) hp),exp_neg]
  field_simp
  ring

theorem pointwise_upper (i : Fin n) :
    let x := Field.low (· ∈ H) p
    x i+(if bad d G p i then 0 else x i)*(row G x i-M d H p) ≤ factor d l H p*crop d G H p i+
      (if bad d G p i then power d (-0.245) else 0) := by
  intro x
  have h₁ := mul_nonneg (show 0 ≤ factor d l H p by linarith only [W.factor_bounds.1]) (W.R_bounds i).1
  by_cases hb : bad d G p i
  · rw [if_pos hb,if_pos hb,zero_mul,add_zero]
    have hx := W.m_bounds i
    unfold x
    linarith only [hx.2,h₁,mul_nonneg hx.1 W.small_mass.1.le]
  rw [if_neg hb,if_neg hb,add_zero]
  by_cases hi : i ∈ H
  · rw [show x i = 0 from if_pos hi,zero_mul,zero_add]
    exact h₁
  have h := low_equation W.e W.q W.low i hi
  have hl := W.e.activity
  have hp := (W.e.sites i).1
  have hh := exp_le_exp.mpr (sub_nonneg.mp h.2.1)
  rw [exp_log (div_pos (mul_pos hl h.1) hp),le_div_iff₀ hp] at hh
  have hh' := mul_le_mul_of_nonneg_right hh (exp_nonneg (-M d H p))
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (row G x i-M d H p)) hp.le
  rw [exp_sub,div_eq_mul_inv,← exp_neg] at h₂
  rw [W.crop_eq hi hb,factor,show x i = p i from if_neg hi]
  unfold x at *
  linarith only [hh',h₂]

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.pointwise_lower
#print axioms Transition.Field.Fine.Refined.Scene.pointwise_upper
