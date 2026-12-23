import Transition.GeometryVacancyBias

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {d : ℕ} {x q v a : ℝ}

theorem product_mean_bounds (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    exp (-(d:ℝ)*x-2*d*x^2) ≤ (1-x)^d ∧ (1-x)^d ≤ exp (-(d:ℝ)*x) := by
  have hp : 0 < 1-x := by linarith
  have hl : -x-2*x^2 ≤ log (1-x) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have h₁ : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
    linarith
  have hu := log_le_sub_one_of_pos hp
  have h := exp_nat_mul (log (1-x)) d
  rw [exp_log hp] at h
  rw [← h,exp_le_exp,exp_le_exp]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) d)]

theorem hit_lower (hq : 0 < q) (hq' : q ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ q)
    (ha : 0 ≤ a) (had : a ≤ d*v) :
    (a-a^2)*q^d ≤ hitMean d q v := by
  have h₁ : q-v ≤ q*exp (-v) := by
    have he := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg v) hq.le
    linarith only [he,mul_le_of_le_one_left hv hq']
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hv') h₁ d
  rw [mul_pow,← exp_nat_mul] at h₂
  have h₃ : exp (d*(-v)) ≤ 1-a+a^2 := by
    refine (exp_le_exp.mpr (show (d:ℝ)*(-v) ≤ -a by linarith)).trans ?_
    rw [exp_neg,← one_div]
    refine (one_div_le_one_div_of_le (by positivity : 0 < a+1) (add_one_le_exp a)
      |>.trans ?_) |>.trans_eq rfl
    rw [div_le_iff₀ (by positivity : 0 < a+1)]
    linarith only [pow_nonneg ha 3]
  unfold hitMean
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (pow_nonneg hq.le d)]

theorem no_hit (hq : 0 ≤ q) (hv : 0 ≤ v) (hv' : v ≤ q) :
    0 ≤ hitMean d q v ∧ hitMean d q v ≤ q^d :=
  ⟨sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hv') (sub_le_self _ hv) _),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr hv') _)⟩

end
end Transition.Vacancy
#print axioms Transition.Vacancy.product_mean_bounds
#print axioms Transition.Vacancy.hit_lower
