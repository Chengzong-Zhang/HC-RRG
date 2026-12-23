import Transition.SmallActivityLeaf
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 650000

/-- Eliminating a leaf multiplies its parent's activity by (1+u)⁻¹ while
leaving its marginal unchanged. The log factor records the resulting
increase in the inverse coefficient of the variance bound. -/
def reserve (p x : ℝ) := 1/100 + (p/(1-p))*log (2/x)/10

variable {p x y : ℝ}

theorem reserve_bounds (hp : 0 ≤ p) (hp' : 0 < 1-p) (hpx : p ≤ x*(1-p))
    (hx : 0 ≤ x) (hx' : x ≤ 2) : 1/100 ≤ reserve p x ∧ reserve p x ≤ 9/100 := by
  rcases hx.eq_or_lt with rfl|hx
  · norm_num [reserve]
  have hl : 0 ≤ log (2/x) := log_nonneg ((one_le_div hx).mpr hx')
  have hd := div_nonneg hp hp'.le
  have hh := (div_le_iff₀ hp').mpr hpx
  have he : x * log (2/x) ≤ 4/5 := by
    have hey := Real.log_le_sub_one_of_pos (div_pos (div_pos (by norm_num : (0:ℝ) < 2) hx)
      (exp_pos 1))
    rw [Real.log_div (by positivity) (exp_pos 1).ne',Real.log_exp] at hey
    have ht : log (2/x) ≤ 2/x/exp 1 := by linarith
    have h₀ : (5:ℝ)/2 ≤ exp 1 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8+1) (Real.add_one_le_exp (1/8)) 8
      rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/8) = 1 by norm_num] at hpow
      exact le_trans (by norm_num) hpow
    calc
      _ ≤ x * (2/x/exp 1) := mul_le_mul_of_nonneg_left ht hx.le
      _ = 2/exp 1 := by rw [← mul_div_assoc,mul_div_cancel₀ _ hx.ne']
      _ ≤ 4/5 := (div_le_iff₀ (exp_pos 1)).mpr (by linarith)
  unfold reserve
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith only [(mul_le_mul_of_nonneg_right hh hl).trans he]

theorem reserve_step (hp : 0 ≤ p) (hp' : 0 < 1-p) (hpx : p ≤ x*(1-p))
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    reserve p x + p/(1-p)*(y/(1+y))/10 ≤ reserve p (x/(1+y)) := by
  rcases hx.eq_or_lt with rfl|hx
  · have : p = 0 := by linarith
    simp [this,reserve]
  have hl := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1+y)
  have h : y/(1+y) ≤ log (1+y) := by
    refine le_trans (le_of_eq ?_) hl
    field_simp
  unfold reserve
  rw [div_div_eq_mul_div,mul_div_right_comm (2:ℝ) (1+y) x,log_mul (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (div_nonneg hp hp'.le)]

theorem reserve_compare (hp : 0 ≤ p) (hp' : 0 < 1-p) (hpx : p ≤ x*(1-p))
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hy : 0 ≤ y) (b z : ℝ) :
    p * (b - y/(1+y)*z)^2 / reserve p (x/(1+y)) ≤
      p * b^2 / reserve p x + 10*(y/(1+y)*(1-p))*z^2 := by
  let t := y/(1+y)
  let A := reserve p x
  let D := reserve p (x/(1+y))
  have ha : 0 < A := (by norm_num : (0:ℝ) < 1/100).trans_le
    (reserve_bounds hp hp' hpx hx hx').1
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : A + p/(1-p)*t/10 ≤ D := reserve_step hp hp' hpx hx hy
  have hd' : 0 < D := (add_pos_of_pos_of_nonneg ha (by positivity : 0 ≤ p/(1-p)*t/10)).trans_le hd
  apply (div_le_iff₀ hd').mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by change 0 ≤ p * b^2/A + 10*(t*(1-p))*z^2; positivity))
  change p * (b - t*z)^2 ≤ (p*b^2/A + 10*(t*(1-p))*z^2) * (A + p/(1-p)*t/10)
  rw [← sub_nonneg, show (p*b^2/A + 10*(t*(1-p))*z^2) * (A + p/(1-p)*t/10)
    - p*(b-t*z)^2 = t/(10*(1-p)*A)*(p*b + 10*(1-p)*A*z)^2 by field_simp; ring]
  positivity

end
end Transition.Local
#print axioms Transition.Local.reserve_compare
