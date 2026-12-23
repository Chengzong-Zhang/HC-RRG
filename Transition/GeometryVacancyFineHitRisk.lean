import Transition.GeometryVacancyFineHitGrid
import Transition.GeometryVacancyFineHitSize
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

variable {a x : ℝ}

def tail (d : ℕ) (x : ℝ) := exp (-(1.4998*d*x))

theorem power_exp (r : Large d) (a : ℝ) : power d a = exp (a*L d) := by
  rw [power,rpow_def_of_pos r.hp,mul_comm]
  rfl

theorem risk (r : Large d) (ha : 0.9999992*L d ≤ a) (hx : a-2*err d ≤ d*x) :
    tail d x ≤ power d (-1.499) ∧ err d*exp (-a) ≤ power d (-1.3) := by
  rw [tail,err,power_exp r,power_exp r,power_exp r,← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith only [ha,hx,r.small.2,r.hL]

theorem risk_bounds (r : Large d) (h : tail d x ≤ power d (-1.499)) :
    1^2*tail d x ≤ power d (-1.496) ∧
    (20*L d)^2*tail d x ≤ power d (-1.496) ∧
    (M₀ d)^2*tail d x ≤ power d (-1.992) ∧
    tail d x/M₀ d ≤ power d (-1.244) ∧
    exp (-12*L d)+20*L d*(tail d x/M₀ d) ≤ 2*power d (-1.244) ∧
    tail d x ≤ power d (-1.493) := by
  have hl : 0 ≤ 20*L d := by linarith [r.hl]
  have hm : 0 < M₀ d := rpow_pos_of_pos r.hp _
  have h₁ : 0 ≤ tail d x := exp_nonneg _
  have h₂ : 20*L d*(tail d x/M₀ d) ≤ power d (-1.244) := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    refine (mul_le_mul (linear r) h h₁ (rpow_nonneg r.hp.le _)).trans ?_
    unfold M₀ power
    rw [← rpow_add r.hp,← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one (by norm_num)
  refine ⟨by rw [one_pow,one_mul]; exact h.trans (rpow_le_rpow_of_exponent_le r.one (by norm_num)),?_,?_,?_,?_,
    h.trans (rpow_le_rpow_of_exponent_le r.one (by norm_num))⟩
  · refine (mul_le_mul (pow_le_pow_left₀ hl (linear r) 2) h h₁ (sq_nonneg _)).trans ?_
    unfold power
    rw [sq,← rpow_add r.hp,← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one (by norm_num)
  · refine (mul_le_mul_of_nonneg_left h (sq_nonneg (M₀ d))).trans ?_
    unfold M₀ power
    rw [sq,← rpow_add r.hp,← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one (by norm_num)
  · exact (le_mul_of_one_le_left (div_nonneg h₁ hm.le) (by linarith [r.hl])).trans h₂
  · rw [two_mul]
    exact add_le_add (by rw [power_exp r,exp_le_exp]; linarith [r.hl]) h₂

theorem pay (r : Large d) :
    100*(L d)*power d (-1.3) ≤ power d (-1.244) ∧
    100*power d (-1.244) ≤ power d (-1.243) ∧
    100*power d (-1.493) ≤ power d (-1.492) := by
  have h₁ : 100*L d ≤ power d 0.056 := by
    have h := r.grow (by decide : 1 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.056)
    rw [pow_one] at h
    linarith only [h,r.hl]
  have h₂ : 100 ≤ power d 0.001 := by linarith only [linear r,r.hL]
  refine ⟨(mul_le_mul_of_nonneg_right h₁ (rpow_nonneg r.hp.le _)).trans_eq ?_,
    (mul_le_mul_of_nonneg_right h₂ (rpow_nonneg r.hp.le _)).trans_eq ?_,
    (mul_le_mul_of_nonneg_right h₂ (rpow_nonneg r.hp.le _)).trans_eq ?_⟩ <;>
    unfold power <;> rw [← rpow_add r.hp] <;> norm_num

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.risk_bounds
#print axioms Transition.Field.Fine.Hit.pay
