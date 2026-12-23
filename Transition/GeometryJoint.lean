import Transition.GeometryExpansion

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def jointKappa (C : ℝ) : ℝ := (0.000001/(C+1))^2 / 10000

theorem jointKappa_range {C : ℝ} (hC : 1 ≤ C) :
    0 < jointKappa C ∧ jointKappa C ≤ 0.01 := by
  have hp : 0 < C+1 := by linarith
  have hu : 0.000001/(C+1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  unfold jointKappa
  exact ⟨by positivity,by nlinarith [pow_le_pow_left₀ (by positivity) hu 2]⟩

def jointRate (d : ℕ) (κ r u t : ℝ) :=
  r*Real.log (exp 1*d/r)-r^2/2 + κ*L d*t + power d (-κ)*r^2/2 +
    u*Real.log (exp 1*d/u) - (1-exp (-6))*r*u + 0.006*L d*u

theorem joint_tangent {d : ℕ} {s r : ℝ} (hd : 0 < d) (hs : Scale d s)
    (hr : 0 < r) :
    r*Real.log (exp 1*d/r)-r^2/2 ≤ -(1+s/2)*(r-s) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh := (scale_eq hd hs.1).mp hs
  have he := Real.log_le_sub_one_of_pos (div_pos hs.1 hr)
  rw [Real.log_div hs.1.ne' hr.ne'] at he
  have h := mul_le_mul_of_nonneg_left he hr.le
  rw [mul_sub r (s/r),mul_div_cancel₀ _ hr.ne'] at h
  rw [Real.log_div (by positivity) hr.ne',Real.log_mul (exp_pos _).ne' hp.ne',
      Real.log_exp,show Real.log d = L d by rfl]
  linarith only [h,congrArg (r*·) hh,sq_nonneg (r-s)]

theorem joint_entropy {d : ℕ} {u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    u*Real.log (exp 1*d/u) ≤ 1.02*L d*u + power d (-0.02) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_mul,mul_zero,zero_add]
    unfold power
    positivity
  have hz : 0 < power d (-0.02) := by unfold power; positivity
  have he := Real.log_le_sub_one_of_pos (div_pos hz h)
  rw [Real.log_div hz.ne' h.ne',show Real.log (power d (-0.02)) = -0.02 * L d from
    Real.log_rpow hp _] at he
  have ht := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub u (power d (-0.02)/u),mul_div_cancel₀ _ h.ne'] at ht
  rw [Real.log_div (by positivity) h.ne',Real.log_mul (exp_pos _).ne' hp.ne',
      Real.log_exp,show Real.log d = L d by rfl]
  linarith only [ht]

theorem joint_cross {d : ℕ} {r u : ℝ} (hd : 0 < d) (hl : 0 < L d)
    (hr : 1.9*L d ≤ r) (hu : 0 ≤ u) :
    u*Real.log (exp 1*d/u) - (1-exp (-6))*r*u + 0.006*L d*u ≤
    -0.75*L d*u + power d (-0.02) := by
  have he : exp (-6) ≤ 1/64 := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h6 := pow_le_pow_left₀ (by norm_num) h 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) h6
  have hru := mul_nonneg (le_trans (by positivity) hr) hu
  linarith only [mul_le_mul_of_nonneg_right he hru,
    mul_le_mul_of_nonneg_right hr hu,joint_entropy hd hu,mul_nonneg hl.le hu]

end
end Transition
