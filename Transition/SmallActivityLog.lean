import Transition.SmallActivityFieldH
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000

theorem sinh_sq (t : ℝ) : t^2 ≤ (sinh t)^2 := by
  have hm : Monotone (fun x : ℝ => sinh x - x) :=
    monotone_of_hasDerivAt_nonneg (f':= fun x => cosh x - 1)
      (fun x => (hasDerivAt_sinh x).sub (hasDerivAt_id' x))
      (fun x => sub_nonneg.mpr (one_le_cosh x))
  rcases le_total 0 t with ht|ht
  · have h := hm ht
    simp only [sinh_zero,sub_zero] at h
    exact pow_le_pow_left₀ ht (sub_nonneg.mp h) 2
  have h := hm ht
  simp only [sinh_zero,sub_zero] at h
  simpa using pow_le_pow_left₀ (neg_nonneg.mpr ht) (neg_le_neg (sub_nonpos.mp h)) 2

theorem log_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u*v*(log u-log v)^2 ≤ (u-v)^2 := by
  let t := (log u-log v)/2
  have h1 : exp t ^ 2 = u/v := by
    rw [sq,← exp_add,show t+t = log u-log v by unfold t; ring,
      exp_sub,exp_log hu,exp_log hv]
  have h2 : exp (-t) ^ 2 = v/u := by
    rw [sq,← exp_add,show -t + -t = log v-log u by unfold t; ring,
      exp_sub,exp_log hu,exp_log hv]
  have h3 : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  calc
    _ = 4*u*v*t^2 := by unfold t; ring
    _ ≤ 4*u*v*(sinh t)^2 := mul_le_mul_of_nonneg_left (sinh_sq t) (by positivity)
    _ = u*v*((exp t)^2 - 2*(exp t * exp (-t)) + (exp (-t))^2) := by rw [sinh_eq]; ring
    _ = _ := by rw [h1,h2,h3]; field_simp; ring

theorem cosine_lip (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by norm_num : (0:ℝ) ≤ 2))
    abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

def chi (x : ℝ) := cos (π / 2 * min |x| 1)

theorem chi_lip (x y : ℝ) : |chi x - chi y| ≤ π/2 * |x-y| := by
  refine (cosine_lip _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < π/2)]
  refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (by positivity)
  exact max_le (abs_abs_sub_abs_le _ _) (by simp)

theorem chi_zero {x : ℝ} (h : 1 ≤ |x|) : chi x = 0 := by
  rw [chi,min_eq_right h,mul_one,cos_pi_div_two]

theorem chi_small {x : ℝ} (h : |x| ≤ 1) : chi x = cos (π / 2 * x) := by
  rw [chi,min_eq_left h]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,mul_neg,cos_neg]
end
end Transition.Amp
#print axioms Transition.Amp.log_sq
#print axioms Transition.Amp.chi_lip
