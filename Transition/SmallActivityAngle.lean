import Transition.SmallActivityLog
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000

def angle (W C x : ℝ) := π / 2 * (min (max (log (C * |x|)) 0) W / W)

theorem clip_lip (x y W : ℝ) :
    |min (max x 0) W - min (max y 0) W| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le le_rfl (by simp))

theorem angle_dist (W C : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (angle W C x - angle W C y)^2 ≤ (π^2/W^2) * (log |x| - log |y|)^2 := by
  by_cases hc : C = 0
  · simp only [angle,hc,zero_mul,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h := clip_lip (log (C * |x|)) (log (C * |y|)) W
  rw [log_mul hc (abs_ne_zero.mpr hx),log_mul hc (abs_ne_zero.mpr hy),
    add_sub_add_left_eq_sub] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hh
  simp only [angle,log_mul hc (abs_ne_zero.mpr hx),log_mul hc (abs_ne_zero.mpr hy)]
  rw [← mul_sub,← sub_div,mul_pow,div_pow _ W,div_pow]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (sq_nonneg W))
    (by positivity)).trans ?_
  have hp : 0 ≤ π^2/W^2*(log |x|-log |y|)^2 := by positivity
  rw [show π^2/2^2*((log |x|-log |y|)^2/W^2) = π^2/W^2*(log |x|-log |y|)^2/4 by ring]
  exact div_le_self hp (by norm_num)

theorem pair_chord (a b : ℝ) :
    0 ≤ 2*(1-cos (a-b)) ∧ 2*(1-cos (a-b)) ≤ (a-b)^2 := by
  refine ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _)),?_⟩
  have he : cos (a-b) = 1 - 2*(sin ((a-b)/2))^2 := by
    have he := cos_two_mul' ((a-b)/2)
    rw [show (2:ℝ)*((a-b)/2)=a-b by ring] at he
    linarith [cos_sq_add_sin_sq ((a-b)/2)]
  rw [he]
  linarith [sin_sq_le_sq (x:=(a-b)/2)]

theorem normalized_cost (W C x y : ℝ) :
    |x*y| * (2*(1-cos (angle W C x-angle W C y))) ≤
      π^2/W^2*(x-y)^2 := by
  by_cases hx : x = 0
  · rw [hx,zero_mul,abs_zero,zero_mul]
    positivity
  by_cases hy : y = 0
  · rw [hy,mul_zero,abs_zero,zero_mul]
    positivity
  have h := (pair_chord _ _).2.trans (angle_dist W C hx hy)
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg (x*y))).trans ?_
  rw [abs_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((log_sq (abs_pos.mpr hx) (abs_pos.mpr hy)).trans ?_)
    (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le x y) 2

theorem dot (W C r : ℝ) (x y : ℝ) :
    r*x*cos (angle W C x) * (r*y*cos (angle W C y)) +
    r*x*sin (angle W C x) * (r*y*sin (angle W C y)) ≤
      r*x*(r*y) + π^2/W^2 * ((r*x)^2+(r*y)^2) := by
  have h := (mul_le_mul_of_nonneg_right (neg_le_abs (x*y))
    (pair_chord (angle W C x) (angle W C y)).1).trans (normalized_cost W C x y)
  rw [cos_sub] at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
    mul_nonneg (show 0 ≤ π^2/W^2 by positivity) (sq_nonneg (r*x+r*y))]

theorem kinetic (W C r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : ℝ) :
    (r*x*cos (angle W C x) - s*y*cos (angle W C y))^2 +
    (r*x*sin (angle W C x) - s*y*sin (angle W C y))^2 ≤
      (r*x-s*y)^2 + π^2/W^2 * r*s*(x-y)^2 := by
  have h := (mul_le_mul_of_nonneg_right (le_abs_self (x*y))
    (pair_chord (angle W C x) (angle W C y)).1).trans (normalized_cost W C x y)
  rw [cos_sub] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hr hs),
    congrArg ((r*x)^2 * ·) (cos_sq_add_sin_sq (angle W C x)),
    congrArg ((s*y)^2 * ·) (cos_sq_add_sin_sq (angle W C y))]
end
end Transition.Angle
#print axioms Transition.Angle.kinetic
#print axioms Transition.Angle.dot
