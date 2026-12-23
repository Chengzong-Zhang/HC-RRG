import Transition.Insertion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Transition
open Real Set Finset
noncomputable section
open Classical

def theta (y : ℝ) := exp y / (1+exp y)
def soft (y : ℝ) := Real.log (1+exp y)

theorem theta_deriv (y : ℝ) : HasDerivAt theta (exp y / (1+exp y)^2) y := by
  have he := Real.hasDerivAt_exp y
  convert he.div (he.const_add 1) (by positivity) using 1
  ring

theorem theta_deficit : Monotone (fun t : ℝ => t/4 - theta t) := by
  have h (t : ℝ) : HasDerivAt (fun u : ℝ => u/4 - theta u)
      (1/4-exp t/(1+exp t)^2) t :=
    ((hasDerivAt_id' t).div_const 4).sub (theta_deriv t)
  apply monotone_of_deriv_nonneg (fun x => (h x).differentiableAt)
  intro x
  rw [(h x).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (exp x-1)]

theorem soft_upper (x y : ℝ) (h : x ≤ y) :
    soft x ≤ soft y - theta y * (y-x) + (y-x)^2/8 := by
  let F := fun t : ℝ => soft t - theta y * t - (y-t)^2/8
  have dF (t : ℝ) : HasDerivAt F (theta t - theta y + (y-t)/4) t := by
    have ht : HasDerivAt soft (theta t) t :=
      ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
    convert (ht.sub ((hasDerivAt_id' t).const_mul (theta y))).sub
      ((((hasDerivAt_id' t).const_sub y).pow 2).div_const 8) using 1
    ring
  have hd : Differentiable ℝ F := fun t => (dF t).differentiableAt
  have hm : MonotoneOn F (Iic y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
    intro t ht
    have hty : t ≤ y := Set.mem_Iic.mp (interior_subset ht)
    have h1 : t/4 - theta t ≤ y/4 - theta y := theta_deficit hty
    rw [(dF t).deriv]
    linarith
  have h2 := hm (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
  unfold F at h2
  nlinarith

theorem moving_weight (y : ℝ) {D : ℝ} (hd : 0 < D) {r m : ℕ} (hr : r ≤ m) :
    (1+exp (y-1/D))^r * exp (-(m:ℝ)/(8*D^2)) ≤
      (1+exp y)^r * exp (-theta y * r/D) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  have hh := soft_upper (y-1/D) y (sub_le_self _ (by positivity))
  rw [sub_sub_cancel] at hh
  have he : (1/D)^2/8 = 1/(8*D^2) := by field_simp; ring
  rw [he,soft,soft] at hh
  have h1 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) r)
  have h2 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hr : (r:ℝ) ≤ m)
    (by positivity : 0 ≤ 8*D^2)
  simp only [div_eq_mul_inv] at *
  linarith
end
end Transition
