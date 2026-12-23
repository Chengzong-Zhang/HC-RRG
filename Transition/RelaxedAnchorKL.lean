import Transition.RelaxedAnchorMoment
namespace Transition.Relaxed
open Real
noncomputable section
variable {p t x y : ℝ}

theorem xlog_tangent (hx : 0 ≤ x) (hy : 0 < y) :
    x*(Real.log y + 1) - y ≤ xlog x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,xlog,hy.le]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [log_div hy.ne' h.ne',mul_sub x,mul_sub x,mul_div_cancel₀ _ h.ne'] at hh
  unfold xlog
  linarith

theorem xlog_one (hx : 0 ≤ x) : x-1 ≤ xlog x := by
  simpa using xlog_tangent hx zero_lt_one

theorem overlap_tangent (hp : 0 < p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ p) :
    xlog t - t*(2*Real.log p+1) + p^2 ≤ overlapCost p t := by
  have h : 0 < 1-p := by linarith
  have h1 := xlog_tangent (sub_nonneg.mpr ht') (mul_pos hp h)
  have h2 := xlog_tangent (show 0 ≤ 1-2*p+t by linarith) (pow_pos h 2)
  rw [Real.log_mul hp.ne' h.ne'] at h1
  rw [Real.log_pow] at h2
  norm_num at h2
  unfold overlapCost
  unfold xlog at *
  linarith only [h1,h2]

theorem overlap_hellinger (hp : 0 < p) (hp' : p ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ p) :
    (Real.sqrt t-p)^2 ≤ overlapCost p t := by
  apply le_trans _ (overlap_tangent hp hp' ht ht')
  have h1 := mul_le_mul_of_nonneg_left (xlog_tangent (Real.sqrt_nonneg t) hp)
    (show 0 ≤ 2*Real.sqrt t by positivity)
  unfold xlog at *
  rw [Real.log_sqrt ht] at h1
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  nlinarith only [h1,h2,congrArg (fun u => u*Real.log t) h2,congrArg (fun u => u*Real.log p) h2]

theorem xlog_mul_pos (hx : 0 < x) (y : ℝ) :
    xlog (x*y) = x*y*Real.log x + x*xlog y := by
  by_cases hy : y = 0
  · simp [xlog,hy]
  rw [xlog,Real.log_mul hx.ne' hy,xlog]
  ring

theorem overlap_expansion (hp : 0 < p) (hp' : p ≤ 1/2) (hv : 0 ≤ x) :
    p*(x*(1-Real.log p) + xlog x + 2*xlog (1-x)) - 2*p^2 ≤ overlapCost p (p*x) := by
  have h1 := xlog_one (show 0 ≤ 1-2*p+p*x by linarith [mul_nonneg hp.le hv])
  have hi : 0 < 1-p := by linarith
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi) hi.le
  change xlog (1-p) ≤ _ at h2
  rw [overlapCost,show p-p*x=p*(1-x) by ring,xlog_mul_pos hp,xlog_mul_pos hp,
    show xlog p=p*Real.log p from rfl]
  linarith only [h1,h2]

theorem overlap_large (hp : 0 < p) (hp' : p ≤ 1/2) (hv : 3/4 ≤ x) (hv' : x ≤ 1) :
    let H := 1-Real.log p
    p*(x^2*H - 2*Real.exp (-3*H/8-1/2)) - 2*p^2 ≤ overlapCost p (p*x) := by
  intro H
  have hh : 0 ≤ H := by unfold H; linarith [Real.log_le_sub_one_of_pos hp]
  have h1 := xlog_one (show 0 ≤ x by linarith)
  have h2 := xlog_tangent (sub_nonneg.mpr hv') (Real.exp_pos (-3*H/8-1/2))
  rw [Real.log_exp] at h2
  refine le_trans ?_ (overlap_expansion hp hp' (by linarith : 0 ≤ x))
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ hp.le
  change _ ≤ x*H + xlog x + 2*xlog (1-x)
  linarith only [h1,h2,mul_nonneg (mul_nonneg (sub_nonneg.mpr hv)
    (sub_nonneg.mpr hv')) hh]
end
end Transition.Relaxed
