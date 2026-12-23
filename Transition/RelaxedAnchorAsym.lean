import Transition.RelaxedAnchorCoexist
namespace Transition.Relaxed
open Real Filter
noncomputable section
variable {n d m : ℕ} {K ε : ℝ}

def switchRadius (d : ℕ) (K : ℝ) := 8*d + 16 + 2*|K|

theorem heavy_exp_small (hd : 0 < d) (hl : 0 < L d) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, L d/d ≤ (m:ℝ)/n →
      4*momentPoly n d m * exp ((n:ℝ)*(-((m:ℝ)/n)^4)) ≤ ((n:ℝ)^(-K))^2 := by
  let ζ := (L d/d)^4
  have hz : 0 < ζ := by unfold ζ; positivity
  have h : Tendsto (fun n : ℕ => (4*anchorConst d)*((n:ℝ)^(15+2*K) * exp (-ζ*n))) atTop
      (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15+2*K) ζ hz).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,mul_zero] using (tendsto_const_nhds (x:=4*anchorConst d)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)]
    with n hh hn m hm hlo
  have hp : 0 < (n:ℝ) := by positivity
  have h1 := pow_le_pow_left₀ (by positivity) hlo 4
  have h2 : (n:ℝ)*(-((m:ℝ)/n)^4) ≤ -ζ*n := by
    unfold ζ
    linarith only [mul_le_mul_of_nonneg_right h1 hp.le]
  have hc := momentPoly_bound hn hd hm
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    (Real.exp_le_exp.mpr h2) (exp_nonneg _) (by unfold anchorConst; positivity)
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_right hh.le (sq_nonneg ((n:ℝ)^(-K)))
  rw [one_mul] at h4
  refine le_trans (le_of_eq ?_) h4
  have he : (n:ℝ)^(15+2*K) * ((n:ℝ)^(-K))^2 = (n:ℝ)^15 := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      show (15:ℝ)+2*K + -K*↑(2:ℕ) = ↑(15:ℕ) by norm_num; ring,Real.rpow_natCast]
  rw [← he]
  ring

theorem switch_parameter (hn : 100000000 ≤ (n:ℝ)) :
    let t := Real.sqrt (Real.log n/n)
    2*t ≤ 1 ∧
    exp (8*(n:ℝ)*d*t^2-switchRadius d K*Real.sqrt ((n:ℝ)*Real.log n)*t) ≤
      ((n:ℝ)^(-K))^2 / ((n:ℝ)^16) := by
  intro t
  have hp : 0 < (n:ℝ) := by linarith
  have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ n)
  have ht : t^2 = Real.log n/n := Real.sq_sqrt (by positivity)
  have he : Real.sqrt ((n:ℝ)*Real.log n)*t = Real.log n := by
    unfold t
    rw [Real.sqrt_mul hp.le,Real.sqrt_div hl,show Real.sqrt (n:ℝ)*Real.sqrt (Real.log n)*
      (Real.sqrt (Real.log n)/Real.sqrt n) = Real.sqrt (Real.log n)^2 by
        have hnz := (Real.sqrt_pos_of_pos hp).ne'
        rw [← mul_div_assoc,mul_assoc,mul_div_cancel_left₀ _ hnz,sq],
      Real.sq_sqrt hl]
  constructor
  · have hb : t^2 ≤ 0.001 := by
      rw [ht,div_le_iff₀ hp]
      exact log_large hn
    nlinarith
  · rw [mul_assoc (switchRadius d K),he,ht,show 8*(n:ℝ)*d*(Real.log n/n) =
        8*d*Real.log n by field_simp; ring,← Real.log_le_log_iff (exp_pos _) (by positivity),
        Real.log_exp,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp,
        Real.log_pow,switchRadius]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self K) hl]
end
end Transition.Relaxed
