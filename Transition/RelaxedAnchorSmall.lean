import Transition.RelaxedAnchorScale
namespace Transition.Relaxed
open Real
noncomputable section
variable {d : ℕ} {p t : ℝ}

theorem tiny_rate (h : RateScale d p) (ht : 0 ≤ t) (ht' : t ≤ p) (hb : d*t ≤ 1/8) :
    rateCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
  have hp : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have hh := overlap_hellinger h.pos hp ht ht'
  have he : (Real.sqrt t+p)^2 ≤ 2*t+2*p^2 := by
    nlinarith [sq_nonneg (Real.sqrt t-p),Real.sq_sqrt ht]
  obtain ⟨h0,_,h1⟩ := coeff_bounds h
  have hc : rateCoeff d p*(Real.sqrt t+p)^2 ≤ 1 := by
    refine (mul_le_mul h1 he (sq_nonneg _) (by positivity)).trans ?_
    linarith only [hb,h.budget,h.size]
  rw [show t-p^2=(Real.sqrt t+p)*(Real.sqrt t-p) by
    nlinarith [Real.sq_sqrt ht],mul_pow,← mul_assoc]
  exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans hh

theorem middle_rate (h : RateScale d p) (ht : 1/8 ≤ d*t) (ht' : t ≤ 3*p/4) :
    rateCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
  have hp := h.pos
  have hdp : 0 < (d:ℝ) := by linarith only [h.dmin]
  have hp' : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith : (0:ℝ) < d*t) hdp.le
  have ht1 : p^2 ≤ t := by
    apply le_of_mul_le_mul_left _ hdp
    linarith only [h.budget,h.size,ht]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 8*(d*t) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hdp.ne' ht0.ne',
    show Real.log d = L d from rfl] at hlog
  have hlarge : 0.9*L d ≤ Real.log t - (2*Real.log p + 1) := by
    linarith only [hlog,h.lp,h.lmin,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  obtain ⟨h0,_,h1⟩ := coeff_bounds h
  have hsq : (t-p^2)^2 ≤ t*(3*p/4) := by
    rw [sq]
    have he := sub_le_self t (sq_nonneg p)
    exact mul_le_mul he (he.trans ht') (sub_nonneg.mpr ht1) ht0.le
  refine (mul_le_mul h1 hsq (sq_nonneg _) (by positivity)).trans
    (le_trans ?_ (overlap_tangent hp hp' ht0.le (by linarith)))
  unfold xlog
  linarith only [mul_le_mul_of_nonneg_left hlarge ht0.le,
    mul_le_mul_of_nonneg_left h.dp ht0.le,sq_nonneg p]

end
end Transition.Relaxed
