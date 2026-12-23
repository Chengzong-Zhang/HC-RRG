import Transition.FineCost
import Transition.FineSeparated

namespace Transition.Fine
noncomputable section
open Real Relaxed
variable {d : ℕ} {p t v : ℝ}

theorem ratio_outside (h : FineScale d p) (hdp : 1 ≤ d*p) (hv : v ≤ 1)
    (ho : outside d p (p*v)) :
    1-v ≤ 2*exp (-0.75*L d) ∨ exp (-0.1*L d) ≤ 1-v := by
  have hl := h.lmin
  have hd : 0 < (d:ℝ) := by linarith only [h.dmin]
  have hp := h.pos
  have hL : 0 < L d := by linarith
  rcases ho with hc|hf
  · left
    have hx : (d:ℝ)*tiny d = exp (-0.75*L d) := by
      rw [show -0.75*L d = L d+ -1.75*L d by ring, exp_add, L,exp_log hd]
      rfl
    rw [← hx]
    linarith only [mul_le_mul_of_nonneg_left hc hd.le,
      mul_le_mul_of_nonneg_right hdp (sub_nonneg.mpr hv)]
  · right
    have he : 2*(d*p)*exp (-0.1*L d) ≤ exp (-5000) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
        (exp_pos _).ne',Real.log_mul (by norm_num) (by positivity),log_exp,log_exp]
      have h1 := Real.log_le_log (mul_pos hd hp) h.dp
      rw [Real.log_mul (by norm_num) hL.ne'] at h1
      linarith only [hl,h1,log_large hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*((d:ℝ)*p) by positivity)
    linarith only [hf,he]

theorem fine_rate (h : FineScale d p) (hdp : 1 ≤ d*p) (ht : 0 ≤ t) (ht' : t ≤ p)
    (ho : outside d p t) : anchorRate d p t ≤ 0 := by
  have hp := h.pos
  have hq : fineCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
    rcases le_total (d*t) (1/8) with h₁|h₁
    · exact Fine.tiny_rate h ht ht' h₁
    rcases le_total t (3*p/4) with h₂|h₂
    · exact Fine.middle_rate h h₁ h₂
    have hv := (div_le_one hp).mpr ht'
    have hh := last_cost h ((le_div_iff₀ hp).mpr (by linarith) : 3/4 ≤ t/p) hv
      (ratio_outside h hdp hv (by rwa [mul_div_cancel₀ _ hp.ne']))
    rwa [mul_div_cancel₀ _ hp.ne'] at hh
  unfold fineCoeff at hq
  rw [anchorRate,pairCorrection]
  rw [add_mul,one_mul,div_mul_eq_mul_div] at hq
  rw [← mul_div_assoc]
  linarith only [hq,sq_nonneg (t-p^2)]

end
end Transition.Fine
