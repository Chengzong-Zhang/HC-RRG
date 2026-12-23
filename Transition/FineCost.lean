import Transition.FineScale

namespace Transition.Fine
noncomputable section
open Real Relaxed
variable {d : ℕ} {p v : ℝ}

theorem close_cost (h : FineScale d p) (hv : v ≤ 1)
    (hc : 1-v ≤ 2*exp (-0.75*L d)) :
    -(power d (-0.70)/8) ≤ 2*xlog (1-v) := by
  have ha := xlog_tangent (sub_nonneg.mpr hv) (exp_pos (-L d))
  rw [log_exp] at ha
  have hL := h.lmin
  have hd : 0 < (d:ℝ) := by linarith only [h.dmin]
  have hl : 0 < L d := by linarith
  have he : 100*L d*exp (-0.75*L d) ≤ power d (-0.70) := by
    rw [power,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_mul (by norm_num) hl.ne',log_exp,Real.log_rpow hd,
      show Real.log d = L d from rfl]
    linarith [log_large hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have hb : exp (-L d) ≤ exp (-0.75*L d) := exp_le_exp.mpr (by linarith)
  linarith only [ha,he,hb,mul_le_mul_of_nonneg_left hc hl.le,
    sub_nonneg.mpr hv, mul_le_mul_of_nonneg_right hL (exp_nonneg (-0.75*L d)),
    exp_pos (-0.75*L d)]

theorem overlap_cost (h : FineScale d p) (hv : 3/4 ≤ v) (hv' : v ≤ 1)
    (ho : 1-v ≤ 2*exp (-0.75*L d) ∨ exp (-0.1*L d) ≤ 1-v) :
    p*(v^2*(1-Real.log p)-power d (-0.70)/8) - 2*p^2 ≤ overlapCost p (p*v) := by
  have hp := h.pos
  have hp' : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have hL := h.lmin
  have hh : 0.99*L d ≤ 1-Real.log p := by linarith only [h.lp]
  have h0 : 0 ≤ 1-Real.log p := by linarith
  have h1 := xlog_one (show 0 ≤ v by linarith)
  refine le_trans ?_ (overlap_expansion hp hp' (by linarith : 0 ≤ v))
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hx := mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')) h0
  have hy := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv')
  have hz := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hv')
  rcases ho with hc|hf
  · linarith only [h1,hx,hy,hz,sub_nonneg.mpr hv',close_cost h hv' hc]
  · have h2 := Real.log_le_log (exp_pos _) hf
    rw [log_exp] at h2
    have h3 : -(0.1*L d)*(1-v) ≤ xlog (1-v) := by
      unfold xlog
      linarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hv')]
    have he : 0 ≤ power d (-0.70) := by unfold power; positivity
    linarith only [h1,hx,hy,hz,sub_nonneg.mpr hv',h3,he]

theorem last_cost (h : FineScale d p) (hv : 3/4 ≤ v) (hv' : v ≤ 1)
    (ho : 1-v ≤ 2*exp (-0.75*L d) ∨ exp (-0.1*L d) ≤ 1-v) :
    fineCoeff d p*(p*v-p^2)^2 ≤ overlapCost p (p*v) := by
  have hp := h.pos
  have hp' : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have he : 0 ≤ power d (-0.70) := by unfold power; positivity
  have hv₂ : 1/2 ≤ v^2 := by nlinarith
  have hu : v^2 ≤ 1 := by nlinarith
  have hs : (p*v-p^2)^2 ≤ p^2*v^2 := by
    rw [← mul_pow]
    have hq : 0 ≤ p*v-p^2 := by nlinarith
    exact pow_le_pow_left₀ hq (sub_le_self _ (sq_nonneg _)) _
  obtain ⟨_,hb,_⟩ := fine_coeff_bounds h
  have h2 : (d/2 + 4*d*p + 1)*p*v^2 ≤
      v^2*(1-Real.log p) - power d (-0.70)/8 - 2*p := by
    linarith only [mul_le_mul_of_nonneg_left h.gap (sq_nonneg v),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*(d:ℝ)*p^2+p by positivity),
      mul_le_mul_of_nonneg_left hv₂ he,h.budget,h.tiny,he]
  refine (mul_le_mul hb hs (sq_nonneg _) (by positivity)).trans
    (le_trans ?_ (overlap_cost h hv hv' ho))
  linarith only [mul_le_mul_of_nonneg_left h2 hp.le]

end
end Transition.Fine
