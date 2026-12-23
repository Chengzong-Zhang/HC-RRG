import Transition.GeometrySigma
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def stripRadius (d : ℕ) (v : ℝ) := Real.sqrt (v/L d)/10

variable {d : ℕ} {s σ b a v x t : ℝ}

theorem stripRadius_zoom (hp : 0 < L d) (hv : 0 < v) :
    stripRadius d v = zoom d v / 20 := by
  unfold stripRadius zoom
  rw [Real.sqrt_div hv.le,Real.sqrt_mul hp.le]
  have hs := Real.sqrt_pos_of_pos hp
  field_simp
  nlinarith [congrArg (· * Real.sqrt v) (Real.sq_sqrt hp.le)]

theorem stripRadius_upper (hp : 0 < L d) (hv : 0 < v) (hu : v ≤ 0.01/L d) :
    2*stripRadius d v ≤ 0.02/L d := by
  have he : Real.sqrt (L d*v) ≤ 0.1 := by
    nlinarith [(le_div_iff₀ hp).mp hu,Real.sq_sqrt (mul_pos hp hv).le]
  rw [stripRadius_zoom hp hv,le_div_iff₀ hp]
  unfold zoom
  have ha := div_mul_cancel₀ (2*Real.sqrt (L d*v)) hp.ne'
  linarith only [ha,he]

theorem sigma_quadratic (hc : SigmaCenter d s σ b a)
    (hx : 0.9/L d ≤ x) (hu : x ≤ a) :
    sigmaSlope d s σ b x ≤ (L d*(x-a))^2 := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  have hy := (by positivity : 0 < 0.9/L d).trans_le hx
  have hsub (u : ℝ) (h : u ∈ Icc (0:ℝ) 1) : x ≤ a+u*(x-a) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2) (sub_nonpos.mpr hu)]
  obtain ⟨u,hu',he⟩ := quadratic_mvt (sigmaSlope d s σ b)
    (fun y => slopeX s y b + (1-σ)) (fun y => 1/y^2 - s*logisticDD (b-y))
    a (x-a) (fun u h => sigma_deriv _ _ _ _ (hy.trans_le (hsub u h)))
    (fun u h => (slope_xx_deriv _ _ (hy.trans_le (hsub u h))).add_const _)
  rw [add_sub_cancel,hc.hz,hc.hx,zero_mul,zero_add,zero_add] at he
  let y := a+u*(x-a)
  have hi := inv_anti₀ (by positivity : 0 < 0.9/L d) (hx.trans (hsub u hu'))
  rw [inv_div] at hi
  have hb : 1/y^2 - s * logisticDD (b-y) ≤ 2*(L d)^2 := by
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-y))).1 hc.hs.1.le
    have hs := (scale_sandwich hc.hd hc.hl hc.hs).2.1
    rw [one_div,← inv_pow]
    have h0 : 0 < y := hy.trans_le (hsub u hu')
    change y⁻¹ ≤ L d / 0.9 at hi
    have hh : y⁻¹ ≤ (10/9)*L d := hi.trans_eq (by ring)
    have hk : L d ≤ (L d)^2 := by nlinarith
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,hd,hs,hk,sq_nonneg (L d)]
  rw [he,mul_pow]
  change (1/y^2 - s * logisticDD (b-y))*(x-a)^2/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (x-a))]

theorem strip_slope (hc : SigmaCenter d s σ b a)
    (hv : 0 < v) (hu : v ≤ 0.01/L d) (ht : b+v ≤ t) (ht' : t ≤ Real.log 1.05)
    (hx : x ∈ Icc (a-2*stripRadius d v) a) :
    0 < x ∧ sigmaSlope d s σ t x ≤ -(L d*v)/4 := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  have hh := stripRadius_upper hp hv hu
  have ha : 0.9/L d ≤ x := by
    rw [div_le_iff₀ hp]
    linarith [(div_le_iff₀ hp).mp hc.ha.1,(le_div_iff₀ hp).mp hh,
      mul_le_mul_of_nonneg_right hx.1 hp.le]
  have hy := (by positivity : 0 < 0.9/L d).trans_le ha
  have h4 := hx.2.trans (hc.ha.2.trans ((div_le_iff₀ hp).mpr (by linarith) : 4/L d ≤ 0.09))
  have he := slope_upper_shift hl (scale_sandwich hc.hd hl hc.hs).1 hc.hb.1.le
    (by linarith : 0 < t-b)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)] : b+(t-b) ≤ 0.1)
    ⟨hy,h4⟩
  rw [add_sub_cancel] at he
  have hq := sigma_quadratic hc ha hx.2
  have hr : -(L d*(x-a)) ≤ (L d*zoom d v)/10 := by
    have h1 := hx.1
    rw [stripRadius_zoom hp hv] at h1
    linarith [mul_le_mul_of_nonneg_right h1 hp.le]
  have h2 := pow_le_pow_left₀ (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hx.2))) hr 2
  rw [neg_sq,div_pow,zoom_sq hp hv] at h2
  refine ⟨hy,?_⟩
  unfold sigmaSlope at *
  linarith [mul_le_mul_of_nonneg_left ht hp.le,mul_pos hp hv]

end
end Transition

