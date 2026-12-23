import Transition.GeometrySigmaBound
namespace Transition
noncomputable section
open Real Filter Set

theorem logisticD_approx (x : ℝ) : 1/4 - |x|/4 ≤ logisticD x := by
  have hm : LipschitzWith (Real.nnabs (1/4)) logisticD := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (logisticD_hasDeriv t).differentiableAt)
    intro t
    rw [(logisticD_hasDeriv t).deriv,← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,
        Real.coe_nnabs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    exact logisticDD_bound t
  have ht := hm.dist_le_mul x 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,Real.coe_nnabs,abs_of_pos (by norm_num : (0:ℝ)<1/4),
    show logisticD 0 = 1/4 by norm_num [logisticD,h]] at ht
  linarith [(abs_le.mp ht).1]

variable {d : ℕ} {s σ b a : ℝ}

theorem SigmaCenter.distance (hc : SigmaCenter d s σ b a) (hlog : 10 ≤ Real.log (L d)) :
    |b-2/L d| * L d ≤ 5*Real.log (L d) := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  rw [show |b-2/L d| * L d = |(b-2/L d)*L d| by rw [abs_mul,abs_of_pos hp],sub_mul,div_mul_cancel₀ _ hp.ne',abs_le]
  constructor <;> linarith [hc.tight hlog,mul_pos hc.hb.1 hp]

theorem SigmaCenter.centerSlope (hc : SigmaCenter d s σ b a) (hlog : 10 ≤ Real.log (L d)) :
    |slopeX s (2/L d) b + (1-σ)| ≤ 5*Real.log (L d) := by
  obtain ⟨hlo,hhi,h3⟩ := scale_sandwich hc.hd hc.hl hc.hs
  rw [slopeX,inv_div,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (logisticD_approx (b-2/L d)) hc.hs.1.le,
      mul_le_mul_of_nonneg_right hhi (abs_nonneg (b-2/L d)),hc.distance hlog,hc.hσ.2]
  · linarith [mul_le_mul_of_nonneg_left (logisticD_bounds (b-2/L d)).2 hc.hs.1.le,hc.hσ.1]

theorem SigmaCenter.min_error (hc : SigmaCenter d s σ b a) (hlog : 10 ≤ Real.log (L d)) :
    |sigmaSlope d s σ b (2/L d)| * (L d)^2 ≤ 400 * (Real.log (L d))^2 := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  let c := 2/L d
  have hc' : c ∈ Icc (1/L d) (4/L d) :=
    ⟨div_le_div_of_nonneg_right (by norm_num) hp.le,div_le_div_of_nonneg_right (by norm_num) hp.le⟩
  have hs (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : c+u*(a-c) ∈ Icc (1/L d) (4/L d) := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left hc.ha.1 hu.1,
        mul_le_mul_of_nonneg_left hc'.1 (sub_nonneg.mpr hu.2)]
    · linarith [mul_le_mul_of_nonneg_left hc.ha.2 hu.1,
        mul_le_mul_of_nonneg_left hc'.2 (sub_nonneg.mpr hu.2)]
  have h0 : 0 < 1/L d := by positivity
  obtain ⟨u,hu,he⟩ := quadratic_mvt (sigmaSlope d s σ b)
    (fun y => slopeX s y b + (1-σ)) (fun y => 1/y^2 - s*logisticDD (b-y))
    c (a-c) (fun u h => sigma_deriv _ _ _ _ (h0.trans_le (hs u h).1))
    (fun u h => (slope_xx_deriv _ _ (h0.trans_le (hs u h).1)).add_const _)
  rw [add_sub_cancel,hc.hz] at he
  let y := c+u*(a-c)
  have hb : (L d)^2/32 ≤ 1/y^2 - s*logisticDD (b-y) := by
    have hi := inv_anti₀ (h0.trans_le (hs u hu).1) (hs u hu).2
    rw [inv_div] at hi
    change L d/4 ≤ y⁻¹ at hi
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-y))).2 hc.hs.1.le
    rw [one_div,← inv_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hi 2,(scale_sandwich hc.hd hl hc.hs).2.1]
  let D := slopeX s c b + (1-σ)
  have hD : |D| ≤ 5 * Real.log (L d) := hc.centerSlope hlog
  have hq : D^2 ≤ (5*Real.log (L d))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hm : sigmaSlope d s σ b c + D*(a-c) + (L d)^2*(a-c)^2/64 ≤ 0 := by
    change 0 = sigmaSlope d s σ b c + D*(a-c) +
      (1/y^2 - s*logisticDD (b-y))*(a-c)^2/2 at he
    linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg (a-c))]
  change |sigmaSlope d s σ b c| * (L d)^2 ≤ _
  rw [abs_of_nonneg (hc.minimum hc')]
  have aux (l g D t u : ℝ) (hg : g + D*t + l^2*t^2/64 ≤ 0)
      (hd : D^2 ≤ (5*u)^2) : g*l^2 ≤ 400*u^2 := by
    linear_combination l^2 * hg + 16 * hd + (1/64) * sq_nonneg (l^2*t+32*D)
  exact aux _ _ _ _ _ hm hq

end
end Transition
