import Transition.GeometrySeries
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s σ b a : ℝ}

theorem SigmaCenter.minimum (hc : SigmaCenter d s σ b a) {x : ℝ} (hx : x ∈ Icc (1/L d) (4/L d)) :
    0 ≤ sigmaSlope d s σ b x := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  have h0 : 0 < 1/L d := by positivity
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : a+u*(x-a) ∈ Icc (1/L d) (4/L d) := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 hu.1,
       mul_le_mul_of_nonneg_left hc.ha.1 (sub_nonneg.mpr hu.2)]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hu.1,
       mul_le_mul_of_nonneg_left hc.ha.2 (sub_nonneg.mpr hu.2)]
  obtain ⟨u,hu,he⟩ := quadratic_mvt (sigmaSlope d s σ b)
    (fun y => slopeX s y b + (1-σ)) (fun y => 1/y^2 - s*logisticDD (b-y))
    a (x-a) (fun u h => sigma_deriv _ _ _ _ (h0.trans_le (hseg u h).1))
    (fun u h => (slope_xx_deriv _ _ (h0.trans_le (hseg u h).1)).add_const _)
  rw [add_sub_cancel,hc.hz,hc.hx,zero_mul,zero_add,zero_add] at he
  have hi := inv_anti₀ (h0.trans_le (hseg u hu).1) (hseg u hu).2
  rw [inv_div] at hi
  rw [he,one_div,← inv_pow]
  apply div_nonneg (mul_nonneg _ (sq_nonneg _)) (by norm_num)
  have hd := mul_le_mul_of_nonneg_left
    (abs_le.mp (logisticDD_bound (b-(a+u*(x-a))))).2 hc.hs.1.le
  nlinarith [pow_le_pow_left₀ (by positivity) hi 2,(scale_sandwich hc.hd hl hc.hs).2.1]

theorem SigmaCenter.tight (hc : SigmaCenter d s σ b a) (hlog : 10 ≤ Real.log (L d)) :
    b*L d ≤ 5*Real.log (L d) := by
  have hl := hc.hl
  have hL : 0 < L d := by linarith
  have hb := hc.hb
  obtain ⟨hlo,hhi,hs⟩ := scale_sandwich hc.hd hc.hl hc.hs
  have hu : b ≤ 0.1 := by linarith [hb.2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hm := hc.minimum (x:=1/L d)
    ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hL.le⟩
  rw [sigmaSlope,slope,one_div,Real.log_inv,← one_div] at hm
  by_cases hx : b ≤ 1/L d
  · linarith [(le_div_iff₀ hL).mp hx]
  have hp : 0 < 1/L d := by positivity
  have hu' : exp (b-1/L d) ≤ 1.05 :=
    (exp_le_exp.mpr (by linarith [hb.2] : b-1/L d ≤ Real.log 1.05)).trans_eq
      (Real.exp_log (by norm_num))
  have hlow : 1/2 + (b-1/L d)*0.24 ≤ h (b-1/L d) := by
    unfold h
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (b-1/L d)]
  have he : 1/L d * L d = 1 := div_mul_cancel₀ _ hL.ne'
  linarith [mul_le_mul_of_nonneg_left hlow hc.hs.1.le,
    mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ b-1/L d),
    mul_nonneg hc.hσ.1 hp.le]
end
end Transition
