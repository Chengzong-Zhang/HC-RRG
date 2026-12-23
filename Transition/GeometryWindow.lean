import Transition.GeometryZoom
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s b a v : ℝ}

theorem Critical.tight (hc : Critical d s b a) (hlog : 10 ≤ Real.log (L d)) :
    b + 0.005 / L d ≤ 5 * Real.log (L d) / L d := by
  have hL := hc.pos
  have hb := hc.hb
  obtain ⟨hlo,hhi,hs⟩ := scale_sandwich hc.hd hc.hl hc.hs
  have hu : b ≤ 0.1 := by linarith [hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hm := hb.2.2.1 (1/L d)
    ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hL.le⟩
  rw [slope,one_div,Real.log_inv,← one_div] at hm
  rw [le_div_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  by_cases hx : b ≤ 1/L d
  · linarith [(le_div_iff₀ hL).mp hx]
  have hp : 0 < 1/L d := by positivity
  have hu' : exp (b-1/L d) ≤ 1.05 :=
    (exp_le_exp.mpr (by linarith [hb.2.1] : b-1/L d ≤ Real.log 1.05)).trans_eq
      (Real.exp_log (by norm_num))
  have hlow : 1/2 + (b-1/L d)*0.24 ≤ h (b-1/L d) := by
    unfold h
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (b-1/L d)]
  have he : 1/L d * L d = 1 := div_mul_cancel₀ _ hL.ne'
  linarith [mul_le_mul_of_nonneg_left hlow hc.hs.1.le,
    mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ b-1/L d)]

theorem Critical.upper (hc : Critical d s b a) : a ≤ 3/L d := by
  have hl := hc.hl
  have hb := hc.hb
  have ha := hc.positive
  have hb' : b ≤ 0.1 := by linarith [hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hu := hc.ha.2.trans ((div_le_iff₀ hc.pos).mpr (by linarith) : 4/L d ≤ 0.1)
  have hd := logisticD_lower (x := b-a) (by linarith [hb.1]) (by linarith)
  have hs := (scale_sandwich hc.hd hl hc.hs).1
  have hx := hc.hx
  unfold slopeX at hx
  have h1 : L d/3 ≤ a⁻¹ := by linarith [mul_le_mul_of_nonneg_left hd hc.hs.1.le]
  have he := inv_anti₀ (by have := hc.pos; positivity : 0 < L d/3) h1
  rwa [inv_inv,inv_div] at he

theorem zoom_window (hc : Critical d s b a) (hv : 0 < v) (hu : v ≤ 0.01/L d) :
    ZoomBox d s b a v := by
  have hp := hc.pos
  have hl := hc.hl
  have hq : Real.sqrt (L d*v) ≤ 0.1 := by
    nlinarith [Real.sq_sqrt (mul_pos hp hv).le,(le_div_iff₀ hp).mp hu]
  have he : L d * zoom d v = 2 * Real.sqrt (L d*v) :=
    mul_div_cancel₀ _ hp.ne'
  have hb := hc.hb.2.1.trans_le (Real.log_le_sub_one_of_pos (by norm_num))
  refine ⟨hc,hv,?_,?_,?_⟩
  · linarith [hu.trans ((div_le_iff₀ hp).mpr (by linarith) : 0.01/L d ≤ 0.01)]
  · apply pos_of_mul_pos_right _ hp.le
    linarith [(div_le_iff₀ hp).mp hc.ha.1]
  · rw [le_div_iff₀ hp]
    linarith [(le_div_iff₀ hp).mp hc.upper]

end
end Transition
