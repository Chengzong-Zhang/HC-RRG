import Transition.BarrierIntegral
import Transition.GeometryZoom

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

theorem zoom_algebra {l v s x y z c e : ℝ} (hl : 0 < l) (hv : 0 < v)
    (hz : (l*z)^2 = 4 * (l*v)) :
    2/(l*v) * (-((1/x^2-s*c)*(z*y)^2/2 + v*(1-s*e))) =
    2 * (s/l*e - 1/l) - 4*y^2*(1/(l*x)^2 - s/l*(1/l)*c) := by
  have h : z^2 = 4*v/l := by
    rw [mul_pow] at hz
    rw [eq_div_iff hl.ne']
    apply mul_left_cancel₀ hl.ne'
    linarith only [hz]
  rw [mul_pow z,h,mul_pow l,one_div (l^2*x^2),mul_inv_rev,one_div (x^2)]
  generalize (x^2)⁻¹ = q
  field_simp [hl.ne',hv.ne']
  <;> ring

def expanded (d : ℕ) (s b a v y r t : ℝ) :=
  2 * (s/L d * logisticD (b+t*v-(a+zoom d v*y)) - 1/L d) -
  4*y^2*(1/(L d*(a+r*(zoom d v*y)))^2 - s/L d*(1/L d)*logisticDD (b-(a+r*(zoom d v*y))))

theorem zoom_expand {d : ℕ} {s b a v y : ℝ} (hc : ZoomBox d s b a v)
    (hy : y ∈ Icc (-4:ℝ) 4) :
    ∃ r t, r ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧
      zoomSlope d s b a v y = expanded d s b a v y r t := by
  obtain ⟨r,hr,he⟩ := slope_taylor hc.positive (zoom_point hc hy).1 hc.hz hc.hx
  obtain ⟨t,ht,he'⟩ := slope_shift d s (a+zoom d v*y) b v
  refine ⟨r,t,hr,ht,?_⟩
  unfold zoomSlope expanded
  rw [he',he]
  exact zoom_algebra hc.pos hc.hv (zoom_sq hc.pos hc.hv)

theorem zoom_bound {d : ℕ} {s b a v y : ℝ} (hc : ZoomBox d s b a v)
    (hy : y ∈ Icc (-4:ℝ) 4) :
    ‖max (zoomSlope d s b a v y) 0‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  apply max_le _ zero_le_one
  have hp := mul_pos hc.pos hc.hv
  have hs := scale_sandwich hc.hd hc.hl hc.hs
  have ht := turn_nonneg hc.hl hs.1 hs.2.1 hc.hb (zoom_point hc hy)
  unfold zoomSlope
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith [shift_lower hc.toCritical hc.hv (a+zoom d v*y)]

end
end Transition
