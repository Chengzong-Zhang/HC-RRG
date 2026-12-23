import Transition.BarrierPoint
import Transition.BarrierProfile
namespace Transition
noncomputable section
open Classical Real Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 1400000
variable {d : ℕ} {s a b u v M : ℝ}

theorem zoom_radius_eq (hl : 0 < L d) (hv : 0 < v) :
    zoom d v = 2 * √(v/L d) := by
  unfold zoom
  rw [sqrt_mul hl.le,sqrt_div hv.le]
  have hs := sqrt_pos_of_pos hl
  field_simp
  nlinarith only [congrArg (fun x => x * √v) (sq_sqrt hl.le),sq_sqrt hl.le]

def nearProfile (d : ℕ) (s b a v y : ℝ) :=
  (layerProfile d s 1 (a+zoom d v*y) (b+v) - layerProfile d s 1 a (b+v)) / height d v

theorem nearProfile_derivative (hl : 0 < L d) (hv : 0 < v) (hx : 0 < a+zoom d v*u) :
    HasDerivAt (nearProfile d s b a v) (-zoomSlope d s b a v u) u := by
  have ht : HasDerivAt (fun y => a+zoom d v*y) (zoom d v) u := by
    simpa using ((hasDerivAt_id' u).const_mul (zoom d v)).const_add a
  have hm := ((layerProfile_x d s (b+v) hx).comp u ht).sub_const (layerProfile d s 1 a (b+v))
  have hh : 0 < height d v := by unfold height; positivity
  have he : slope d s (a+zoom d v*u) (b+v)*zoom d v/height d v =
      -zoomSlope d s b a v u := by
    rw [zoomSlope,mul_neg,neg_neg,div_mul_eq_mul_div,div_eq_div_iff hh.ne' (by positivity)]
    linear_combination slope d s (a+zoom d v*u) (b+v) * zoom_height hl hv
  rw [← he]
  exact hm.div_const _

theorem nearProfile_integrable
    (hx : ∀ y ∈ uIcc (0:ℝ) u, 0 < a+zoom d v*y) :
    IntervalIntegrable (fun y => -zoomSlope d s b a v y) volume 0 u := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  have hh := (slope_x_deriv d s (b+v) (hx y hy)).continuousAt
  have ht : ContinuousAt (fun x => a+zoom d v*x) y := by fun_prop
  have hc : ContinuousAt (fun x => slope d s (a+zoom d v*x) (b+v)) y := hh.comp_of_eq ht rfl
  have hk : ContinuousAt (fun _ : ℝ => 2/(L d*v)) y := continuousAt_const
  exact ((hk.mul hc.neg).neg).continuousWithinAt

theorem nearProfile_integral (hl : 0 < L d) (hv : 0 < v)
    (hx : ∀ y ∈ uIcc (0:ℝ) u, 0 < a+zoom d v*y) :
    nearProfile d s b a v u = ∫ y in (0:ℝ)..u, -zoomSlope d s b a v y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=nearProfile d s b a v) (fun y hy => nearProfile_derivative hl hv (hx y hy))
    (nearProfile_integrable hx)]
  simp [nearProfile]

theorem nearProfile_bound (hl : 0 < L d) (hv : 0 < v)
    (hM : 0 ≤ M) (hu : |u| ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ y : ℝ, |y| ≤ M → 0 < a+zoom d v*y)
    (hs : ∀ y : ℝ, |y| ≤ M → |zoomSlope d s b a v y - (1-y^2)| < ε) :
    |nearProfile d s b a v u - (u^3/3-u)| ≤ ε*M := by
  have hb (y) (hy : y ∈ uIcc (0:ℝ) u) : |y| ≤ M := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    exact abs_le.mpr ⟨(le_inf (neg_nonpos.mpr hM) h₁).trans hy.1,
      hy.2.trans (sup_le hM h₂)⟩
  have hh := fun y hy => hx y (hb y hy)
  have hi : IntervalIntegrable (fun x : ℝ => x^2-1) volume 0 u :=
    (show Continuous (fun x : ℝ => x^2-1) by fun_prop).intervalIntegrable _ _
  have he : (∫ y in (0:ℝ)..u, y^2-1) = u^3/3-u := by
    rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _)
      intervalIntegrable_const,integral_pow,intervalIntegral.integral_const]
    norm_num
  rw [nearProfile_integral hl hv hh,← he,
    ← intervalIntegral.integral_sub (nearProfile_integrable hh) hi,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε) ?_).trans ?_
  · intro y hy
    have hy' : y ∈ uIcc (0:ℝ) u := ⟨hy.1.le,hy.2⟩
    rw [Real.norm_eq_abs,show -zoomSlope d s b a v y-(y^2-1) =
      -(zoomSlope d s b a v y-(1-y^2)) by ring,abs_neg]
    exact (hs y (hb y hy')).le
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left hu hε.le

end
end Transition
#print axioms Transition.nearProfile_integral
#print axioms Transition.nearProfile_bound


