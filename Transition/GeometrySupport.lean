import Transition.GeometryTaylor
import Transition.GeometryCenter

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def zoom (d : ℕ) (v : ℝ) := 2 * Real.sqrt (L d*v) / L d

variable {d : ℕ} {s b a x y v : ℝ}

theorem zoom_sq (hl : 0 < L d) (hv : 0 < v) : (L d * zoom d v)^2 = 4*(L d*v) := by
  unfold zoom
  rw [mul_div_cancel₀ _ hl.ne', mul_pow,Real.sq_sqrt (mul_pos hl hv).le]
  ring

theorem turn_curvature (hc : Critical d s b a) (hx : 0 < x) (hu : x ≤ 4/L d) :
    (L d*(x-a))^2/64 ≤ slope d s x b := by
  obtain ⟨u,hu',he⟩ := slope_taylor hc.positive
    (by linarith : 0 < a+(x-a)) hc.hz hc.hx
  rw [add_sub_cancel] at he
  let y := a+u*(x-a)
  have hy : 0 < y := by
    rcases hu'.1.eq_or_lt with e|e
    · simpa [y,← e] using hc.positive
    unfold y
    linarith [mul_pos e hx, mul_nonneg (sub_nonneg.mpr hu'.2) hc.positive.le]
  have hy' : y ≤ 4/L d := by
    unfold y
    linarith [mul_le_mul_of_nonneg_left hu hu'.1,
      mul_le_mul_of_nonneg_left hc.ha.2 (sub_nonneg.mpr hu'.2)]
  have hi := inv_anti₀ hy hy'
  rw [inv_div] at hi
  have hL := hc.pos
  have hb : (L d)^2/32 ≤ 1/y^2 - s * logisticDD (b-y) := by
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-y))).2 hc.hs.1.le
    have hs := (scale_sandwich hc.hd hc.hl hc.hs).2.1
    rw [one_div,← inv_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hi 2,hc.hl]
  rw [he,mul_pow]
  change _ ≤ (1/y^2 - s * logisticDD (b-y))*(x-a)^2/2
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (x-a))]

theorem shift_lower (hc : Critical d s b a) (hv : 0 < v) (x : ℝ) :
    slope d s x b - L d*v/2 ≤ slope d s x (b+v) := by
  obtain ⟨u,_,he⟩ := slope_shift d s x b v
  have ht := mul_le_mul_of_nonneg_left (logisticD_bounds (b+u*v-x)).2 hc.hs.1.le
  have hs := (scale_sandwich hc.hd hc.hl hc.hs).2.1
  have hh : -(L d)/2 ≤ 1 - s * logisticD (b+u*v-x) := by linarith
  linarith [mul_le_mul_of_nonneg_left hh hv.le]

theorem turn_support_box (hc : Critical d s b a) (hv : 0 < v)
    (hx : 0 < x) (hu : x ≤ 4/L d)
    (hout : x ≤ a + zoom d v*(-4) ∨ a + zoom d v*4 ≤ x) :
    0 ≤ slope d s x (b+v) := by
  have hp := hc.pos
  have hz : 0 < zoom d v := by unfold zoom; positivity
  have ht : (4*(L d*zoom d v))^2 ≤ (L d*(x-a))^2 := by
    rcases hout with h|h
    · rw [← neg_sq (L d*(x-a))]
      apply pow_le_pow_left₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_left h hp.le]
    · apply pow_le_pow_left₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_left h hp.le]
  rw [mul_pow,zoom_sq hp hv] at ht
  linarith only [ht,turn_curvature hc hx hu,shift_lower hc hv x,mul_pos hp hv]

structure ZoomBox (d : ℕ) (s b a v : ℝ) : Prop extends Critical d s b a where
  hv : 0 < v
  hu : b+v ≤ 0.1
  left : 0 < a + zoom d v*(-4)
  right : a + zoom d v*4 ≤ 4/L d

theorem turn_support (hc : ZoomBox d s b a v) (hx : x ∈ Ioc (0:ℝ) 0.09)
    (hout : x ≤ a + zoom d v*(-4) ∨ a + zoom d v*4 ≤ x) :
    0 ≤ slope d s x (b+v) := by
  rcases le_total x (4/L d) with h|h
  · exact turn_support_box hc.toCritical hc.hv hx.1 h hout
  have hp := hc.pos
  have h0 := turn_support_box hc.toCritical hc.hv (by positivity : 0 < 4/L d) le_rfl
    (Or.inr hc.right)
  exact h0.trans ((slope_right hc.hl (scale_sandwich hc.hd hc.hl hc.hs).1
    (add_pos hc.hb.1 hc.hv).le hc.hu) ⟨le_rfl,h.trans hx.2⟩ ⟨h,hx.2⟩ h)

end
end Transition
