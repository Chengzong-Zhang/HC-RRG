import Transition.BarrierBox

namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b a v w x : ℝ}

theorem barrier_small (hc : Critical d s b a) (hv : 0 < v) (hu : v ≤ 0.005/L d)
    (hw : 0 < w) (ht : w ≤ v) :
    barrier d s (b+v+w) + 3*w*(v+w) ≤
      barrier d s (b+v) + 560*(w/v)*barrier d s (b+v) := by
  have hp := hc.pos
  have hz : 0 < zoom d v := by unfold zoom; positivity
  have hq : v+w ≤ 0.01/L d := by
    rw [le_div_iff₀ hp]
    linarith [(le_div_iff₀ hp).mp hu,mul_le_mul_of_nonneg_right ht hp.le]
  have he := barrier_local_cost (zoom_window hc (add_pos hv hw) hq) hw
  have hh := barrier_lower (zoom_window hc hv (by linarith))
  have hz' : zoom d (v+w) ≤ 2*zoom d v := by
    have hz' : Real.sqrt (L d*(v+w)) ≤ 2*Real.sqrt (L d*v) := by
      nlinarith [Real.sq_sqrt (mul_pos hp (add_pos hv hw)).le,
        Real.sq_sqrt (mul_pos hp hv).le,mul_le_mul_of_nonneg_left ht hp.le,
        mul_pos hp hv,Real.sqrt_nonneg (L d*v)]
    unfold zoom
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hv' : v ≤ L d * zoom d v := by
    unfold zoom
    rw [mul_div_cancel₀ _ hp.ne']
    have h : L d*v ≤ 0.005 := by linarith [(le_div_iff₀ hp).mp hu]
    have h1 : v ≤ L d*v := le_mul_of_one_le_left hv.le (by linarith [hc.hl])
    have h2 : (L d*v)^2 ≤ L d*v := by nlinarith [mul_pos hp hv]
    nlinarith [Real.sq_sqrt (mul_pos hp hv).le,Real.sqrt_nonneg (L d*v),pow_le_pow_left₀ hv.le h1 2]
  have hu' : barrier d s (b+v+w) + 3*w*(v+w) ≤
      barrier d s (b+v) + 14*zoom d v*(L d*w) := by
    linarith only [he,mul_le_mul_of_nonneg_right hz' (mul_pos hp hw).le,
      mul_le_mul_of_nonneg_left ht hw.le,mul_le_mul_of_nonneg_left hv' hw.le]
  refine hu'.trans (add_le_add le_rfl ?_)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hv]
  linarith only [congrArg (· * w) (zoom_height hp hv),mul_le_mul_of_nonneg_left hh hw.le]

theorem barrier_floor (hc : Critical d s b a) (hv : 0.005/L d ≤ v)
    (hu : b+v ≤ 0.1) : 0.00001 ≤ L d * barrier d s (b+v) := by
  have hp := hc.pos
  have hv' : 0 < 0.005/L d := by positivity
  have hh := barrier_lower (zoom_window hc hv'
    (div_le_div_of_nonneg_right (by norm_num) hp.le))
  have he := barrier_mono hc.hl (scale_sandwich hc.hd hc.hl hc.hs).1
    (add_pos hc.hb.1 hv').le (by linarith : b + 0.005/L d ≤ b+v) hu
  have hz := zoom_height hp hv'
  rw [mul_div_cancel₀ _ hp.ne'] at hz
  have hd : L d*zoom d (0.005/L d) = 2 * Real.sqrt 0.005 := by
    unfold zoom
    rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  have hq : 0.07 ≤ Real.sqrt 0.005 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤0.005),Real.sqrt_nonneg 0.005]
  linarith only [mul_le_mul_of_nonneg_left (hh.trans he) hp.le,
    congrArg (L d * ·) hz,hd,hq]

theorem barrier_large (hc : Critical d s b a) (hv : 0.005/L d ≤ v)
    (hu : b+v ≤ 0.1) (hw : 0 < w) (ht : w ≤ 1) :
    barrier d s (b+v+w) + 3*w*(v+w) ≤
      barrier d s (b+v) + 200000*((L d)^2*w)*barrier d s (b+v) := by
  have hp := hc.pos
  have he := barrier_floor hc hv hu
  have hh : 3*(v+w) ≤ L d := by linarith [hc.hl,hc.hb.1]
  linarith only [barrier_cost hc hw (b+v),mul_le_mul_of_nonneg_left hh hw.le,
    mul_le_mul_of_nonneg_left he (mul_pos hp hw).le]

end
end Transition
