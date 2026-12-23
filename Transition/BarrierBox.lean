import Transition.BarrierShift
import Transition.GeometryWindow
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b a v w x : ℝ}

theorem density_subbox (d : ℕ) (s b : ℝ) {u z : ℝ}
    (hu : 0 ≤ u) (h : u ≤ z) (hz : z ≤ 0.09) :
    IntervalIntegrable (density d s b) volume u z ∧
    (∫ x in u..z, density d s b x) ≤ barrier d s b := by
  have hi := density_integrable d s b
  constructor
  · apply hi.mono_set
    rw [uIcc_of_le h,uIcc_of_le (by norm_num : (0:ℝ)≤0.09)]
    exact Icc_subset_Icc hu hz
  · exact intervalIntegral.integral_mono_interval hu h hz
      (Eventually.of_forall fun _ => le_max_right _ _) hi

theorem turn_upper (hc : Critical d s b a) (hx : a ≤ x) :
    slope d s x b ≤ (L d*(x-a))^2 := by
  obtain ⟨u,hu,he⟩ := slope_taylor hc.positive
    (by linarith [hc.positive] : 0 < a+(x-a)) hc.hz hc.hx
  rw [add_sub_cancel] at he
  let y := a+u*(x-a)
  have hy : a ≤ y := le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr hx))
  have hL := hc.pos
  have hi := inv_anti₀ (by positivity : 0 < 1/L d) (hc.ha.1.trans hy)
  rw [inv_div,div_one] at hi
  have hb : 1/y^2 - s * logisticDD (b-y) ≤ 2*(L d)^2 := by
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-y))).1 hc.hs.1.le
    have hs := (scale_sandwich hc.hd hc.hl hc.hs).2.1
    rw [one_div,← inv_pow]
    have hp := hc.positive.trans_le hy
    nlinarith [pow_le_pow_left₀ (by positivity) hi 2,hc.hl]
  rw [he,mul_pow]
  change (1/y^2 - s * logisticDD (b-y))*(x-a)^2/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (x-a))]

theorem barrier_lower (hc : ZoomBox d s b a v) :
    height d v / 20 ≤ barrier d s (b+v) := by
  have hp := hc.pos
  have hv := hc.hv
  have hz : 0 < zoom d v := by unfold zoom; positivity
  have h1 : a ≤ a+zoom d v/10 := by linarith
  have h2 : a+zoom d v/10 ≤ 0.09 := by
    linarith [hc.right.trans ((div_le_iff₀ hp).mpr (by linarith [hc.hl]) : 4/L d ≤ 0.09)]
  obtain ⟨hi,he⟩ := density_subbox d s (b+v) hc.positive.le h1 h2
  have hm : ∀ x ∈ Icc a (a+zoom d v/10), L d*v/4 ≤ density d s (b+v) x := by
    intro x hx
    apply le_max_of_le_left
    have h3 := slope_upper_shift hc.hl (scale_sandwich hc.hd hc.hl hc.hs).1 hc.hb.1.le
      hc.hv hc.hu ⟨hc.positive.trans_le hx.1,hx.2.trans h2⟩
    have hu : L d*(x-a) ≤ L d*zoom d v/10 := by
      linarith [mul_le_mul_of_nonneg_left hx.2 hp.le]
    have hw := pow_le_pow_left₀ (mul_nonneg hp.le (sub_nonneg.mpr hx.1)) hu 2
    rw [div_pow,zoom_sq hp hv] at hw
    linarith [turn_upper hc.toCritical hx.1,mul_pos hp hv]
  have ht := intervalIntegral.integral_mono_on h1 intervalIntegrable_const hi hm
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  linarith only [ht,he,zoom_height hp hv]

theorem barrier_local_cost (hc : ZoomBox d s b a (v+w)) (hw : 0 < w) :
    barrier d s (b+v+w) ≤ barrier d s (b+v) + 4*zoom d (v+w)*(L d*w) := by
  have hp := hc.pos
  have hv := hc.hv
  have hz : 0 < zoom d (v+w) := by unfold zoom; positivity
  have hu := hc.right.trans ((div_le_iff₀ hp).mpr (by linarith [hc.hl]) : 4/L d ≤ 0.09)
  have hl := hc.left.le
  have hm : a+zoom d (v+w)*(-4) ≤ a+zoom d (v+w)*4 := by linarith
  obtain ⟨hi,he⟩ := density_subbox d s (b+v) hl hm hu
  have ht := (density_subbox d s (b+v+w) hl hm hu).1
  have hh := intervalIntegral.integral_mono_on hm ht (hi.add intervalIntegrable_const)
    (fun x _ => density_cost hc.toCritical hw (b+v) x)
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul] at hh
  have h : barrier d s (b+v+w) = ∫ x in a+zoom d (v+w)*(-4)..a+zoom d (v+w)*4,
      density d s (b+v+w) x := by
    rw [add_assoc b v w]
    exact integral_trim hl hu hm fun x hx hout =>
      max_eq_right (neg_nonpos.mpr (turn_support hc hx hout))
  rw [h]
  linarith only [hh,he]

end
end Transition
