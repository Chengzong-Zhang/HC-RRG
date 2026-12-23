import Transition.BarrierLaw

namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b a v w x : ℝ}

def density (d : ℕ) (s b x : ℝ) := max (-slope d s x b) 0

theorem density_measurable (d : ℕ) (s b : ℝ) : Measurable (density d s b) := by
  unfold density slope h
  fun_prop

theorem density_integrable (d : ℕ) (s b : ℝ) :
    IntervalIntegrable (density d s b) volume 0 0.09 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 0.09)]
  have h : IntegrableOn (fun _ : ℝ => 1+|L d|+|b|+|s|) (Ioc 0 0.09) := by
    exact integrableOn_const.mpr (Or.inr (by simp))
  apply h.mono' (density_measurable d s b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ density d s b x from le_max_right _ _)]
  unfold density slope
  have ht : s * Transition.h (b-x) ≤ |s| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (h_bounds _).1.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (h_bounds _).2.le)
  apply max_le
  · linarith [Real.log_le_sub_one_of_pos hx.1,hx.2,neg_le_abs (L d),neg_le_abs b]
  · positivity

theorem slope_upper_shift (hl : 100000000 ≤ L d) (hs : 1.99*L d ≤ s)
    (hb : 0 ≤ b) (hw : 0 < w) (hu : b+w ≤ 0.1) (hx : x ∈ Ioc (0:ℝ) 0.09) :
    slope d s x (b+w) ≤ slope d s x b - L d*w/3 := by
  obtain ⟨t,ht,he⟩ := slope_shift d s x b w
  have ht' : 0.2 ≤ logisticD (b+t*w-x) := by
    apply logisticD_lower
    · linarith [mul_nonneg ht.1 hw.le,hx.2]
    · linarith [mul_le_of_le_one_left hw.le ht.2,hx.1]
  have hh : 1 - s*logisticD (b+t*w-x) ≤ -(L d)/3 := by
    linarith [mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ s)]
  linarith [mul_le_mul_of_nonneg_left hh hw.le]

theorem barrier_mono (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : 0 ≤ b) (hbw : b ≤ w) (hw : w ≤ 0.1) : barrier d s b ≤ barrier d s w := by
  rcases hbw.eq_or_lt with h|h
  · exact le_of_eq (by rw [h])
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 0.09)
    (density_integrable d s b) (density_integrable d s w)
  intro x hx
  apply max_le_max _ le_rfl
  have he := slope_upper_shift hl hs hb (sub_pos.mpr h) (by linarith) ⟨hx.1,hx.2.le⟩
  rw [add_sub_cancel] at he
  linarith [mul_pos (by linarith : 0 < L d) (sub_pos.mpr h)]

theorem density_cost (hc : Critical d s b a) (hw : 0 < w) (v x : ℝ) :
    density d s (v+w) x ≤ density d s v x + L d*w/2 := by
  obtain ⟨u,_,he⟩ := slope_shift d s x v w
  have ht := mul_le_mul_of_nonneg_left (logisticD_bounds (v+u*w-x)).2 hc.hs.1.le
  have hs := (scale_sandwich hc.hd hc.hl hc.hs).2.1
  have hh : -(L d)/2 ≤ 1 - s * logisticD (v+u*w-x) := by linarith
  unfold density
  apply max_le
  · linarith [mul_le_mul_of_nonneg_left hh hw.le,le_max_left (-slope d s x v) 0]
  · exact add_nonneg (le_max_right _ _) (by have := hc.pos; positivity)

theorem barrier_cost (hc : Critical d s b a) (hw : 0 < w) (v : ℝ) :
    barrier d s (v+w) ≤ barrier d s v + L d*w := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 0.09)
    (density_integrable d s (v+w)) ((density_integrable d s v).add intervalIntegrable_const)
    (fun x _ => density_cost hc hw v x)
  rw [intervalIntegral.integral_add (density_integrable d s v) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h
  change (∫ x in (0:ℝ)..0.09, density d s (v+w) x) ≤
    (∫ x in (0:ℝ)..0.09, density d s v x) + L d*w
  linarith [mul_pos hc.pos hw]

end
end Transition
