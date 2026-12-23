import Transition.GeometrySupport
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

theorem integral_trim {f : ℝ → ℝ} {a b u w : ℝ}
    (hu : a ≤ u) (hw : w ≤ b) (h : u ≤ w)
    (hf : ∀ x ∈ Ioc a b, x ≤ u ∨ w ≤ x → f x = 0) :
    (∫ x in a..b, f x) = ∫ x in u..w, f x := by
  have hab := hu.trans (h.trans hw)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le h]
  let g := (Ioc u w).indicator f
  have he : EqOn f g (Ioc a b) := by
    intro x hx
    by_cases hx' : x ∈ Ioc u w
    · exact (indicator_of_mem hx' f).symm
    rw [show g x = 0 from indicator_of_not_mem hx' f]
    apply hf x hx
    exact or_iff_not_imp_left.mpr fun he => le_of_not_ge fun hw' => hx' ⟨lt_of_not_ge he,hw'⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he]
  unfold g
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hu hw)]

theorem parabola_integral :
    (∫ x in (-4:ℝ)..4, max (1-x^2) 0) = 4/3 := by
  rw [integral_trim (u := -1) (w := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun x _ hx => max_eq_right (by rcases hx with h|h <;> nlinarith))]
  have h : EqOn (fun x : ℝ => max (1-x^2) 0) (fun x : ℝ => 1-x^2) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx
    exact max_eq_left (by nlinarith [hx.1,hx.2])
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
  norm_num

def zoomSlope (d : ℕ) (s b a v y : ℝ) :=
  2/(L d*v) * (-slope d s (a+zoom d v*y) (b+v))

theorem zoom_height {d : ℕ} {v : ℝ} (hl : 0 < L d) (hv : 0 < v) :
    zoom d v * (L d*v) = 2 * height d v := by
  unfold zoom height
  rw [Real.sqrt_mul hl.le,show (1.5:ℝ) = 1/2 + 1 by norm_num,Real.rpow_add hv,
      Real.rpow_one,← Real.sqrt_eq_rpow]
  field_simp
  ring

theorem barrier_integral {d : ℕ} {s b a v : ℝ} (hc : ZoomBox d s b a v) :
    barrier d s (b+v) / height d v =
      ∫ y in (-4:ℝ)..4, max (zoomSlope d s b a v y) 0 := by
  have hp := hc.pos
  have hv := hc.hv
  have hz : 0 < zoom d v := by unfold zoom; positivity
  have hu := hc.right.trans ((div_le_iff₀ hp).mpr (by linarith [hc.hl]) : 4/L d ≤ 0.09)
  let f := fun x : ℝ => max (-slope d s x (b+v)) 0
  have h : barrier d s (b+v) = zoom d v * (∫ y in (-4:ℝ)..4, f (a + zoom d v*y)) := by
    rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_add_mul f]
    exact integral_trim hc.left.le hu (by linarith) fun x hx hout =>
      max_eq_right (neg_nonpos.mpr (turn_support hc hx hout))
  have e (y : ℝ) : max (zoomSlope d s b a v y) 0 = 2/(L d*v) * f (a+zoom d v*y) := by
    unfold f zoomSlope
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/(L d*v)),mul_zero]
  simp_rw [e]
  rw [h,intervalIntegral.integral_const_mul]
  have HH : 0 < height d v := by unfold height; positivity
  rw [div_eq_iff HH.ne',div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linear_combination (∫ y in (-4:ℝ)..4, f (a + zoom d v*y)) * zoom_height hp hv

end
end Transition
