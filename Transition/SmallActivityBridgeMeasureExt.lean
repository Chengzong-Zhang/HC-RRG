import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Bounded.Normed
namespace Transition.Table
open MeasureTheory
theorem unit_integral_ext {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : Ω → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      (∫ x, f x ∂μ) = (∫ x, f x ∂ν)) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let C := ‖f‖+1
  have hc : 0 < C := by unfold C;positivity
  have hb (x : Ω) : |f x / C| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_one hc,← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  have hh := h (fun x => f x/C) (f.continuous.div_const _) hb
  rw [integral_div,integral_div] at hh
  exact (div_left_inj' hc.ne').mp hh
end Transition.Table
#print axioms Transition.Table.unit_integral_ext