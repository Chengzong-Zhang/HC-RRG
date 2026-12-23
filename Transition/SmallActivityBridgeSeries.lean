import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Transition.Table
open MeasureTheory Filter ENNReal
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000

theorem energy_series {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hp : ∀ i x, 0 ≤ f i x) {D : ℝ}
    (h : ∀ S : Finset ι, (∫ x, ∑ i ∈ S, f i x ∂μ) ≤ D) :
    (∀ᵐ x ∂μ, Summable fun i => f i x) ∧
    Summable (fun i => ∫ x, f i x ∂μ) ∧ (∫ x, ∑' i, f i x ∂μ) ≤ D := by
  have hs (S : Finset ι) : (∑ i ∈ S, ∫ x, f i x ∂μ) ≤ D := by
    rw [← integral_finset_sum S (fun i _ => hf i)]
    exact h S
  have hh : Summable (fun i => ∫ x, f i x ∂μ) :=
    summable_of_sum_le (fun i => integral_nonneg (hp i)) hs
  have ht : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    simp only [Real.norm_of_nonneg (hp _ _)]
    exact hh
  refine ⟨?_,hh,le_of_tendsto (hasSum_integral_of_summable_integral_norm hf ht)
    (Eventually.of_forall hs)⟩
  have hm i : AEMeasurable (fun x => ‖f i x‖ₑ) μ := (hf i).1.enorm
  have hi (i : ι) : ∫⁻ x, ‖f i x‖ₑ ∂μ = ‖∫ x, ‖f i x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hf i).norm,coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun x => abs_nonneg (f i x)))]
    simp only [coe_nnnorm,Real.norm_eq_abs]
  have hfin : ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm,funext hi]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 ht.abs)
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin] with x hx
  have hsum : Summable (fun i => (‖f i x‖₊ : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  exact hsum.of_norm

end Transition.Table
#print axioms Transition.Table.energy_series