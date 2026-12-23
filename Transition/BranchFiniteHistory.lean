import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Transition.BranchFiltration
open Classical MeasureTheory Finset Filter
noncomputable section
set_option maxHeartbeats 800000

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  {μ : Measure Ω} [IsFiniteMeasure μ]

def historyAtom (obs : Ω → K) (x : K) : Set Ω := obs ⁻¹' {x}

def historyMean (μ : Measure Ω) (obs : Ω → K) (f : Ω → ℝ) (x : K) : ℝ :=
  (∫ ω in historyAtom obs x, f ω ∂μ)/(μ (historyAtom obs x)).toReal

private theorem partition_indicator (obs : Ω → K) (f : Ω → ℝ) (T : Finset K) :
    (obs ⁻¹' (T : Set K)).indicator f =
      fun ω => ∑ x ∈ T, (historyAtom obs x).indicator f ω := by
  funext ω
  classical
  have he (x : K) : (historyAtom obs x).indicator f ω = if obs ω = x then f ω else 0 := by
    simp only [historyAtom,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff]
  simp_rw [he]
  rw [sum_ite_eq,Set.indicator_apply,Set.mem_preimage,Finset.mem_coe]
  split_ifs <;> rfl

theorem partition_integral (obs : Ω → K) (hobs : Measurable obs)
    (f : Ω → ℝ) (hf : Integrable f μ) (T : Finset K) :
    (∫ ω in obs ⁻¹' (T : Set K), f ω ∂μ) =
      ∑ x ∈ T, ∫ ω in historyAtom obs x, f ω ∂μ := by
  have hT : MeasurableSet (obs ⁻¹' (T : Set K)) := hobs T.measurableSet
  rw [← integral_indicator hT,partition_indicator]
  rw [integral_finset_sum T (f:=fun x => (historyAtom obs x).indicator f) (fun x _ => hf.indicator (hobs (measurableSet_singleton x)))]
  exact sum_congr rfl fun x _ => integral_indicator (hobs (measurableSet_singleton x))

/-- The conditional expectation on a finite observation is its mean on
each nonnull atom. Null atoms require no positivity assertion. -/
theorem condExp_of_finite_history (obs : Ω → K) (hobs : Measurable obs)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (fun ω => historyMean μ obs f (obs ω)) =ᵐ[μ] μ[f|MeasurableSpace.comap obs inferInstance] := by
  let g (ω : Ω) := historyMean μ obs f (obs ω)
  have hg : StronglyMeasurable[MeasurableSpace.comap obs inferInstance] g :=
    ((measurable_of_finite (historyMean μ obs f)).comp (show Measurable[MeasurableSpace.comap obs inferInstance] obs from fun _ ht => ⟨_,ht,rfl⟩)).stronglyMeasurable
  have hg_int : Integrable g μ := by
    have he : g = fun ω => ∑ x : K,
        (historyAtom obs x).indicator (fun _ => historyMean μ obs f x) ω := by
      funext ω
      simp only [historyAtom,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff]
      rw [sum_ite_eq]
      simp [g]
    rw [he]
    exact integrable_finset_sum _ fun x _ => (integrable_const _).indicator (hobs (measurableSet_singleton x))
  refine ae_eq_condExp_of_forall_setIntegral_eq hobs.comap_le hf
    (fun _ _ _ => hg_int.integrableOn) ?_ hg.aestronglyMeasurable
  intro s hs _
  obtain ⟨T,hT,rfl⟩ := hs
  let U := (univ : Finset K).filter fun x => x ∈ T
  have hU : (U : Set K) = T := by ext x; simp [U]
  rw [← hU,partition_integral obs hobs g hg_int,partition_integral obs hobs f hf]
  refine sum_congr rfl fun x _ => ?_
  have hx : MeasurableSet (historyAtom obs x) := hobs (measurableSet_singleton x)
  have hge : (∫ ω in historyAtom obs x, g ω ∂μ) =
      ∫ _ in historyAtom obs x, historyMean μ obs f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hx] with ω hw
    have he : obs ω = x := hw
    simp only [g,he]
  rw [hge,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
  change (μ (historyAtom obs x)).toReal * historyMean μ obs f x = _
  unfold historyMean
  by_cases hzero : μ (historyAtom obs x) = 0
  · rw [hzero,ENNReal.toReal_zero,zero_mul,Measure.restrict_eq_zero.mpr hzero,integral_zero_measure]
  · exact mul_div_cancel₀ _
      (ENNReal.toReal_pos hzero (measure_ne_top _ _)).ne'

end
end Transition.BranchFiltration

#print axioms Transition.BranchFiltration.condExp_of_finite_history
