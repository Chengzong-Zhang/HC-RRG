import Transition.BranchFiniteHistory
import Transition.BranchCubeRoot

namespace Transition.BranchFiltration
open Classical MeasureTheory Finset Filter
noncomputable section
set_option maxHeartbeats 1000000

variable {Ω K J : Type} [MeasurableSpace Ω] [Fintype K] [Fintype J]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  {μ : Measure Ω} [IsFiniteMeasure μ]

theorem atom_mul_historyMean (obs : Ω → K) (f : Ω → ℝ) (x : K) :
    (μ (historyAtom obs x)).toReal * historyMean μ obs f x =
      ∫ ω in historyAtom obs x, f ω ∂μ := by
  unfold historyMean
  by_cases hzero : μ (historyAtom obs x) = 0
  · rw [hzero,ENNReal.toReal_zero,zero_mul,Measure.restrict_eq_zero.mpr hzero,integral_zero_measure]
  · exact mul_div_cancel₀ _ (ENNReal.toReal_pos hzero (measure_ne_top _ _)).ne'

theorem history_pair_atom (obs : Ω → K) (next : Ω → J) (x : K) (y : J) :
    historyAtom (fun ω => (obs ω,next ω)) (x,y) = historyAtom obs x ∩ historyAtom next y := by
  ext ω
  simp only [historyAtom,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff,Prod.mk.injEq]

/-- Exact tower formula on a history atom, including null histories. -/
theorem history_tower (obs : Ω → K) (hobs : Measurable obs)
    (next : Ω → J) (hnext : Measurable next) (f : Ω → ℝ) (hf : Integrable f μ) (x : K) :
    (μ (historyAtom obs x)).toReal * historyMean μ obs f x =
      ∑ y, (μ (historyAtom (fun ω => (obs ω,next ω)) (x,y))).toReal *
        historyMean μ (fun ω => (obs ω,next ω)) f (x,y) := by
  simp_rw [atom_mul_historyMean]
  have hx : MeasurableSet (historyAtom obs x) := hobs (measurableSet_singleton x)
  have hsum := partition_integral (μ := μ.restrict (historyAtom obs x)) next hnext f hf.restrict univ
  simp only [coe_univ,Set.preimage_univ,Measure.restrict_univ] at hsum
  rw [hsum]
  refine sum_congr rfl fun y _ => ?_
  rw [history_pair_atom,Measure.restrict_restrict (show MeasurableSet (historyAtom next y) from hnext (measurableSet_singleton y)),Set.inter_comm]

private theorem integrable_finite_observation (obs : Ω → K) (hobs : Measurable obs) (g : K → ℝ) :
    Integrable (g ∘ obs) μ := by
  have he : g ∘ obs = fun ω => ∑ x : K, (historyAtom obs x).indicator (fun _ => g x) ω := by
    funext ω
    simp only [Function.comp_apply,historyAtom,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff]
    rw [sum_ite_eq]
    simp
  rw [he]
  exact integrable_finset_sum _ fun x _ => (integrable_const _).indicator (hobs (measurableSet_singleton x))

theorem integral_finite_observation (obs : Ω → K) (hobs : Measurable obs) (g : K → ℝ) :
    ∫ ω, g (obs ω) ∂μ = ∑ x, (μ (historyAtom obs x)).toReal*g x := by
  have h := partition_integral (μ:=μ) obs hobs (g ∘ obs) (integrable_finite_observation obs hobs g)
    (univ : Finset K)
  simp only [coe_univ,Set.preimage_univ,Measure.restrict_univ,Function.comp_apply] at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  rw [show (∫ ω in historyAtom obs x, g (obs ω) ∂μ) =
      ∫ _ in historyAtom obs x, g x ∂μ by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hobs (measurableSet_singleton x))] with ω hw
    exact congrArg g (show obs ω = x from hw)]
  rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
 

/-- Squared L² change from a finite history to a history plus one
batch of observations, as a sum over their exact joint probabilities. -/
theorem finite_history_increment (obs : Ω → K) (hobs : Measurable obs)
    (next : Ω → J) (hnext : Measurable next) (f : Ω → ℝ) (hf : Integrable f μ) :
    let obs' := fun ω => (obs ω,next ω)
    (∫ ω, (μ[f|MeasurableSpace.comap obs' inferInstance] ω -
        μ[f|MeasurableSpace.comap obs inferInstance] ω)^2 ∂μ) =
      ∑ x, ∑ y, (μ (historyAtom obs' (x,y))).toReal *
        (historyMean μ obs' f (x,y)-historyMean μ obs f x)^2 := by
  intro obs'
  have hp : Measurable obs' := hobs.prodMk hnext
  calc
    _ = ∫ ω, (historyMean μ obs' f (obs' ω)-historyMean μ obs f (obs ω))^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [condExp_of_finite_history obs' hp f hf,condExp_of_finite_history obs hobs f hf]
        with ω hω₁ hω₂
      rw [← hω₁,← hω₂]
    _ = _ := by
      convert integral_finite_observation (μ:=μ) obs' hp
        (fun o => (historyMean μ obs' f o-historyMean μ obs f o.1)^2) using 1
      rw [Fintype.sum_prod_type]

end
end Transition.BranchFiltration

#print axioms Transition.BranchFiltration.finite_history_increment
