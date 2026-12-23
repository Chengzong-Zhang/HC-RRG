import Transition.SmallActivityBridgeProjection
import Transition.SmallActivityBridgeFamilyOn
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

def fluct (ν : Measure (Record V)) (D : Set V) (v : V) :=
  mark v - proj ν D (mark v)

theorem mark_measurable (v : V) : Measurable (mark v) := by unfold mark; fun_prop

theorem fluct_measurable (ν : Measure (Record V)) (D : Set V) (v : V) :
    Measurable (fluct ν D v) := (mark_measurable v).sub proj_measurable

theorem proj_support [IsFiniteMeasure ν] (hf : Integrable f ν)
    (ha : Stable ν D A) (hs : ∀ᵐ t ∂ν, t ∉ A → f t = 0) :
    ∀ᵐ t ∂ν, t ∉ A → proj ν D f t = 0 := by
  have he : A.indicator f =ᵐ[ν] f := by
    filter_upwards [hs] with t ht
    by_cases h : t ∈ A
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_not_mem h,ht h]
  have h' : proj ν D f =ᵐ[ν] A.indicator (proj ν D f) :=
    (condExp_congr_ae he.symm).trans (condExp_indicator hf ha)
  filter_upwards [h'] with t ht h
  exact ht.trans (Set.indicator_of_not_mem h _)

theorem mark_support (hr : Reversible N ν l) (v : V) :
    ∀ᵐ t ∂ν, t ∉ freeSet N v → mark v t = 0 := by
  filter_upwards [hr.consistent] with t ht h
  change ¬ legal N v t at h
  have hs := ht.support [] v
  change freeIndicator N v t * mark v t = mark v t at hs
  rwa [freeIndicator,if_neg h,zero_mul,eq_comm] at hs

theorem mark_mem [IsFiniteMeasure ν] (hb : ∀ᵐ t ∂ν, Bounded B t) (v : V) :
    MemLp (mark v) 2 ν := by
  apply MemLp.of_bound (mark_measurable v).aestronglyMeasurable B
  filter_upwards [hb] with t ht
  rw [Real.norm_eq_abs]
  exact ht v []


theorem fluct_mem (hf : MemLp (mark v) 2 ν) (D : Set V) :
    MemLp (fluct ν D v) 2 ν := hf.sub (proj_mem hf D)

variable [IsProbabilityMeasure ν]
theorem fluct_mem_slice (hf : MemLp (mark v) 2 ν) (D : Set V)
    (h : 0 < ν (freeSet N v)) : MemLp (fluct ν D v) 2 (slice ν N v) :=
  (MemLp.restrict _ (fluct_mem hf D)).smul_measure (ENNReal.inv_ne_top.mpr h.ne')

variable [Countable V]
theorem fluct_centered (hf : MemLp (mark v) 2 ν)
    (h : Stable ν D (freeSet N v)) (A : Set (Record V))
    (ha : MeasurableSet[(invariantLabels (slice ν N v) D).sets] A) :
    (∫ t in A, fluct ν D v t ∂slice ν N v) = 0 := by
  have hh := Stable.slice_lift ha h
  have hp := proj_setIntegral (hf.integrable one_le_two) hh
  rw [slice,Measure.restrict_smul,integral_smul_measure,Measure.restrict_restrict (show Stable _ _ A from ha).1]
  simp only [fluct,Pi.sub_apply]
  rw [integral_sub ((MemLp.restrict _ hf).integrable one_le_two)
    ((MemLp.restrict _ (proj_mem hf D)).integrable one_le_two),hp,sub_self,smul_zero]

theorem proj_seen (f : Record V → ℝ) (s : Record V → ℕ → Bool) :
    Measurable[revealed (invariantLabels (slice ν N v) D) s] (proj ν D f) := by
  refine Measurable.mono (invariant_measurable proj_measurable ?_) le_sup_left le_rfl
  intro j hj
  exact ae_slice.mpr ((proj_fixed ν D f j hj).mono fun _ h _ => h)

end
end Transition.Table
#print axioms Transition.Table.fluct_centered
#print axioms Transition.Table.proj_support
