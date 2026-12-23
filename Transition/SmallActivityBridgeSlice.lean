import Transition.SmallActivityBridgeDensity
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open scoped ENNReal
variable [Countable V]

theorem MeasureDB.restrict (h : MeasureDB N o ν l) {A : Set (Record V)} (ha : MeasurableSet A)
    (he : ∀ᵐ t ∂ν, shift o t ∈ A ↔ t ∈ A) : MeasureDB N o (ν.restrict A) l := by
  have hs : shift o ⁻¹' A =ᵐ[ν] A := he.mono fun _ h => propext h
  unfold MeasureDB at h ⊢
  rw [Measure.restrict_comm (occupied_measurable o),h,Measure.restrict_smul,
    Measure.restrict_map (shift_continuous o).measurable ha,
    Measure.restrict_congr_set (ae_restrict_of_ae hs),Measure.restrict_comm (free_measurable N o)]

theorem MeasureDB.smul (h : MeasureDB N o ν l) (c : ℝ≥0∞) :
    MeasureDB N o (c • ν) l := by
  unfold MeasureDB at h ⊢
  rw [Measure.restrict_smul,Measure.restrict_smul,h,Measure.map_smul,smul_comm]

def slice (ν : Measure (Record V)) (N : V → Fin d → V) (o : V) :=
  (ν (freeSet N o))⁻¹ • ν.restrict (freeSet N o)

theorem Mixing.slice_prob [IsProbabilityMeasure ν] (h : Mixing T N a ν l p q) (o : V) :
    IsProbabilityMeasure (slice ν N o) := by
  constructor
  rw [slice,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    smul_eq_mul,ENNReal.inv_mul_cancel (h.free_probability o).ne' (measure_ne_top _ _)]

theorem ae_slice [IsFiniteMeasure ν] {P : Record V → Prop} :
    (∀ᵐ t ∂slice ν N o, P t) ↔ ∀ᵐ t ∂ν, t ∈ freeSet N o → P t := by
  rw [slice,Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)),
    ae_restrict_iff' (free_measurable N o)]

theorem real_slice (ν : Measure (Record V)) (N : V → Fin d → V) (v : V) (A : Set (Record V)) :
    (slice ν N v).real A = ν.real (A ∩ freeSet N v) / ν.real (freeSet N v) := by
  rw [slice,measureReal_def,Measure.smul_apply,Measure.restrict_apply' (free_measurable N v),
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,measureReal_def,measureReal_def,div_eq_mul_inv,
    mul_comm]

theorem Stable.slice_lift [IsFiniteMeasure ν] {D : Set V} {A : Set (Record V)}
    (ha : Stable (slice ν N o) D A) (hs : Stable ν D (freeSet N o)) :
    Stable ν D (A ∩ freeSet N o) := by
  refine ⟨ha.1.inter hs.1,fun j hj => ?_⟩
  filter_upwards [ae_slice.mp (ha.2 j hj),hs.2 j hj] with t ht he
  exact ⟨fun h => ⟨(ht (he.mp h.2)).mp h.1,he.mp h.2⟩,
    fun h => ⟨(ht h.2).mpr h.1,he.mpr h.2⟩⟩

theorem stable_free (hr : Reversible N ν l) {D : Set V}
    (hf : ∀ z ∈ D, z ≠ o ∧ ∀ i, z ≠ N o i) : Stable ν D (freeSet N o) := by
  refine ⟨free_measurable _ _,fun z hz => ?_⟩
  filter_upwards [hr.consistent] with t ht
  have hh (i) (he : z ≠ i) : (shift z t).1 i [] = t.1 i [] := ht.fixed [] z i he
  simp only [freeSet,Set.mem_setOf_eq,legal,hh o (hf z hz).1,hh _ ((hf z hz).2 _)]
end
end Transition.Table
#print axioms Transition.Table.MeasureDB.restrict
#print axioms Transition.Table.Stable.slice_lift