import Transition.SmallActivityBridgeAction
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
variable {e : T ≃g T} {w z : V}

variable [Countable V] [IsProbabilityMeasure ν]
namespace SymmetricLaw
variable (h : SymmetricLaw T ν)
include h
theorem transfer (e : T ≃g T) {P : Record V → Prop} (hp : ∀ᵐ t ∂ν, P t) :
    ∀ᵐ t ∂ν, P (act e t) :=
  ae_of_ae_map (h e).measurable.aemeasurable (by rw [(h e).map_eq];exact hp)

theorem stable_act (e : T ≃g T) (ha : Stable ν Set.univ A) :
    Stable ν Set.univ (act e ⁻¹' A) := by
  refine ⟨(h e).measurable ha.1,fun z _ => ?_⟩
  filter_upwards [h.transfer e (ha.2 (e z) (Set.mem_univ _))] with t ht
  simpa only [Set.mem_preimage,act_shift] using ht

theorem set_act (e : T ≃g T) (ha : MeasurableSet A) (hf : Measurable f) :
    (∫ t in A, f (act e t) ∂ν) = ∫ t in act e.symm ⁻¹' A, f t ∂ν := by
  have he := setIntegral_map (μ:=ν) ((act_measurable e.symm) ha)
    hf.aestronglyMeasurable (act_measurable e).aemeasurable
  rw [(h e).map_eq,show act e ⁻¹' (act e.symm ⁻¹' A) = A by ext t;simp [act_inverse]] at he
  exact he.symm

theorem project_act (e : T ≃g T) (v : V)
    (hf : MemLp (mark v) 2 ν) (hg : MemLp (mark (e v)) 2 ν) :
    ∀ᵐ t ∂ν, proj ν Set.univ (mark (e v)) (act e t) = proj ν Set.univ (mark v) t := by
  let F := proj ν Set.univ (mark (e v))
  have hi : FixedOn ν Set.univ (F ∘ act e) := by
    intro z _
    filter_upwards [h.transfer e (proj_fixed ν Set.univ (mark (e v)) (e z) (Set.mem_univ _))]
      with t ht
    simp only [Function.comp_apply,act_shift]
    exact ht
  have hm : Measurable F := proj_measurable
  have hh : MemLp (F ∘ act e) 2 ν := (proj_mem hg _).comp_measurePreserving (h e)
  apply ae_eq_condExp_of_forall_setIntegral_eq (g:=F ∘ act e) invariant_sub
    (hf.integrable one_le_two) (fun _ _ _ => (hh.integrable one_le_two).integrableOn) _
    (invariant_measurable (hm.comp (act_measurable e)) hi).stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  have hS' : Stable ν Set.univ S := hS
  rw [show F ∘ act e = (fun t => F (act e t)) from rfl,h.set_act e hS'.1 hm,
    proj_setIntegral (hg.integrable one_le_two) (h.stable_act e.symm hS'),
    ← h.set_act e hS'.1 (mark_measurable _)]
  simp only [act_mark]
end SymmetricLaw
end
end Transition.Table
#print axioms Transition.Table.SymmetricLaw.project_act
