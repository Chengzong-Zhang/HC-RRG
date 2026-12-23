import Transition.SmallActivityBridgeCoefficients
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


def act (e : T ≃g T) (t : Record V) : Record V :=
  (fun i L => t.1 (e.symm i) (L.map e.symm),fun i L => t.2 (e.symm i) (L.map e.symm))

theorem act_measurable (e : T ≃g T) : Measurable (act e) := by
  unfold act
  fun_prop

theorem act_inverse (e : T ≃g T) (t : Record V) : act e.symm (act e t) = t := by
  have he : (⇑e.symm ∘ ⇑e) = id := funext fun _ => e.symm_apply_apply _
  apply Prod.ext <;> funext i L <;> simp [act,List.map_map,he]

theorem act_shift (e : T ≃g T) (t : Record V) (i : V) :
    act e (shift i t) = shift (e i) (act e t) := by
  apply Prod.ext <;> funext j L <;> simp [act,shift]

theorem act_mark (e : T ≃g T) (t : Record V) (i : V) :
    mark (e i) (act e t) = mark i t := by simp [act,mark]

theorem act_free (hN : TreePorts T N) (e : T ≃g T) (t : Record V) (i : V) :
    freeIndicator N (e i) (act e t) = freeIndicator N i t := by
  have he : legal N (e i) (act e t) ↔ legal N i t := by
    simp only [legal,act,List.map_nil,e.symm_apply_apply]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · intro h j
      obtain ⟨k,hk⟩ := hN.complete (e i) _ (e.map_rel_iff.mpr (hN.adj i j))
      simpa only [hk,e.symm_apply_apply] using h k
    intro h j
    obtain ⟨k,hk⟩ := hN.complete _ _ (e.symm.map_rel_iff.mpr (hN.adj (e i) j))
    rw [e.symm_apply_apply] at hk
    rw [← hk];exact h k
  simp only [freeIndicator,he]

theorem act_remote (hN : TreePorts T N) (e : T ≃g T) (t : Record V) (v z : V) :
    remoteCost T N (e v) l (e z) (act e t) = remoteCost T N v l z t := by
  simp only [remoteCost,e.injective.ne_iff,e.map_rel_iff,changeCost,act_free hN]
  simp [act]

def SymmetricLaw (T : SimpleGraph V) (ν : Measure (Record V)) :=
  ∀ e : T ≃g T, MeasurePreserving (act e) ν ν

variable [Countable V] [IsProbabilityMeasure ν]

theorem SymmetricLaw.integral (h : SymmetricLaw T ν) (e : T ≃g T)
    (hf : Measurable f) : (∫ t, f (act e t) ∂ν) = ∫ t, f t ∂ν := by
  rw [← integral_map (h e).measurable.aemeasurable hf.aestronglyMeasurable,(h e).map_eq]

theorem SymmetricLaw.toll (h : SymmetricLaw T ν) (hN : TreePorts T N) (e : T ≃g T) (v z : V) :
    toll T N ν l (e v) (e z) = toll T N ν l v z := by
  unfold Table.toll
  have hm : Measurable (remoteCost T N (e v) l (e z)) := by
    unfold remoteCost
    by_cases he : e v ≠ e z ∧ ¬ T.Adj (e v) (e z)
    · simp only [if_pos he]
      exact (measurable_const.mul (free_continuous N _).measurable).mul
        ((free_continuous N _).measurable.mul (by fun_prop))
    simp only [if_neg he];exact measurable_const
  rw [← h.integral e hm]
  simp only [act_remote hN]

theorem SymmetricLaw.square (h : SymmetricLaw T ν) (e : T ≃g T) (v : V) :
    (∫ t, (mark (e v) t)^2 ∂ν) = ∫ t, (mark v t)^2 ∂ν := by
  rw [← h.integral e ((mark_measurable (e v)).pow_const 2)]
  simp only [act_mark]
end
end Transition.Table
#print axioms Transition.Table.SymmetricLaw.toll
