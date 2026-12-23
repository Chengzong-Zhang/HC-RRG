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

theorem side_aut (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (e : T ≃g T) {j : Fin d} (hi : N (e v) j = e (N v i)) (hz : z ∈ Frond a v i) :
    e z ∈ Frond a (e v) j := by
  have hn : z ≠ N v i := hz.2
  refine ⟨?_,fun he => hn (e.injective ((show e z = N (e v) j from he).trans hi))⟩
  obtain ⟨m,hm⟩ := hz.1
  obtain ⟨u,hu,_⟩ := (sites_path hN a hT.2 m v i z).mp hm
  let p := u.map e.toHom
  refine ⟨p.length+1,(sites_path hN a hT.2 _ _ _ _).mpr ?_⟩
  have hh : ∀ w, w = e (N v i) → ∀ h : T.Adj (e v) w,
      ∃ r : T.Walk w (e z), (Walk.cons h r).IsPath ∧ r.length < p.length+1 := by
    rintro _ rfl h
    exact ⟨p,Walk.map_isPath_of_injective (f:=e.toHom) e.injective hu,by omega⟩
  exact hh _ hi _

theorem side_aut_iff (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (e : T ≃g T) {j : Fin d} (hi : N (e v) j = e (N v i)) :
    e z ∈ Frond a (e v) j ↔ z ∈ Frond a v i := by
  refine ⟨fun hz => ?_,side_aut hT hN a e hi⟩
  have ht := side_aut (v:=e v) (j:=i) hT hN a e.symm (by simp [hi]) hz
  simpa using ht

variable [Countable V] [IsProbabilityMeasure ν]
namespace SymmetricLaw
variable (h : SymmetricLaw T ν)
include h

theorem summable (hN : TreePorts T N) (e : T ≃g T)
    (ht : Summable (Table.toll T N ν l v)) : Summable (Table.toll T N ν l (e v)) := by
  apply (e.toEquiv.summable_iff).mp
  exact ht.congr fun z => (h.toll hN e v z).symm

theorem bill_eq (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (e : T ≃g T) {j : Fin d} (hi : N (e v) j = e (N v i)) :
    bill T a ν l (e v) j = bill T a ν l v i := by
  unfold bill
  rw [_root_.tsum_subtype,_root_.tsum_subtype,← e.toEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show e.toEquiv z = e z from rfl]
  by_cases hz : z ∈ Frond a v i
  · rw [Set.indicator_of_mem ((side_aut_iff hT hN a e hi).mpr hz),Set.indicator_of_mem hz]
    exact h.toll hN e _ _
  rw [Set.indicator_of_not_mem (mt (side_aut_iff hT hN a e hi).mp hz),Set.indicator_of_not_mem hz]
end SymmetricLaw
end
end Transition.Table
#print axioms Transition.Table.SymmetricLaw.bill_eq
