import Transition.SmallActivityBridgeTwigs
import Transition.SmallActivityBridgeCommute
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

variable {z w : V} {j : Fin d}
theorem side_other (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (hr : N (N v i) j = v) :
    z ∈ Frond a (N v i) j ↔ ∃ k, k ≠ i ∧ z ∈ Side a v k := by
  have hs := treeShape_of_isAcyclic hN a hT.2
  rw [twigs_iff hs]
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hm
    have h₁ := a.away (N v i) j u
    rw [hr] at h₁ hu
    exact ⟨a.next (N v i) j u,fun he => h₁ (congrArg _ he),m,hu⟩
  rintro ⟨k,hk,m,hm⟩
  have h₁ : N (N (N v i) j) k ≠ N v i := by rw [hr];exact (hN.inj v).ne hk
  obtain ⟨u,rfl⟩ := a.onto (N v i) j k h₁
  exact ⟨m,mem_biUnion.mpr ⟨u,mem_univ _,by rw [hr];exact hm⟩⟩

theorem split_sides (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (hr : N (N v i) j = v) (hz : z ≠ v) (hw : z ≠ N v i) :
    z ∈ Frond a v i ∨ z ∈ Frond a (N v i) j := by
  obtain ⟨p⟩ := hT.1 v z
  have hh := (radius_path hN p.length v z).mpr ⟨p,le_rfl⟩
  rw [(treeShape_of_isAcyclic hN a hT.2).ball,mem_insert] at hh
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp (hh.resolve_left hz)
  by_cases he : k = i
  · subst k
    exact Or.inl ⟨⟨_,hk⟩,hw⟩
  exact Or.inr ((side_other hT hN a hr).mpr ⟨k,he,_,hk⟩)

theorem sides_far (hT : T.IsTree) (hN : TreePorts T N) (a : Forward N)
    (hr : N (N v i) j = v) (hz : z ∈ Frond a (N v i) j) (hw : w ∈ Frond a v i) :
    z ≠ w ∧ ¬ T.Adj z w := by
  obtain ⟨k,hk,hk'⟩ := (side_other hT hN a hr).mp hz
  refine ⟨fun he => Set.disjoint_left.mp
    (side_disjoint (treeShape_of_isAcyclic hN a hT.2) v hk) hk' (he.symm ▸ hw.1),?_⟩
  obtain ⟨m,hm⟩ := hk'
  obtain ⟨n,hn⟩ := hw.1
  obtain ⟨p,hp,_⟩ := (sites_path hN a hT.2 m v k z).mp hm
  obtain ⟨q,hq,_⟩ := (sites_path hN a hT.2 n v i w).mp hn
  obtain ⟨r,hr',he⟩ := TreeLaw.joined hT _ _ hp hq
    (by simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using (hN.inj v).ne hk)
  intro h
  have ha : (Walk.cons h .nil).IsPath := by simp [Walk.cons_isPath_iff,h.ne]
  have hh := (hT.existsUnique_path z w).unique hr' ha
  rw [hh,Walk.length_cons,Walk.length_nil,Walk.length_cons,Walk.length_cons] at he
  omega

theorem frond_out {z : V} (hs : TreeShape a) (hz : z ∈ Frond a v i) :
    z ≠ v ∧ z ≠ N v i := ⟨(frond_far hs hz).1,(frond_far hs hz).2 i⟩

end
end Transition.Table
#print axioms Transition.Table.sides_far
