import Transition.SmallActivityBridgeLawOn
import Transition.SmallActivityBridgeBelow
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
namespace Heap
variable [Countable V] [IsProbabilityMeasure ν]
variable (H : Heap a v i) (hs : TreeShape a) (h : Mixing T N a ν l p q)

include h in
theorem family : Family (d-1) l q (slice ν N v) (invariantLabels (slice ν N v) (Frond a v i))
    (listedSpin (H.embedding hs)) (fun n => shift (H.embedding hs n)) (descendant H.pos) := by
  have hr := OnBranch.top h.rev hs v i
  refine ⟨H.law hs h,descendant_split H.pos,descendant_child H.pos,descendant_nested H.pos,?_,?_⟩
  · intro j S hS hi hp
    have hh := (H.below j).law_on hs h (H.branch_restrict hs hr j S hS hi hp)
    rw [H.spin_embed hs j] at hh
    simp_rw [H.below_embed hs j] at hh
    exact hh
  intro j S hS hi hp k D hD hd hf
  have hr' := H.branch_restrict hs hr j S hS hi hp
  have hr'' := (H.below j).branch_restrict hs hr' k D hD
  simp_rw [H.below_embed hs j,H.spin_embed hs j] at hr''
  have hh := ((H.below j).below k).law_on hs h (hr'' hd hf)
  rw [(H.below j).spin_embed hs k,H.spin_embed hs j] at hh
  simp_rw [(H.below j).below_embed hs k,H.below_embed hs j] at hh
  exact hh
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.family
