import Transition.SmallActivityBridgeOnBranch
import Transition.SmallActivityBridgeDescendant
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
namespace Heap
variable (H : Heap a v i) (hs : TreeShape a)

def below (j : Fin (d-1)) : Heap a (N v i) (a.next v i j) where
  pos := H.pos
  prev n := H.prev (extend H.pos j n)
  port n := H.port (extend H.pos j n)
  start := by
    rw [extend,show j.val+1 = child (d-1) 0 j by rw [child,mul_zero];omega,H.step,H.start,H.first]
  first := by
    rw [extend,show j.val+1 = child (d-1) 0 j by rw [child,mul_zero];omega,H.next,H.start,H.first]
  step n k := by rw [extend_child,H.step]
  next n k := by rw [extend_child,H.next]

theorem below_embed (j : Fin (d-1)) (n : ℕ) :
    (H.below j).embedding hs n = H.embedding hs (descendant H.pos j n) := by
  change H.vertex (extend H.pos j (n+1)) = H.vertex (descendant H.pos j n + 1)
  rw [descendant_succ]

theorem embed_root (j : Fin (d-1)) :
    H.embedding hs j.val = N (N v i) (a.next v i j) := by
  change H.vertex (j.val+1) = _
  rw [show j.val+1 = child (d-1) 0 j by rw [child,mul_zero];omega,
    H.vertex_child,H.vertex_zero,H.start,H.first]

theorem spin_embed (j : Fin (d-1)) :
    listedSpin ((H.below j).embedding hs) = fun x n =>
      listedSpin (H.embedding hs) x (descendant H.pos j n) := by
  funext x n
  rw [listedSpin,H.below_embed]
  rfl

variable [Countable V] {ρ : Measure (Record V)}
theorem branch_restrict (hr : OnBranch a v i ν ρ) (j : Fin (d-1))
    (S : Set (Record V)) (hS : MeasurableSet S)
    (hi : ∀ n, ∀ᵐ x ∂ρ, shift (H.embedding hs (descendant H.pos j n)) x ∈ S ↔ x ∈ S)
    (hp : S ⊆ {x | listedSpin (H.embedding hs) x j.val = false}) :
    OnBranch a (N v i) (a.next v i j) ν (ρ.restrict S) := by
  refine hr.down hs j S ⟨hS,?_⟩ ?_
  · rw [← (H.below j).range_embedding hs]
    rintro z ⟨n,rfl⟩
    rw [H.below_embed]
    exact hi n
  · rw [← H.embed_root hs j]
    exact hp
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.branch_restrict