import Transition.SmallActivityBridgeHistory
import Transition.SmallActivityBridgeSlice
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
theorem free_step (k : ℕ) (t : Record V) :
    legal N (H.vertex k) t ↔ t.1 (H.vertex k) [] = false ∧
      t.1 (H.prev k) [] = false ∧ H.group k t = fun _ => false := by
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := a.rev (H.prev k) (H.port k)
    refine ⟨ht.1,?_,?_⟩
    · have hh := ht.2 j
      rw [vertex,hj] at hh
      exact hh
    funext j
    unfold group
    rw [H.vertex_child]
    exact ht.2 _
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨h₁,fun j => ?_⟩
  by_cases he : N (H.vertex k) j = H.prev k
  · rw [he];exact h₂
  obtain ⟨j,rfl⟩ := a.onto (H.prev k) (H.port k) j he
  have hh := congrFun h₃ j
  unfold group at hh
  rw [H.vertex_child] at hh
  exact hh

theorem free_parent {t : Record V} (ht : t ∈ freeSet N v) (n : ℕ) :
    t.1 (H.prev (n+1)) [] = false ↔
      ∀ u, ∀ j : Fin (d-1), (d-1)*(u+1)+j.val = n → t.1 (H.vertex (u+1)) [] = false := by
  constructor
  · intro h u j hu
    have he : child (d-1) (u+1) j = n+1 := by unfold child;omega
    rw [← he,H.step] at h
    exact h
  intro h
  obtain ⟨⟨k,j⟩,he,_⟩ := siblings_are_a_partition H.pos (show 0 < n+1 by omega)
  change child (d-1) k j = n+1 at he
  rw [← he,H.step]
  change t.1 (H.vertex k) [] = false
  cases k with
  | zero => rw [H.vertex_zero];exact ht.2 _
  | succ k => exact h k j (by unfold child at he;omega)

theorem legal_iff {t : Record V} (ht : t ∈ freeSet N v) (n : ℕ) :
    t ∈ freeSet N (H.embedding hs n) ↔
      t ∈ BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n := by
  change legal N (H.vertex (n+1)) t ↔ _
  rw [H.free_step,H.free_parent ht]
  simp only [BranchHeap.legal,Set.mem_setOf_eq,H.group_packet hs]
  rfl

variable [Countable V] [IsProbabilityMeasure ν]
theorem death (hr : Reversible N ν l) (n : ℕ) :
    ((slice ν N v).restrict {t | listedSpin (H.embedding hs) t n = true}).map
      (shift (H.embedding hs n)) =
    ENNReal.ofReal l • (slice ν N v).restrict
      (BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n) := by
  have hz : H.embedding hs n ∈ Frond a v i :=
    (H.range_embedding hs).le (Set.mem_range_self n)
  have hh := ((hr.db (H.embedding hs n)).restrict (free_measurable N v)
    ((stable_free hr (D:=Frond a v i) (fun _ h => frond_far hs h)).2 _ hz)).smul
    (ν (freeSet N v))⁻¹
  have hc : ∀ᵐ t ∂slice ν N v, Consistent N t := ae_slice.mpr
    (hr.consistent.mono fun t ht _ => ht)
  have he : freeSet N (H.embedding hs n) =ᵐ[slice ν N v]
      BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n :=
    ae_slice.mpr (Eventually.of_forall fun t ht => propext (H.legal_iff hs ht n))
  rw [← Measure.restrict_congr_set he]
  exact hh.reverse hc
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.death