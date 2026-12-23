import Transition.SmallActivityBridgeHeapDeath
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

include hs h in
theorem mass_past (A : Set (Record V)) (ha : Stable (slice ν N v) (Frond a v i) A)
    (k : ℕ) (w : History (d-1) k) (y : BranchCube.Cube (d-1)) :
    (slice ν N v).real (A ∩ {t | H.history k t = w} ∩ {t | H.group k t = y}) =
      (slice ν N v).real (A ∩ {t | H.history k t = w}) *
        BranchCube.mass (d-1) (if free w then q else 0) y := by
  let D := (A ∩ freeSet N v) ∩ {t | H.history k t = w}
  let m := a.next (H.prev k) (H.port k)
  have h₁ := ha.slice_lift (stable_free h.rev (fun _ h => frond_far hs h))
  have h₂ (j) : Stable ν (Side a (H.vertex k) (m j)) D := by
    have h' := (h₁.mono (H.child_sub hs k j)).inter (H.history_stable hs h.rev k w j)
    rw [sector,H.step,H.next] at h'
    exact h'
  have h₃ : D ⊆ bit (H.vertex k) (if free w then false else true) :=
    fun _ ht => H.history_parent ht.1.2 ht.2
  have hh := h.packet_mass (H.vertex k) m (a.inj _ _) h₂ h₃ y
  have he (t : Record V) : (fun j => t.1 (N (H.vertex k) (m j)) []) = H.group k t := by
    funext j
    unfold Heap.group
    rw [H.vertex_child]
  simp_rw [he] at hh
  rw [real_slice,real_slice,Set.inter_right_comm _ _ (freeSet N v),
    Set.inter_right_comm A _ (freeSet N v)]
  change ν.real (D ∩ _) / _ = ν.real D / _ * _
  rw [hh,div_mul_eq_mul_div]
  split <;> simp

include h in
theorem law : Law (d-1) l q (slice ν N v) (invariantLabels (slice ν N v) (Frond a v i))
    (listedSpin (H.embedding hs)) (fun n => shift (H.embedding hs n)) := by
  refine ⟨invariant_sub,?_,fun n => (shift_continuous _).measurable,?_,?_,
    H.death hs h.rev,?_⟩
  · exact measurable_pi_lambda _ fun n =>
      (measurable_pi_apply (H.embedding hs n)).comp (spins_continuous (V:=V)).measurable
  · intro S hS n
    have ha : Stable (slice ν N v) (Frond a v i) S := hS
    exact ha.2 _ ((H.range_embedding hs).le (Set.mem_range_self n))
  · intro n
    refine ae_slice.mpr ?_
    filter_upwards [h.rev.consistent] with t ht _ m hm
    exact ht.fixed [] _ _ (fun he => hm ((H.embedding hs).injective he.symm))
  intro S hS k w y
  simp_rw [H.history_past hs,H.group_packet hs]
  exact H.mass_past hs h S hS k w y
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.law