import Transition.SmallActivityBridgeFrond
import Transition.TableInvariantLabels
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
variable (H : Heap a v i) (hs : TreeShape a)

def group (k : ℕ) (t : Record V) : BranchCube.Cube (d-1) :=
  fun j => t.1 (H.vertex (child (d-1) k j)) []

def history (k : ℕ) (t : Record V) : History (d-1) k :=
  fun j => H.group j.val t

theorem group_packet (k : ℕ) (t : Record V) :
    BranchHeap.packet (d-1) (listedSpin (H.embedding hs)) k t = H.group k t := by
  funext j
  have he : (d-1)*k+j.val+1 = child (d-1) k j := by unfold child;omega
  change t.1 (H.vertex ((d-1)*k+j.val+1)) [] = _
  rw [he]
  rfl

theorem history_past (k : ℕ) (t : Record V) :
    BranchHeap.past (d-1) (listedSpin (H.embedding hs)) k t = H.history k t :=
  funext fun _ => H.group_packet hs _ _

theorem history_parent {k : ℕ} {t : Record V} (ht : t ∈ freeSet N v)
    {w : History (d-1) k} (he : H.history k t = w) :
    t.1 (H.vertex k) [] = (if BranchHeap.free w then false else true) := by
  have hh : BranchHeap.free w ↔ t.1 (H.vertex k) [] = false := by
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · rw [H.vertex_zero];exact ht.2 i
      obtain ⟨⟨m,j⟩,hm,_⟩ := siblings_are_a_partition H.pos hk
      change child (d-1) m j = k at hm
      have hm' := h ⟨m,(child_gt H.pos m j).trans_eq hm⟩ j (by dsimp only;unfold child at hm;omega)
      rw [← he] at hm'
      change t.1 (H.vertex (child (d-1) m j)) [] = false at hm'
      rwa [hm] at hm'
    intro h j u hj
    rw [← he]
    have h' : child (d-1) j.val u = k := by unfold child;omega
    change t.1 (H.vertex (child (d-1) j.val u)) [] = false
    rw [h',h]
  split
  · exact hh.mp (by assumption)
  exact Bool.eq_true_of_not_eq_false (mt hh.mpr (by assumption))

variable [Countable V]
theorem history_measurable (k) : Measurable (H.history k) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro u
  exact (measurable_pi_apply (H.vertex (child (d-1) j.val u))).comp (spins_continuous (V:=V)).measurable

include hs in
theorem history_stable (hr : Reversible N ν l) (k) (w : History (d-1) k)
    (j : Fin (d-1)) :
    Stable ν (H.sector (child (d-1) k j)) {t | H.history k t = w} := by
  refine ⟨H.history_measurable k (measurableSet_singleton _),fun z hz => ?_⟩
  filter_upwards [hr.consistent] with t ht
  have he : H.history k (shift z t) = H.history k t := by
    funext m u
    apply ht.fixed [] z _
    rintro rfl
    apply H.packet_old hs k j _ hz
    have hm := Nat.mul_le_mul_left (d-1) (show m.val+1 ≤ k from m.isLt)
    rw [Nat.mul_succ] at hm
    unfold child
    omega
  simp only [Set.mem_setOf_eq,he]
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.history_stable