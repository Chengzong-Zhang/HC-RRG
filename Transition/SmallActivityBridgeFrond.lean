import Transition.SmallActivityBridgePending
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

def Frond (a : Forward N) (v : V) (i : Fin d) := Side a v i \ {N v i}

theorem sub_frond (hs : TreeShape a) (v : V) (i : Fin d) (j : Fin (d-1)) :
    Side a (N v i) (a.next v i j) ⊆ Frond a v i := by
  intro u hu
  exact ⟨sub_side a v i j hu,fun he => parent_out hs (N v i) (a.next v i j)
    ((show u = N v i from he) ▸ hu)⟩

theorem frond_far (hs : TreeShape a) {u : V} (hu : u ∈ Frond a v i) :
    u ≠ v ∧ ∀ j, u ≠ N v j := by
  constructor
  · rintro rfl;exact parent_out hs _ _ hu.1
  intro j he
  by_cases h : i = j
  · subst j;exact hu.2 he
  exact Set.disjoint_left.mp (side_disjoint hs v h) hu.1 (he.symm ▸ child_in a v j)

namespace Heap
variable (H : Heap a v i)

theorem child_gt {b : ℕ} (hb : 0 < b) (k : ℕ) (j : Fin b) : k < child b k j := by
  have hh := Nat.le_mul_of_pos_left k hb
  unfold child
  omega

theorem sector_sub (n : ℕ) : H.sector n ⊆ Side a v i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [H.sector_zero]
    obtain ⟨⟨k,j⟩,he,_⟩ := siblings_are_a_partition H.pos hn
    change child (d-1) k j = n at he
    subst n
    exact (H.sector_child _ _).trans (ih k (child_gt H.pos _ _))

theorem sites_in (k n : ℕ) (u : V) (hu : u ∈ a.sites k (H.prev n) (H.port n)) :
    ∃ r, H.vertex r = u := by
  induction k generalizing n with
  | zero => simp [Forward.sites] at hu
  | succ k ih =>
    rw [Forward.sites,mem_insert] at hu
    rcases hu with he | hh
    · exact ⟨n,he.symm⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    exact ih (child (d-1) n j) (by rw [H.step,H.next];exact hj)

theorem range_vertex : Set.range H.vertex = Side a v i := by
  ext u
  constructor
  · rintro ⟨n,rfl⟩
    exact H.sector_sub _ (H.vertex_in n)
  rintro ⟨k,hk⟩
  exact H.sites_in k 0 u (by rw [H.start,H.first];exact hk)

theorem range_embedding (hs : TreeShape a) : Set.range (H.embedding hs) = Frond a v i := by
  rw [Frond,← H.range_vertex,← H.vertex_zero]
  ext u
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨⟨n+1,rfl⟩,fun he => Nat.succ_ne_zero n (H.vertex_injective hs he)⟩
  rintro ⟨⟨n,rfl⟩,hne⟩
  cases n
  · exact (hne rfl).elim
  exact ⟨_,rfl⟩

theorem child_sub (hs : TreeShape a) (k : ℕ) (j : Fin (d-1)) :
    H.sector (child (d-1) k j) ⊆ Frond a v i := by
  intro u hu
  refine ⟨H.sector_sub _ hu,?_⟩
  intro he
  have he' : u = H.vertex 0 := (show u = N v i from he).trans H.vertex_zero.symm
  exact H.packet_old hs k j (Nat.zero_le _) (he' ▸ hu)
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.range_embedding