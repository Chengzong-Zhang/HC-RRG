import Transition.SmallActivityBridgeHeap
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
variable (H : Heap a v i)

def Pending (n : ℕ) :=
  (∀ k, n ≤ k → k ≤ (d-1)*n → ∀ m < n, H.vertex m ∉ H.sector k) ∧
  (∀ k, n ≤ k → k ≤ (d-1)*n → ∀ r, n ≤ r → r ≤ (d-1)*n → k ≠ r →
    Disjoint (H.sector k) (H.sector r))

theorem next_group {b n k : ℕ} (hl : b*n < k) (hr : k ≤ b*(n+1)) :
    ∃ j, k = child b n j := by
  rw [Nat.mul_succ] at hr
  exact ⟨⟨k-(b*n+1),by omega⟩,by simp only [child];omega⟩

theorem pending (hs : TreeShape a) (n : ℕ) : H.Pending n := by
  induction n with
  | zero =>
    unfold Pending
    simp
  | succ n ih =>
    have hn : n ≤ (d-1)*n := Nat.le_mul_of_pos_left _ H.pos
    constructor
    · intro k h₁ h₂ m hm
      rcases le_or_gt k ((d-1)*n) with hk|hk
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h|rfl
        · exact ih.1 k (by omega) hk m h
        exact Set.disjoint_left.mp (ih.2 m le_rfl hn k (by omega) hk (by omega)) (H.vertex_in m)
      obtain ⟨j,rfl⟩ := next_group hk h₂
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h|rfl
      · exact fun hx => ih.1 n le_rfl hn m h (H.sector_child _ _ hx)
      exact H.previous hs _ _
    intro k h₁ h₂ r h₃ h₄ hne
    rcases le_or_gt k ((d-1)*n) with hk|hk <;>
      rcases le_or_gt r ((d-1)*n) with hr|hr
    · exact ih.2 k (by omega) hk r (by omega) hr hne
    · obtain ⟨j,rfl⟩ := next_group hr h₄
      exact (ih.2 k (by omega) hk n le_rfl hn (by omega)).mono_right (H.sector_child n j)
    · obtain ⟨j,rfl⟩ := next_group hk h₂
      exact (ih.2 n le_rfl hn r (by omega) hr (by omega)).mono_left (H.sector_child n j)
    obtain ⟨j,rfl⟩ := next_group hk h₂
    obtain ⟨t,rfl⟩ := next_group hr h₄
    exact H.siblings hs n (fun he => hne (he ▸ rfl))

theorem vertex_injective (hs : TreeShape a) : Function.Injective H.vertex := by
  have hne (k m : ℕ) (hm : m < k) : H.vertex m ≠ H.vertex k := by
    intro he
    exact (H.pending hs k).1 k le_rfl (Nat.le_mul_of_pos_left _ H.pos) m hm (he.symm ▸ H.vertex_in k)
  intro m k h
  rcases lt_trichotomy m k with hm | hm | hm
  · exact (hne k m hm h).elim
  · exact hm
  exact (hne m k hm h.symm).elim

def embedding (hs : TreeShape a) : ℕ ↪ V :=
  ⟨H.slot,fun _ _ h => Nat.succ.inj (H.vertex_injective hs h)⟩

theorem packet_old (hs : TreeShape a) (k : ℕ) (j : Fin (d-1)) {r : ℕ} (hr : r ≤ (d-1)*k) :
    H.vertex r ∉ H.sector (child (d-1) k j) := by
  have hn : k ≤ (d-1)*k := Nat.le_mul_of_pos_left _ H.pos
  by_cases he : r < k
  · exact fun hh => (H.pending hs k).1 k le_rfl hn r he (H.sector_child _ _ hh)
  rcases eq_or_ne r k with rfl|hne
  · exact H.previous hs _ _
  exact fun hh => Set.disjoint_left.mp
    ((H.pending hs k).2 r (by omega) hr k le_rfl hn hne) (H.vertex_in r) (H.sector_child _ _ hh)
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.embedding
#print axioms Transition.Table.Heap.packet_old