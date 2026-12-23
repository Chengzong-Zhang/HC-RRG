import Transition.SmallActivityBridgeProjected
import Transition.SmallActivityBridgeUnique
import Transition.RateTreeGeometry
import Transition.BranchBoundaryObservation
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open TreeLaw
def Side (a : Forward N) (v : V) (i : Fin d) := {u | ∃ k, u ∈ a.sites k v i}

theorem parent_out (h : TreeShape a) (v : V) (i : Fin d) : v ∉ Side a v i := by
  rintro ⟨k,hk⟩
  exact (h.root v k).1 (mem_biUnion.mpr ⟨i,mem_univ _,hk⟩)

theorem child_in (a : Forward N) (v : V) (i : Fin d) :
    N v i ∈ Side a v i := ⟨1,by rw [Forward.sites];exact mem_insert_self _ _⟩

theorem sub_side (a : Forward N) (v : V) (i : Fin d) (j : Fin (d-1)) :
    Side a (N v i) (a.next v i j) ⊆ Side a v i := by
  rintro u ⟨k,hk⟩
  exact ⟨k+1,by rw [Forward.sites];exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hk⟩)⟩

theorem side_disjoint (h : TreeShape a) (v : V) {i j : Fin d} (hne : i ≠ j) :
    Disjoint (Side a v i) (Side a v j) := by
  have hmono (i : Fin d) : Monotone (fun k => a.sites k v i) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing v i with
    | zero => simp [Forward.sites]
    | succ n ih =>
      simp only [Forward.sites]
      exact insert_subset_insert _ (by
        intro z hz
        obtain ⟨t,ht,hz⟩ := mem_biUnion.mp hz
        exact mem_biUnion.mpr ⟨t,ht,ih _ _ hz⟩)
  apply Set.disjoint_left.mpr
  rintro u ⟨k,hk⟩ ⟨r,hr⟩
  exact disjoint_left.mp ((h.root v (max k r)).2 (mem_univ i) (mem_univ j) hne)
    (hmono i (le_max_left _ _) hk) (hmono j (le_max_right _ _) hr)

def generation (a : Forward N) (ω : V → Bool) :
    (k : ℕ) → V → Fin d → Generation (d-1) k
  | 0, v, i => ω (N v i)
  | k+1, v, i => fun j => generation a ω k (N v i) (a.next v i j)

theorem generation_eq (a : Forward N) (s t : V → Bool) (k : ℕ) (v : V) (i : Fin d) :
    generation a s k v i = generation a t k v i ↔ ∀ u ∈ a.front k v i, s u = t u := by
  induction k generalizing v i with
  | zero => simp [generation,Forward.front]
  | succ k ih =>
    change (fun j => generation a s k (N v i) (a.next v i j)) =
      (fun j => generation a t k (N v i) (a.next v i j)) ↔ _
    simp only [funext_iff,ih,Forward.front,mem_biUnion,mem_univ,true_and]
    exact ⟨fun h u ⟨j,hj⟩ => h j u hj,fun h j u hu => h u ⟨j,hu⟩⟩

theorem front_in (a : Forward N) (k : ℕ) (v : V) (i : Fin d) :
    ↑(a.front k v i) ⊆ Side a v i := by
  induction k generalizing v i with
  | zero => simpa only [Forward.front,coe_singleton,Set.singleton_subset_iff] using child_in a v i
  | succ k ih =>
    intro u hu
    rw [Forward.front,mem_coe,mem_biUnion] at hu
    obtain ⟨j,_,hj⟩ := hu
    exact sub_side a v i j (ih _ _ hj)

def Pattern (S : Finset V) (A : Set (V → Bool)) :=
  ∀ t ∈ A, A = event S t

theorem generation_pattern (a : Forward N) (k : ℕ) (v : V) (i : Fin d)
    (w : Generation (d-1) k) :
    Pattern (a.front k v i) {s | generation a s k v i = w} := by
  intro t ht
  change generation a t k v i = w at ht
  ext s
  simp only [event,Set.mem_setOf_eq,← ht,generation_eq,Subtype.forall]

theorem Pattern.inter {S R : Finset V} {A D : Set (V → Bool)}
    (h : Pattern S A) (g : Pattern R D) : Pattern (S ∪ R) (A ∩ D) := by
  intro t ht
  rw [h t ht.1,g t ht.2]
  ext s
  simp only [event,Set.mem_setOf_eq,Set.mem_inter_iff,Subtype.forall,mem_union]
  aesop

theorem bit_pattern (v : V) (c : Bool) : Pattern {v} {s : V → Bool | s v = c} := by
  intro t ht
  change t v = c at ht
  ext s
  simp [event,← ht]
end
end Transition.Table
#print axioms Transition.Table.generation_pattern