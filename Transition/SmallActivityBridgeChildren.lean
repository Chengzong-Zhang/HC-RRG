import Transition.SmallActivityBridgeGenProduct
import Transition.SmallActivityBridgeStable
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
variable [Countable V] [IsProbabilityMeasure ν] {k : ℕ}

def Posterior (ν : Measure (Record V)) (a : Forward N) (l q : ℝ) (k : ℕ) :=
  ∀ v i (w : Generation (d-1) k) (A : Set (Record V)),
    Stable ν ↑(a.sites k v i) A → A ⊆ bit v false →
    (∀ t ∈ A, generation a (spins t) k v i = w) →
    ν.real (A ∩ bit (N v i) true) =
      ν.real A * (generationPosterior (d-1) l q k).2 w

theorem Posterior.children (h : Posterior ν a l q k)
    (hr : Reversible N ν l) (hs : TreeShape a) (v : V) (i : Fin d)
    (w : Fin (d-1) → Generation (d-1) k) {A : Set (Record V)}
    (ha : Stable ν ↑(a.sites (k+1) v i) A)
    (hw : ∀ t ∈ A, generation a (spins t) (k+1) v i = w) :
    ν.real ((A ∩ bit (N v i) false) ∩
       {t | ∀ j, t ∈ bit (N (N v i) (a.next v i j)) false}) =
      ν.real (A ∩ bit (N v i) false) *
        ∏ j, (1-(generationPosterior (d-1) l q k).2 (w j)) := by
  let u := N v i
  let m := a.next v i
  let D (j) := a.sites k u (m j)
  let E (j) := bit (N u (m j)) false
  let P (j) (B : Set (Record V)) :=
    Stable ν ↑(D j) B ∧ B ⊆ bit u false ∧
      ∀ t ∈ B, generation a (spins t) k u (m j) = w j
  let r (j) := 1-(generationPosterior (d-1) l q k).2 (w j)
  have h₁ (j B) (hp : P j B) : ν.real (B ∩ E j) = ν.real B * r j := by
    have h' := h u (m j) (w j) B hp.1 hp.2.1 hp.2.2
    have hh := hp.1.split (N u (m j))
    unfold E r
    linarith only [hh,h']
  have h₂ (j t) (hne : j ≠ t) (B) (hp : P t B) : P t (B ∩ E j) := by
    have hn : N u (m j) ∉ (↑(D t) : Set V) := fun hh =>
      Set.disjoint_left.mp (side_disjoint hs u (fun h => hne (a.inj v i h)))
        (child_in a u (m j)) ⟨k,hh⟩
    exact ⟨hp.1.inter (stable_bit hr hn false),fun _ h => hp.2.1 h.1,
      fun x h => hp.2.2 x h.1⟩
  have h₃ (j) (_ : j ∈ (univ : Finset (Fin (d-1)))) : P j (A ∩ bit u false) := by
    have hn : u ∉ (↑(D j) : Set V) := fun hh => parent_out hs u (m j) ⟨k,hh⟩
    have hi : (↑(D j) : Set V) ⊆ ↑(a.sites (k+1) v i) := by
      intro z hz
      rw [Forward.sites,mem_coe]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)
    refine ⟨(ha.mono hi).inter (stable_bit hr hn false),Set.inter_subset_right,?_⟩
    intro t ht
    have he : (fun j => generation a (spins t) k u (m j)) = w := hw t ht.1
    exact congrFun he j
  simpa only [mem_univ,true_implies] using inter_product ν P E r h₁ h₂ univ _ h₃
end
end Transition.Table
#print axioms Transition.Table.Posterior.children