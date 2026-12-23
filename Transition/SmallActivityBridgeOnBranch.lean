import Transition.SmallActivityBridgeHeapLaw
import Transition.SmallActivityBridgeFamily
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
open scoped ENNReal
variable {ρ : Measure (Record V)}
def OnBranch (a : Forward N) (v : V) (i : Fin d) (ν ρ : Measure (Record V)) :=
  ∃ (c : ℝ≥0∞) (A : Set (Record V)), c ≠ 0 ∧ Stable ν (Frond a v i) A ∧
    A ⊆ bit (N v i) false ∧ ρ = c • ν.restrict A

variable [Countable V]

theorem OnBranch.top [IsFiniteMeasure ν] (hr : Reversible N ν l) (hs : TreeShape a)
    (v : V) (i : Fin d) : OnBranch a v i ν (slice ν N v) :=
  ⟨_,freeSet N v,ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),
    stable_free hr (fun _ h => frond_far hs h),fun _ ht => ht.2 i,rfl⟩

theorem OnBranch.ae (h : OnBranch a v i ν ρ) {P : Record V → Prop}
    (hp : ∀ᵐ t ∂ν, t ∈ bit (N v i) false → P t) : ∀ᵐ t ∂ρ, P t := by
  obtain ⟨c,A,hc,ha,hv,rfl⟩ := h
  rw [Measure.ae_smul_measure_iff hc,ae_restrict_iff' ha.1]
  exact hp.mono fun _ h ht => h (hv ht)

theorem OnBranch.down (h : OnBranch a v i ν ρ) (hs : TreeShape a)
    (j : Fin (d-1)) (S : Set (Record V))
    (hS : Stable ρ (Frond a (N v i) (a.next v i j)) S)
    (hv : S ⊆ bit (N (N v i) (a.next v i j)) false) :
    OnBranch a (N v i) (a.next v i j) ν (ρ.restrict S) := by
  obtain ⟨c,A,hc,ha,_,rfl⟩ := h
  refine ⟨c,S ∩ A,hc,⟨hS.1.inter ha.1,?_⟩,fun _ ht => hv ht.1,?_⟩
  · intro z hz
    have he := hS.2 z hz
    rw [Measure.ae_smul_measure_iff hc,ae_restrict_iff' ha.1] at he
    filter_upwards [he,ha.2 z (sub_frond hs v i j hz.1)] with t ht he'
    exact ⟨fun h => ⟨(ht (he'.mp h.2)).mp h.1,he'.mp h.2⟩,
      fun h => ⟨(ht h.2).mpr h.1,he'.mpr h.2⟩⟩
  rw [Measure.restrict_smul,Measure.restrict_restrict hS.1]

namespace Heap
open BranchHeap
variable (H : Heap a v i) (hs : TreeShape a)
theorem vacant_history {k : ℕ} {t : Record V} (ht : t ∈ bit (N v i) false)
    {w : History (d-1) k} (he : H.history k t = w) :
    t.1 (H.vertex k) [] = (if BranchHeap.free w then false else true) := by
  have hh : BranchHeap.free w ↔ t.1 (H.vertex k) [] = false := by
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · rw [H.vertex_zero];exact ht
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


theorem vacant_parent {t : Record V} (ht : t ∈ bit (N v i) false) (n : ℕ) :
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
  | zero => rw [H.vertex_zero];exact ht
  | succ k => exact h k j (by unfold child at he;omega)

theorem legal_vacant {t : Record V} (ht : t ∈ bit (N v i) false) (n : ℕ) :
    t ∈ freeSet N (H.embedding hs n) ↔
      t ∈ BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n := by
  change legal N (H.vertex (n+1)) t ↔ _
  rw [H.free_step,H.vacant_parent ht]
  simp only [BranchHeap.legal,Set.mem_setOf_eq,H.group_packet hs]
  rfl


theorem death_on (hr : Reversible N ν l) (hr' : OnBranch a v i ν ρ) (n : ℕ) :
    (ρ.restrict {t | listedSpin (H.embedding hs) t n = true}).map (shift (H.embedding hs n)) =
    ENNReal.ofReal l • ρ.restrict (BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n) := by
  have hz : H.embedding hs n ∈ Frond a v i := (H.range_embedding hs).le (Set.mem_range_self n)
  have hc : ∀ᵐ t ∂ρ, Consistent N t := hr'.ae (hr.consistent.mono fun t ht _ => ht)
  have he : freeSet N (H.embedding hs n) =ᵐ[ρ]
      BranchHeap.legal (d-1) (listedSpin (H.embedding hs)) n :=
    hr'.ae (Eventually.of_forall fun t ht => propext (H.legal_vacant hs ht n))
  rw [← Measure.restrict_congr_set he]
  obtain ⟨c,A,hc',ha,_,rfl⟩ := hr'
  exact (((hr.db _).restrict ha.1 (ha.2 _ hz)).smul c).reverse hc
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.death_on