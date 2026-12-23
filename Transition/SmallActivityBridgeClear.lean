import Transition.SmallActivityBridgeSides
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
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable [Countable V] [IsProbabilityMeasure ν]

theorem clear_mem (hr : Reversible N ν l) (hf : MemLp f 2 ν) (hm : Measurable f)
    (S : Finset V) : MemLp (f ∘ clear S) 2 ν := by
  have h (L : List V) : Measurable (f ∘ clearList L) ∧ MemLp (f ∘ clearList L) 2 ν := by
    induction L with
    | nil => exact ⟨hm,hf⟩
    | cons u L ih =>
      let g := f ∘ clearList L
      have he : f ∘ clearList (u::L) = (occupiedSet u).piecewise (g ∘ shift u) g := by
        funext t
        by_cases ht : t.1 u [] = true <;>
          simp [g,occupiedSet,Set.piecewise,ht,clearList]
      have hs := (shift_continuous u).measurable
      have hi : MemLp (g ∘ shift u) 2 ν := by
        apply (memLp_two_iff_integrable_sq (ih.1.comp hs).aestronglyMeasurable).mpr
        exact (hr.db u).integrable_shift hr.positive hr.consistent (ih.1.pow_const 2) ih.2.integrable_sq
      rw [he]
      exact ⟨Measurable.piecewise (occupied_measurable u) (ih.1.comp hs) ih.1,
        MemLp.piecewise (occupied_measurable u) (MemLp.restrict _ hi) (MemLp.restrict _ ih.2)⟩
  exact (h _).2

theorem clear_invariant (hr : Reversible N ν l) (S : Finset V)
    (hi : ∀ i ∉ S, ∀ᵐ x ∂ν, f (shift i x) = f x) :
    FixedOn ν Set.univ (f ∘ clear S) ∧
      ∀ᵐ t ∂ν, (∀ u ∈ S, t.1 u [] = false) → f (clear S t) = f t := by
  have h : ∀ᵐ t ∂ν, Perfect N t := finite_toggles hr.db hr.positive hr.consistent hr.consistent
  have h₀ : ∀ᵐ t ∂ν, OutsideFixed Set.univ S f t := by
    apply ae_all_iff.mpr
    intro i
    by_cases hx : i ∈ S
    · exact Eventually.of_forall fun _ _ h => (h hx).elim
    exact (hi i hx).mono fun _ h _ _ => h
  have h₁ : ∀ᵐ t ∂ν, AllFixed Set.univ S f t := finite_toggles hr.db hr.positive hr.consistent h₀
  constructor
  · intro i _
    filter_upwards [h,h₁] with t ht ht'
    have h₂ : (↑S : Set V) ⊆ (↑(insert i S) : Set V) := fun _ hj => mem_insert_of_mem hj
    exact ht'.agree ht (J:=insert i S) (Set.subset_univ _)
      ((Moves.step (show i ∈ (↑(insert i S) : Set V) from mem_insert_self _ _) _).trans
        ((clear_moves _ _).mono h₂)) ((clear_moves _ _).mono h₂)
      (fun u hu => ((ht.step i).cleared hu).trans (ht.cleared hu).symm)
  filter_upwards [h] with t ht he
  exact congrArg f (ht.unique (clear_moves S t) (Moves.refl _ _) fun u hu =>
    (ht.cleared hu).trans (he _ hu).symm)

def emptyPair (v w : V) := bit v false ∩ bit w false

theorem emptyPair_measurable (v w : V) : MeasurableSet (emptyPair v w) :=
  (bit_measurable _ _).inter (bit_measurable _ _)

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h

theorem empty_mass (v : V) (i : Fin d) (A : Set (Record V)) (ha : Stable ν Set.univ A) :
    ν.real (A ∩ emptyPair v (N v i)) = ν.real A * (density d l q / (1-q)^(d-1)) := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  obtain ⟨j,hj⟩ := a.rev v i
  have h₁ := h.packet_mass v (a.next (N v i) j) (a.inj _ _)
    (A:=A ∩ emptyPair v (N v i))
  have hv : ∀ k, Stable ν (Side a v (a.next (N v i) j k)) (A ∩ emptyPair v (N v i)) := by
    intro k
    refine (ha.mono (Set.subset_univ _)).inter ((stable_bit h.rev (parent_out hs _ _) _).inter
      (stable_bit h.rev ?_ _))
    have he := a.away (N v i) j k
    rw [hj] at he
    exact Set.disjoint_left.mp (side_disjoint hs v (fun h => he (congrArg (N v) h.symm))) (child_in a v i)
  have hh := h₁ hv (c:=false) (fun _ ht => ht.2.1) (fun _ => false)
  have he : (A ∩ emptyPair v (N v i)) ∩
      {t : Record V | (fun k => t.1 (N v (a.next (N v i) j k)) []) = fun _ => false} =
      A ∩ freeSet N v := by
    ext t
    constructor
    · rintro ⟨⟨hA,hv,hw⟩,hp⟩
      refine ⟨hA,hv,fun k => ?_⟩
      by_cases h' : N v k = N v i
      · rw [h'];exact hw
      obtain ⟨r,rfl⟩ := a.onto (N v i) j k (by rw [hj];exact h')
      exact congrFun hp r
    exact fun ht => ⟨⟨ht.1,ht.2.1,ht.2.2 i⟩,funext fun k => ht.2.2 _⟩
  rw [he,h.invariant_free ha] at hh
  simp only [BranchCube.mass,Bool.false_eq_true,if_false,prod_const,card_univ,Fintype.card_fin] at hh
  rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ (sub_pos.mpr h.markov.lt).ne')]
  exact hh.symm
end Mixing
end
end Transition.Table
#print axioms Transition.Table.clear_mem
#print axioms Transition.Table.clear_invariant
#print axioms Transition.Table.Mixing.empty_mass
