import Transition.SmallActivityBridgeChildren
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
variable [Countable V] [IsProbabilityMeasure ν]

omit [Countable V] in
theorem neighbor_free (a : Forward N) (v : V) (i : Fin d) {A : Set (Record V)}
    (hv : A ⊆ bit v false) :
    A ∩ freeSet N (N v i) = (A ∩ bit (N v i) false) ∩
       {t | ∀ j, t ∈ bit (N (N v i) (a.next v i j)) false} := by
  ext t
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1⟩,fun j => h.2.2 _⟩
  intro h
  refine ⟨h.1.1,h.1.2,fun j => ?_⟩
  by_cases he : N (N v i) j = v
  · rw [he];exact hv h.1.1
  obtain ⟨j,rfl⟩ := a.onto v i j he
  exact h.2 j

theorem posterior_all (hr : Reversible N ν l) (hm : Markov T N a μ l p q)
    (k : ℕ) : Posterior ν a l q k := by
  induction k with
  | zero =>
    intro v i w A ha hv hw
    change Bool at w
    have hh (t) (ht : t ∈ A) : t.1 (N v i) [] = w := hw t ht
    cases w
    · have he : A ∩ bit (N v i) true = ∅ := Set.eq_empty_of_forall_not_mem fun t ht =>
        Bool.false_ne_true ((hh t ht.1).symm.trans ht.2)
      rw [he]
      simp [generationPosterior]
    have he : A ∩ bit (N v i) true = A := Set.inter_eq_self_of_subset_left
      (fun t ht => hh t ht)
    rw [he]
    simp [generationPosterior]
  | succ k ih =>
    intro v i w A ha hv hw
    change Fin (d-1) → Generation (d-1) k at w
    let W := (generationPosterior (d-1) l q k).2
    let U := ∏ j, (1-W (w j))
    have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 :=
      (generation_invariants (d-1) hr.positive.le hm.pos.le hm.lt hm.fix k).2.2.1
    have hu : 0 ≤ U := prod_nonneg fun j _ => sub_nonneg.mpr (hW _).2
    have hd : 0 < 1+l*U := by have := hr.positive;positivity
    have hs := treeShape_of_isAcyclic hm.ports a hm.tree.2
    have h := stable_db hr ha (v:=N v i) (by rw [Forward.sites,mem_coe];exact mem_insert_self _ _)
    rw [neighbor_free a v i hv,ih.children hr hs v i w ha hw] at h
    change ν.real (A ∩ bit (N v i) true) = l * (ν.real (A ∩ bit (N v i) false) * U) at h
    have he : (generationPosterior (d-1) l q (k+1)).2 w = l*U/(1+l*U) := by
      simp only [generationPosterior,Prod.eta,Function.comp_apply,BranchPosterior.posterior,packet,U,W]
    rw [he,← mul_div_assoc,eq_div_iff hd.ne']
    calc
      _ = ν.real (A ∩ bit (N v i) false) * (l*U) +
          ν.real (A ∩ bit (N v i) true) * (l*U) := by rw [h];ring
      _ = _ := by rw [← add_mul,← ha.split (N v i)]
end
end Transition.Table
#print axioms Transition.Table.posterior_all