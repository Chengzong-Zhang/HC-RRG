import Transition.SmallActivityBridgeTreeModel
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}

theorem inter_product {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : I → Set Ω → Prop) (E : I → Set Ω) (r : I → ℝ)
    (h : ∀ i A, P i A → μ.real (A ∩ E i) = μ.real A * r i)
    (hp : ∀ i j, i ≠ j → ∀ A, P j A → P j (A ∩ E i))
    (S : Finset I) (A : Set Ω) (ha : ∀ j ∈ S, P j A) :
    μ.real (A ∩ {t | ∀ j ∈ S, t ∈ E j}) = μ.real A * ∏ j ∈ S, r j := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i S hi ih =>
    have he : A ∩ {t | ∀ j ∈ insert i S, t ∈ E j} =
        (A ∩ E i) ∩ {t | ∀ j ∈ S, t ∈ E j} := by
      ext t
      simp [and_assoc]
    rw [he,ih _ (fun j hj => hp i j (by rintro rfl;exact hi hj) _
      (ha j (mem_insert_of_mem hj))),h i A (ha i (mem_insert_self _ _)),prod_insert hi,mul_assoc]

def genEvent (a : Forward N) (k : ℕ) (v : V) (i : Fin d) (w : Generation (d-1) k) :=
  {s | generation a s k v i = w}

theorem Markov.gen_product (h : Markov T N a μ l p q) (k : ℕ)
    (v : V) (i : Fin d) (c : Bool)
    (w : Fin (d-1) → Generation (d-1) k) (r : Fin (d-1) → ℝ)
    (h₁ : ∀ j A, Outside A (Side a (N v i) (a.next v i j)) →
      (∀ s ∈ A, s (N v i) = c) →
      μ.real (A ∩ genEvent a k (N v i) (a.next v i j) (w j)) = μ.real A * r j)
    (A : Set (V → Bool)) (hA : Outside A (Side a v i)) :
    μ.real ((A ∩ {s | s (N v i) = c}) ∩ genEvent a (k+1) v i w) =
      μ.real (A ∩ {s | s (N v i) = c}) * ∏ j, r j := by
  let E (j) := genEvent a k (N v i) (a.next v i j) (w j)
  let P (j) (D : Set (V → Bool)) := Outside D (Side a (N v i) (a.next v i j)) ∧
      ∀ s ∈ D, s (N v i) = c
  have hs := treeShape_of_isAcyclic h.ports a h.tree.2
  have ho (j t) (hne : j ≠ t) : Outside (E j) (Side a (N v i) (a.next v i t)) := by
    have hd := side_disjoint hs (N v i) (fun he => hne (a.inj v i he))
    exact ⟨_,generation_pattern _ _ _ _ _,fun z hz =>
      Set.disjoint_left.mp hd (front_in a _ _ _ hz)⟩
  have he : genEvent a (k+1) v i w = {t | ∀ j ∈ univ, t ∈ E j} := by
    ext t
    change (fun j => generation a t k (N v i) (a.next v i j)) = w ↔ _
    simp only [E,genEvent,Set.mem_setOf_eq,funext_iff,mem_univ,true_implies]
  rw [he]
  exact inter_product μ P E r (fun j A h => h₁ j A h.1 h.2)
    (fun j t hne D h => ⟨h.1.inter (ho j t hne),fun s hs => h.2 s hs.1⟩)
    univ _ (fun j _ => ⟨(hA.mono (sub_side a v i j)).inter
      (Outside.bit (parent_out hs _ _) c),fun _ h => h.2⟩)
end
end Transition.Table
#print axioms Transition.Table.Markov.gen_product