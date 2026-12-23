import Transition.SmallActivityBridgeStableMarkov
import Transition.BranchCube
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

structure Mixing (T : SimpleGraph V) (N : V → Fin d → V) (a : Forward N)
    (ν : Measure (Record V)) (l p q : ℝ) : Prop where
  rev : Reversible N ν l
  markov : Markov T N a (ν.map spins) l p q
  decay : Decay (d-1) l q

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h

theorem child (v : V) (i : Fin d) {A : Set (Record V)}
    (ha : Stable ν (Side a v i) A) {c : Bool} (hv : A ⊆ bit v c) (b : Bool) :
    ν.real (A ∩ bit (N v i) b) = ν.real A *
      (if b then (if c then 0 else q) else 1-(if c then 0 else q)) := by
  cases c
  · exact stable_markov h.rev h.markov h.decay v i ha hv b
  have he : A ∩ freeSet N (N v i) = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro t ht
    obtain ⟨j,hj⟩ := a.rev v i
    have hh := ht.2.2 j
    rw [hj] at hh
    exact Bool.false_ne_true (hh.symm.trans (hv ht.1))
  have hb := stable_db h.rev ha (child_in a v i)
  rw [he,measureReal_empty,mul_zero] at hb
  cases b
  · simpa [hb] using (ha.split (N v i)).symm
  simpa using hb

theorem packet_mass (v : V) {r : ℕ} (m : Fin r → Fin d) (hi : Function.Injective m)
    {A : Set (Record V)} (ha : ∀ j, Stable ν (Side a v (m j)) A)
    {c : Bool} (hv : A ⊆ bit v c) (w : BranchCube.Cube r) :
    ν.real (A ∩ {t | (fun j => t.1 (N v (m j)) []) = w}) =
      ν.real A * BranchCube.mass r (if c then 0 else q) w := by
  let E (j) := bit (N v (m j)) (w j)
  let P (j : Fin r) (D : Set (Record V)) := Stable ν (Side a v (m j)) D ∧ D ⊆ bit v c
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  have hp (j t) (hne : j ≠ t) (D) (hd : P t D) : P t (D ∩ E j) := by
    have hn : N v (m j) ∉ Side a v (m t) :=
      Set.disjoint_left.mp (side_disjoint hs v (fun he => hne (hi he))) (child_in a v _)
    exact ⟨hd.1.inter (stable_bit h.rev hn _),fun _ hx => hd.2 hx.1⟩
  have he : {t : Record V | (fun j => t.1 (N v (m j)) []) = w} =
      {t | ∀ j ∈ univ, t ∈ E j} := by
    ext t
    simp only [E,bit,Set.mem_setOf_eq,funext_iff,mem_univ,true_implies]
  rw [he]
  exact inter_product ν P E
    (fun j => if w j then (if c then 0 else q) else 1-(if c then 0 else q))
    (fun j D hd => h.child _ _ hd.1 hd.2 _) hp univ A (fun j _ => ⟨ha j,hv⟩)
end Mixing
end
end Transition.Table
#print axioms Transition.Table.Mixing.packet_mass