import Transition.SmallActivityBridgeMixing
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

def density (d : ℕ) (l q : ℝ) := (1-q)^d/(1+l*(1-q)^d)

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h

theorem density_pos : 0 < density d l q := by
  have hl := h.rev.positive
  have hq := sub_pos.mpr h.markov.lt
  unfold density
  positivity

theorem invariant_free {v : V} {A : Set (Record V)} (ha : Stable ν Set.univ A) :
    ν.real (A ∩ freeSet N v) = ν.real A * density d l q := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  have hf := h.packet_mass v (fun i => i) Function.injective_id
    (A:=A ∩ bit v false) (fun j => (ha.mono (Set.subset_univ _)).inter
      (stable_bit h.rev (parent_out hs v j) false)) Set.inter_subset_right (fun _ => false)
  have he : (A ∩ bit v false) ∩ {t : Record V | (fun j => t.1 (N v j) []) = fun _ => false} =
      A ∩ freeSet N v := by
    ext t
    simp only [bit,Set.mem_inter_iff,Set.mem_setOf_eq,freeSet,legal,funext_iff,and_assoc]
  rw [he] at hf
  simp only [BranchCube.mass,Bool.false_eq_true,if_false,prod_const,card_univ,Fintype.card_fin] at hf
  have hd := stable_db h.rev ha (Set.mem_univ v)
  have hl := h.rev.positive
  have hq := sub_pos.mpr h.markov.lt
  rw [density,← mul_div_assoc,eq_div_iff (by positivity : 1+l*(1-q)^d ≠ 0),
    mul_add,mul_one,ha.split v,hd,add_mul,hf]
  ring

theorem free_mass (v : V) : ν.real (freeSet N v) = density d l q := by
  simpa using h.invariant_free (v:=v) (A:=Set.univ)
    ⟨MeasurableSet.univ,fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩

theorem free_probability (v : V) : 0 < ν (freeSet N v) :=
  (ENNReal.toReal_pos_iff.mp ((h.free_mass v).symm ▸ h.density_pos : 0 < ν.real (freeSet N v))).1

theorem no_adjacent (v : V) (i : Fin d) :
    ∀ᵐ t ∂ν, t.1 v [] = true → t.1 (N v i) [] = false := by
  have hm : ν (bit (N v i) true ∩ bit v true) = 0 := by
    have hb : Stable ν {v} (bit (N v i) true) :=
      stable_bit h.rev (show N v i ∉ ({v} : Set V) from (h.markov.ports.adj v i).ne.symm) _
    have he : bit (N v i) true ∩ freeSet N v = ∅ := Set.eq_empty_of_forall_not_mem
      fun _ ht => Bool.false_ne_true ((ht.2.2 i).symm.trans ht.1)
    have hs := stable_db h.rev hb (Set.mem_singleton v)
    rw [he,measureReal_empty,mul_zero] at hs
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs
  filter_upwards [ae_iff.mpr (show ν {t | ¬ t ∉ bit (N v i) true ∩ bit v true} = 0 by simpa using hm)]
    with t ht hv
  exact Bool.eq_false_iff.mpr fun hi => ht ⟨hi,hv⟩
end Mixing
end
end Transition.Table
#print axioms Transition.Table.Mixing.invariant_free
#print axioms Transition.Table.Mixing.no_adjacent