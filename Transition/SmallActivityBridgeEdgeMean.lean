import Transition.SmallActivityBridgeProduct
import Transition.SmallActivityBridgeGlobal
import Transition.SmallActivityBridgeBill
import Transition.SmallActivityBridgeEdgeCS
import Transition.SmallActivityBridgeViolation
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

def pairLaw (N : V → Fin d → V) (ν : Measure (Record V)) (v : V) (i : Fin d) :=
  ν.restrict (freeSet N v ∩ freeSet N (N v i))

def edgeMean (ν : Measure (Record V)) (a : Forward N) (u : Fin d → V) (k : Fin d → Fin d)
    (i : Fin d) := proj ν (Frond a (u i) (k i)) (mark (u i))

def edgeResidue (ν : Measure (Record V)) (a : Forward N) (u : Fin d → V) (k : Fin d → Fin d)
    (i : Fin d) := fluct ν (Frond a (u i) (k i)) (u i)

theorem edge_sum (ν : Measure (Record V)) (a : Forward N) (u : Fin d → V) (k : Fin d → Fin d) :
    edgeMean ν a u k + edgeResidue ν a u k = fun i => mark (u i) := by
  funext i
  exact add_sub_cancel _ _

variable [Countable V] [IsProbabilityMeasure ν]
theorem edgeBoth_mem (a : Forward N) (hb : ∀ᵐ t ∂ν, Bounded B t) (v : V) (u : Fin d → V)
    (k : Fin d → Fin d) :
    EdgeLp (pairLaw N ν v) (edgeMean ν a u k) ∧ EdgeLp (pairLaw N ν v) (edgeResidue ν a u k) :=
  ⟨fun i => MemLp.restrict _ (proj_mem (mark_mem hb _) _),
    fun i => MemLp.restrict _ (fluct_mem (mark_mem hb _) _)⟩

theorem edge_product (hr : Reversible N ν l) (hb : ∀ᵐ t ∂ν, Bounded B t)
    (v : V) :
    edgeForm (pairLaw N ν v) (fun _ => mark v) (fun i => mark (N v i)) =
      ∫ t, adjacent N v t ∂ν := by
  change _ = ∫ t, ∑ i, mark v t * mark (N v i) t ∂ν
  have hh (i) : Integrable (fun t => mark v t * mark (N v i) t) ν :=
    (mark_mem hb _).integrable_mul (mark_mem hb _)
  rw [integral_finset_sum _ (fun i _ => hh i)]
  refine sum_congr rfl fun i _ =>
    integral_extend ((free_measurable N v).inter (free_measurable _ _))
      (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [mark_support hr v,mark_support hr (N v i)] with t ht ht' h
  by_cases he : t ∈ freeSet N v
  · rw [ht' (fun h' => h ⟨he,h'⟩),mul_zero]
  rw [ht he,zero_mul]

theorem base_supported (hr : Reversible N ν l) (hs : TreeShape a) (hv : MemLp (mark v) 2 ν)
    (i : Fin d) : ∀ᵐ t ∂ν, t ∉ freeSet N v → proj ν (Frond a v i) (mark v) t = 0 :=
  proj_support (hv.integrable one_le_two) (stable_free hr (fun _ h => frond_far hs h))
    (mark_support hr v)

theorem Mixing.edge_base (h : Mixing T N a ν l p q) (hb : ∀ᵐ t ∂ν, Bounded B t)
    (v : V) (r : Fin d → Fin d) (hr : ∀ i, N (N v i) (r i) = v) :
    (density d l q / (1-q)^(d-1)) * edgeForm (pairLaw N ν v)
      (edgeMean ν a (fun _ => v) id) (edgeMean ν a (N v) r) =
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  rw [edgeForm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← h.double_product v i (r i) (hr i) (mark_mem hb _) (mark_mem hb _)]
  congr 1
  refine integral_extend ((free_measurable N v).inter (free_measurable _ _))
    (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [base_supported h.rev hs (mark_mem hb v) i,
    base_supported h.rev hs (mark_mem hb (N v i)) (r i)] with t ht ht' hn
  by_cases he : t ∈ freeSet N v
  · rw [ht' (fun h' => hn ⟨he,h'⟩),mul_zero]
  rw [ht he,zero_mul]

theorem base_lower {C : ℝ} (h : Mixing T N a ν l p q) (hb : ∀ᵐ t ∂ν, Bounded B t)
    (v : V) (r : Fin d → Fin d) (hr : ∀ i, N (N v i) (r i) = v) (hc : 0 ≤ C)
    (hs : -(C * ∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν) :
    -(C*l*(1-q)^(d-1)*tableEnergy ν v l) ≤
      l^2 * edgeForm (pairLaw N ν v) (edgeMean ν a (fun _ => v) id) (edgeMean ν a (N v) r) := by
  have he := h.global_square (mark_mem hb v)
  rw [← h.edge_base hb v r hr] at hs
  have ha := pow_pos (sub_pos.mpr h.markov.lt) (d-1)
  have hh := (neg_le_neg (mul_le_mul_of_nonneg_left he hc)).trans hs
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hh
  apply le_of_mul_le_mul_left _ h.density_pos
  rw [tableEnergy,show square v = fun t => (mark v t)^2 from rfl]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg l)]
end
end Transition.Table
#print axioms Transition.Table.base_lower
