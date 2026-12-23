import Transition.SmallActivityBridgeEdgeMean
import Transition.SmallActivityBridgeEdgeBound
import Transition.TableResidual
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

def tableH (T : SimpleGraph V) (N : V → Fin d → V) (ν : Measure (Record V)) (l : ℝ) (v : V) :=
  ∑' z, toll T N ν l v z

theorem tableH_nn (T : SimpleGraph V) (N : V → Fin d → V) (ν : Measure (Record V))
    (l : ℝ) (v : V) : 0 ≤ tableH T N ν l v :=
  tsum_nonneg fun _ => toll_nn _ _ _ _ _ _

theorem tableK_eq (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v)) :
    tableK ν T N v l = (1+l)*tableEnergy ν v l + l^2 * (∫ t, adjacent N v t ∂ν) +
      tableH T N ν l v := by
  have h' : Summable (fun z => ∫ x, ‖remoteCost T N v l z x‖ ∂ν) := by
    simp only [Real.norm_of_nonneg (remote_nn _ _ _ _ _ _)]
    exact ht
  have he := hasSum_integral_of_summable_integral_norm (integrable_remote hb T N v l) h'
  exact congrArg (_ + ·) he.tsum_eq.symm

theorem tableEnergy_nn (hl : 0 ≤ l) (ν : Measure (Record V)) (v : V) : 0 ≤ tableEnergy ν v l :=
  mul_nonneg hl (integral_nonneg fun _ => sq_nonneg _)

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h

theorem edge_estimate (hd : 3 ≤ d) (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    {r : ℝ} (hr : TraceAt (d-1) l q r) (hr' : 0 ≤ r)
    (hb : ∀ᵐ t ∂ν, Bounded B t)
    (u : Fin d → V) (k : Fin d → Fin d) (ht : ∀ j, Summable (toll T N ν l (u j)))
    (hp : ∀ i, pairLaw N ν v i = pairLaw N ν (u i) (k i))
    (he : (∑ j, ∫ t, (mark (u j) t)^2 ∂ν) = (d:ℝ) * ∫ t, (mark v t)^2 ∂ν)
    (hh : (∑ j, bill T a ν l (u j) (k j)) ≤ tableH T N ν l v) :
    l * edgeSquare (pairLaw N ν v) (edgeMean ν a u k) ≤ d*(1-q)^(d-1)*tableEnergy ν v l ∧
    l * edgeSquare (pairLaw N ν v) (edgeResidue ν a u k) ≤ r * tableH T N ν l v := by
  constructor
  · have ht' := sum_le_sum (s:=univ) (fun j _ => h.branch_square (mark_mem hb (u j)) (k j))
    rw [← mul_sum,he] at ht'
    unfold edgeSquare
    simp_rw [hp]
    refine le_trans (mul_le_mul_of_nonneg_left ht' h.rev.positive.le) ?_
    rw [tableEnergy,show square v = fun t => (mark v t)^2 from rfl]
    exact le_of_eq (by ring)
  have ht' := sum_le_sum (s:=univ) (fun j _ => h.residual hd hreg hl' hr hb (ht j) hr' (k j))
  rw [← mul_sum,← mul_sum] at ht'
  unfold edgeSquare
  simp_rw [hp]
  exact ht'.trans (mul_le_mul_of_nonneg_left hh hr')

theorem table_bound (hd : 3 ≤ d) (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    {r C : ℝ} (hr : TraceAt (d-1) l q r) (hr' : 0 ≤ r) (hc : 0 ≤ C)
    (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v))
    (hbal : Balanced N v ν)
    (hs : -(C * ∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν) :
    (1+l-C*l*(1-q)^(d-1))*tableEnergy ν v l + (1-l*r)*tableH T N ν l v -
      2*l*Real.sqrt (d*(1-q)^(d-1)*r)*Real.sqrt (tableEnergy ν v l * tableH T N ν l v) ≤
        tableK ν T N v l := by
  choose k hk using a.rev v
  have hN := h.markov.ports
  have hT := h.markov.tree
  have ht' := treeShape_of_isAcyclic hN a hT.2
  obtain ⟨he,hh⟩ := hbal.bill_eq hb hT.1 hN ht' ht k hk
  obtain ⟨h₁,h₂⟩ := h.edge_estimate hd hreg hl' hr hr' hb (fun _ => v) id (fun _ => ht)
    (v:=v) (fun _ => rfl) (by simp) hh
  have hp (i) : pairLaw N ν v i = pairLaw N ν (N v i) (k i) := by
    rw [pairLaw,pairLaw,hk,Set.inter_comm]
  obtain ⟨h₃,h₄⟩ := h.edge_estimate hd hreg hl' hr hr' hb (N v) k
    (hbal.summable hb hT.1 hN ht' ht) hp (hbal.square hb) (he.ge.trans hh)
  obtain ⟨hf,hu⟩ := edgeBoth_mem a hb v (fun _ => v) id
  obtain ⟨hg,hv⟩ := edgeBoth_mem a hb v (N v) k
  have he' := edge_coercive h.rev.positive.le hr' (pow_nonneg (sub_nonneg.mpr h.markov.lt.le) _)
    (tableH_nn _ _ _ _ _) hf hg hu hv (base_lower h hb v k hk hc hs) h₁ h₃ h₂ h₄
  rw [edge_sum,edge_sum,edge_product h.rev hb] at he'
  rw [tableK_eq hb ht]
  exact he'
end Mixing
end
end Transition.Table
#print axioms Transition.Table.Mixing.table_bound
