import Transition.SmallActivityBridgeSymmetry
import Transition.BranchHeapSwap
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
variable {e : T ≃g T} {w z : V}

variable [Countable V] [IsProbabilityMeasure ν]

theorem SymmetricLaw.endpoint (h : SymmetricLaw T ν) (hT : T.IsTree) (hN : TreePorts T N)
    (a : Forward N) (hd : 3 ≤ d) (ht : Summable (Table.toll T N ν l v))
    {j : Fin d} (hr : N (N v i) j = v) :
    Summable (Table.toll T N ν l (N v i)) ∧
    (∫ t, (mark (N v i) t)^2 ∂ν) = (∫ t, (mark v t)^2 ∂ν) ∧
    bill T a ν l (N v i) j = bill T a ν l v i := by
  obtain ⟨e,he,he'⟩ := swap_ends hT hN hd (hN.adj v i)
  have hit : N (e v) j = e (N v i) := by rw [he,he',hr]
  exact ⟨he ▸ h.summable hN e ht,he ▸ h.square e v,he ▸ h.bill_eq (l:=l) hT hN a e hit⟩

theorem Mixing.symmetric_bound (h : Mixing T N a ν l p q)
    (hd : 3 ≤ d) (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    {r C : ℝ} (hr : TraceAt (d-1) l q r) (hr' : 0 ≤ r) (hc : 0 ≤ C)
    (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (Table.toll T N ν l v))
    (hbal : SymmetricLaw T ν)
    (hs : -(C * ∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν) :
    (1+l-C*l*(1-q)^(d-1))*tableEnergy ν v l + (1-l*r)*tableH T N ν l v -
      2*l*Real.sqrt (d*(1-q)^(d-1)*r)*Real.sqrt (tableEnergy ν v l * tableH T N ν l v) ≤
        tableK ν T N v l := by
  choose k hk using a.rev v
  have hN := h.markov.ports
  have hT := h.markov.tree
  have ht' := treeShape_of_isAcyclic hN a hT.2
  have he (i) := hbal.endpoint hT hN a hd ht (hk i)
  have hh : ∑ i, bill T a ν l v i ≤ tableH T N ν l v :=
    le_of_tendsto (tendsto_finset_sum univ (fun i _ => twig_limit ht' ht i))
      (Eventually.of_forall (twig_upper ht' ht))
  obtain ⟨h₁,h₂⟩ := h.edge_estimate hd hreg hl' hr hr' hb (fun _ => v) id (fun _ => ht)
    (v:=v) (fun _ => rfl) (by simp) hh
  have hp (i) : pairLaw N ν v i = pairLaw N ν (N v i) (k i) := by
    rw [pairLaw,pairLaw,hk,Set.inter_comm]
  obtain ⟨h₃,h₄⟩ := h.edge_estimate hd hreg hl' hr hr' hb (N v) k
    (fun i => (he i).1) hp (by simp only [(he _).2.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    (by simp only [(he _).2.2];exact hh)
  obtain ⟨hf,hu⟩ := edgeBoth_mem a hb v (fun _ => v) id
  obtain ⟨hg,hv⟩ := edgeBoth_mem a hb v (N v) k
  have he' := edge_coercive h.rev.positive.le hr' (pow_nonneg (sub_nonneg.mpr h.markov.lt.le) _)
    (tableH_nn _ _ _ _ _) hf hg hu hv (base_lower h hb v k hk hc hs) h₁ h₃ h₂ h₄
  rw [edge_sum,edge_sum,edge_product h.rev hb] at he'
  rw [tableK_eq hb ht]
  exact he'

theorem cost_lower (d : ℕ) : 3*Real.sqrt d ≤ WeakSpectral.cost d := by
  have h₁ : 0 ≤ Real.sqrt (4000*(d:ℝ)*L d*Real.sqrt d) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ WeakSpectral.discrepancy d := by unfold WeakSpectral.discrepancy;positivity
  have h₃ : 1 ≤ 2*(WeakSpectral.radius d:ℝ)+1 := by simp
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*WeakSpectral.discrepancy d by positivity)
  have h₅ : 0 ≤ 4*(d:ℝ)/(2:ℝ)^(WeakSpectral.radius d) := by positivity
  have h₆ : Real.sqrt d ≤ WeakSpectral.discrepancy d := le_add_of_nonneg_right h₁
  unfold WeakSpectral.cost
  linarith only [h₄,h₅,h₆,Real.sqrt_nonneg d]
end
end Transition.Table
#print axioms Transition.Table.Mixing.symmetric_bound
