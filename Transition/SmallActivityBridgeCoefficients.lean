import Transition.SmallActivityBridgeTableBound
import Transition.BranchHeapLemma
import Transition.TableNumerics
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

def Coefficients (d : ℕ) (ε : ℝ) : Prop :=
  3 ≤ d ∧ ∀ l q : ℝ, 0 < l → l ≤ 1.05 → 0 < q → q < 1 →
      l*(1-q)^(d-1)*(1-q)=q →
    Decay (d-1) l q ∧ ∃ r : ℝ, 0 ≤ r ∧ TraceAt (d-1) l q r ∧
      WeakSpectral.cost d*l*(1-q)^(d-1) ≤ ε ∧ l*r ≤ ε ∧
      2*l*Real.sqrt (d*(1-q)^(d-1)*r) ≤ 2*Real.sqrt l+ε

theorem coefficients (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d in atTop, Coefficients d ε := by
  obtain ⟨δ,hδ,hc⟩ := cost_bounds ε hε
  obtain ⟨A,hA⟩ := decay_large
  obtain ⟨B,hB⟩ := (lemma131_proved : FamilyTrace) δ hδ
  filter_upwards [hc,eventually_ge_atTop (A+B+3)] with d hd dh
  refine ⟨by omega,fun l q hl hl' hq hq' he => ?_⟩
  have hf : l*(1-q)^d = q := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ d by omega)] at he
    exact he
  have hh : TraceAt (d-1) l q (if l < 1/(Real.log (((d-1:ℕ):ℝ)+1))^2 then 4
      else (1+δ)/Real.log (((d-1:ℕ):ℝ)+1)) := @hB (d-1) (by omega) l q hl hl' hq hq' (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)];exact hf)
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have ht : ((d-1:ℕ):ℝ)+1 = (d:ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
  simp only [ht] at hh
  refine ⟨hA _ (by omega) _ _ hl.le (by linarith only [hl']) hq.le hq' he,
    (if l < 1/(Real.log d)^2 then 4 else (1+δ)/Real.log d),?_,hh,hd l q hl hl' hq hq' hf⟩
  have hl₀ := Real.log_pos hd'
  split <;> positivity

theorem spectral_cost_nn (d : ℕ) : 0 ≤ WeakSpectral.cost d := by
  unfold WeakSpectral.cost WeakSpectral.discrepancy
  positivity

theorem Coefficients.marked {ε : ℝ} (h : Coefficients d ε)
    [Countable V] [IsProbabilityMeasure ν] (hT : T.IsTree) (hN : TreePorts T N)
    (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    (hr : Reversible N ν l) (hm : TreeMarkovLaw T d (ν.map spins) l)
    (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v))
    (hbal : Balanced N v ν)
    (hs : -(WeakSpectral.cost d * ∫ t, (proj ν Set.univ (mark v) t)^2 ∂ν) ≤
      ∑ i, ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν) :
    (1+l-ε)*tableEnergy ν v l + (1-ε)*tableH T N ν l v -
      (2*Real.sqrt l+ε)*Real.sqrt (tableEnergy ν v l * tableH T N ν l v) ≤ tableK ν T N v l := by
  letI := MeasureTheory.isProbabilityMeasure_map (μ:=ν) spins_continuous.measurable.aemeasurable
  obtain ⟨a⟩ := hN.forward
  obtain ⟨p,q,_,hM⟩ := markov_model (by have := h.1;omega) hN hT hr.positive hm a
  obtain ⟨hdec,r,hr',htr,hc,h₁,h₂⟩ := h.2 l q hr.positive hl' hM.pos hM.lt hM.fix
  have hm' : Mixing T N a ν l p q := ⟨hr,hM,hdec⟩
  exact edge_relax (tableEnergy_nn hr.positive.le ν v) (tableH_nn _ _ _ _ _) hc h₁ h₂
    (hm'.table_bound h.1 hreg hl' htr hr' (spectral_cost_nn d) hb ht hbal hs)
end
end Transition.Table
#print axioms Transition.Table.coefficients
#print axioms Transition.Table.Coefficients.marked
