import Transition.BranchHeapProduct
import Transition.BranchHeapEnergy
import Transition.SmallActivityBridgeFamilyOn
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

variable {e : Fin b → ℕ → ℕ} {g : Ω → ℝ} 


def ProductConclusion (b : ℕ) (l q C : ℝ) : Prop :=
  (∃ ρ : Measure Branch, IsProbabilityMeasure ρ ∧ BranchLaw b l q ρ) ∧
  ∀ ρ : Measure Branch, IsProbabilityMeasure ρ → BranchLaw b l q ρ →
    let ν := Measure.pi (fun _ : Fin b => ρ)
    ∀ F : Forest b → ℝ, Measurable F → MemLp F 2 ν → (∫ x, F x ∂ν) = 0 →
      (∫⁻ x in emptyLayer b, ENNReal.ofReal ((F x)^2) ∂ν) ≤
        ENNReal.ofReal C * forestEnergy b l ν F

theorem Family.product_conclusion [IsProbabilityMeasure μ] (H : Family b l q μ M spin T e)
    (p : Params b q l) {C : ℝ} (hc : TraceBound b μ M spin T C) :
    ProductConclusion b l q C := by
  have hb : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<128*exp 32) p.big)
  let i : Fin b := ⟨0,hb⟩
  refine ⟨⟨μ.map (view spin e i),isProbabilityMeasure_map (view_meas H.read e i).aemeasurable,
    H.toLayer.branch_law p i⟩,?_⟩
  intro ρ hρ hp ν F hF hF₂ hzero
  let r := assemble e ∘ spin
  have hr : Measurable r := (assemble_meas e).comp H.read
  have he : μ.map r = ν := by
    simpa using H.toLayer.tensor p hp (@MeasurableSet.univ Ω M.sets)
  have hspin : Measurable[revealed M spin] spin := fun _ h =>
    (show MeasurableSpace.comap spin inferInstance ≤ revealed M spin from le_sup_right)
      _ ⟨_,h,rfl⟩
  have hf₂ : MemLp (F ∘ r) 2 μ := MemLp.comp_of_map (by rw [he]; exact hF₂) hr.aemeasurable
  have hf : AEStronglyMeasurable[revealed M spin] (F ∘ r) μ :=
    (hF.comp ((assemble_meas e).comp hspin)).stronglyMeasurable.aestronglyMeasurable
  have hcenter (S : Set Ω) (hS : MeasurableSet[M.sets] S) :
      (∫ x in S, (F ∘ r) x ∂μ) = 0 := by
    have ha : (μ.restrict S).map r = μ S • ν := H.toLayer.tensor p hp hS
    simp only [Function.comp_apply]
    rw [← integral_map hr.aemeasurable hF.aestronglyMeasurable,ha,integral_smul_measure,
      hzero,smul_zero]
  rw [← he,H.toLayer.empty_match hF,← H.toLayer.energy_match hF]
  exact hc _ (hF.comp hr) hf₂ hf hcenter

open Band
/-- Product estimate in the ordinary spin law. Branches are rooted at
the children of a vacant parent in the homogeneous Markov tree. -/
def Lemma131Semantic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B, ∀ l : ℝ, 0 < l → l ≤ 1.05 →
    ∀ {V : Type} [Countable V] (G : SimpleGraph V) (N : V → Fin (b+1) → V)
      (a : Forward N) (ν : Measure (Table.Record V)) [IsProbabilityMeasure ν],
    TreePorts G N → G.IsTree → Table.Reversible N ν l →
    TreeMarkovLaw G (b+1) (ν.map Table.spins) l →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q/(1-q) = l*(1-q)^b ∧
      (l < 1/(log (b+1))^2 → ProductConclusion b l q 4) ∧
      (1/(log (b+1))^2 ≤ l → ProductConclusion b l q ((1+ε)/log (b+1)))

theorem semantic_of_lemma (h : Lemma131) : Lemma131Semantic := by
  intro ε hε
  obtain ⟨B,hB⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (128*exp 32)
  obtain ⟨k,hk⟩ := Table.decay_large
  refine ⟨max (max B n) k,?_⟩
  intro b hb l hl hu V _ G N a ν _ hN hT hr hm
  have hn' : 128*exp 32 ≤ (b:ℝ) := hn.le.trans (Nat.cast_le.mpr (by omega))
  have hb' : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<128*exp 32) hn')
  haveI : IsProbabilityMeasure (ν.map Table.spins) :=
    isProbabilityMeasure_map Table.spins_continuous.measurable.aemeasurable
  obtain ⟨p,q,_,hM⟩ := Table.markov_model (Nat.succ_pos b) hN hT hl hm a
  have he : l*(1-q)^(b+1) = q := by rw [pow_succ,← mul_assoc]; exact hM.fix
  have hp : Params b q l := ⟨hn',hl,by linarith,hM.pos,hM.lt,he⟩
  have hmix : Table.Mixing G N a ν l p q :=
    ⟨hr,hM,hk b (by omega) _ _ hl.le hp.bounded hp.lower.le hp.upper hM.fix⟩
  let v := Classical.choice hT.1.nonempty
  let H := Table.Heap.build a v ⟨0,Nat.succ_pos b⟩ hb'
  have hs := treeShape_of_isAcyclic hN a hT.2
  haveI := hmix.slice_prob v
  have H' := H.family hs hmix
  have hc := H'.product_conclusion hp
    (hB b (by omega) l q hl hu hp.lower hp.upper he _ _ _ _ _ H')
  refine ⟨q,hp.lower,hp.upper,(div_eq_iff (sub_pos.mpr hp.upper).ne').mpr hM.fix.symm,?_,?_⟩
  · intro ht
    rwa [if_pos ht] at hc
  · intro ht
    rwa [if_neg (not_lt_of_ge ht)] at hc

theorem lemma131_semantic_proved : Lemma131Semantic :=
  semantic_of_lemma lemma131_proved

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.lemma131_semantic_proved
