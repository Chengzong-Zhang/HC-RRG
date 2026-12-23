import Transition.BranchHeapOne
import Transition.BranchHeapSpinSemantic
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



def GapConclusion (b : ℕ) (l q : ℝ) :=
  (∃ ρ : Measure Branch, IsProbabilityMeasure ρ ∧ BranchLaw b l q ρ) ∧
  ∀ ρ : Measure Branch, IsProbabilityMeasure ρ → BranchLaw b l q ρ →
    ∀ F : Branch → ℝ, Measurable F → MemLp F 2 ρ → (∫ x, F x ∂ρ) = 0 →
    (∫⁻ x, ENNReal.ofReal ((F x)^2) ∂ρ) ≤ 4*branchEnergy b l ρ F

theorem Layer.branch_gap [IsProbabilityMeasure μ] (H : Layer b l q μ M spin T e)
    (p : Params b q l) : GapConclusion b l q := by
  have hb : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<128*exp 32) p.big)
  let i : Fin b := ⟨0,hb⟩
  let r := view spin e i
  have hr := view_meas H.read e i
  refine ⟨⟨μ.map r,isProbabilityMeasure_map hr.aemeasurable,H.branch_law p i⟩,?_⟩
  intro ρ hρ hp F hF hF₂ hzero
  have hcond (S : Set Ω) (hS : MeasurableSet[M.sets] S) :
      (μ.restrict S).map r = μ S • ρ := H.conditional p hp i
        ⟨⟨H.sub S hS,fun _ => H.inv S hS _⟩, H.inv S hS _⟩
  have he : μ.map r = ρ := by simpa using hcond Set.univ MeasurableSet.univ
  have hspin : Measurable[revealed M spin] spin := fun _ h =>
    (show MeasurableSpace.comap spin inferInstance ≤ revealed M spin from le_sup_right)
      _ ⟨_,h,rfl⟩
  have hf₂ : MemLp (F ∘ r) 2 μ := MemLp.comp_of_map (by rw [he]; exact hF₂) hr.aemeasurable
  have hf : AEStronglyMeasurable[revealed M spin] (F ∘ r) μ :=
    (hF.comp ((show Measurable (fun x : Forest b => x i) from measurable_pi_apply i).comp ((assemble_meas e).comp hspin))).stronglyMeasurable.aestronglyMeasurable
  have hcenter (S : Set Ω) (hS : MeasurableSet[M.sets] S) :
      (∫ x in S, (F ∘ r) x ∂μ) = 0 := by
    simp only [Function.comp_apply]
    rw [← integral_map hr.aemeasurable hF.aestronglyMeasurable,hcond S hS,integral_smul_measure,
      hzero,smul_zero]
  have hcost := H.energy_match (F:=fun x => F (x i)) (hF.comp (measurable_pi_apply _))
  rw [one_energy _ _ i hF,Measure.map_map (measurable_pi_apply _) ((assemble_meas e).comp H.read)] at hcost
  change dirichlet μ spin T (F ∘ r) = branchEnergy b l (μ.map r) F at hcost
  rw [← he,lintegral_map (hF.pow_const 2).ennreal_ofReal hr,← hcost]
  exact H.gap (hF.comp hr) hf₂ p.big p.pos.le p.bounded p.lower p.upper p.fixed hcenter hf

theorem GapConclusion.variance (h : GapConclusion b l q) {ρ : Measure Branch}
    [IsProbabilityMeasure ρ] (hp : BranchLaw b l q ρ) {F : Branch → ℝ}
    (hF : Measurable F) (hF₂ : MemLp F 2 ρ) :
    (∫⁻ x, ENNReal.ofReal ((F x - ∫ y, F y ∂ρ)^2) ∂ρ) ≤ 4*branchEnergy b l ρ F := by
  let z := ∫ y, F y ∂ρ
  have hz : (∫ x, F x - z ∂ρ) = 0 := by
    rw [integral_sub (hF₂.integrable (by norm_num)) (integrable_const z),integral_const]
    simp [z]
  have hcost := h.2 ρ inferInstance hp (fun x => F x-z)
    (hF.sub measurable_const) (hF₂.sub (memLp_const z)) hz
  simpa only [branchEnergy,sub_sub_sub_cancel_right] using hcost

open Band

def EqEfGap : Prop :=
  ∃ B : ℕ, ∀ b ≥ B, ∀ l : ℝ, 0 < l → l ≤ 1.05 →
    ∀ {V : Type} (G : SimpleGraph V) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ],
    G.IsTree → (∀ v, (G.neighborSet v).ncard = b+1) →
    TreeGibbs G μ l → TreeMarkovLaw G (b+1) μ l →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q/(1-q) = l*(1-q)^b ∧ GapConclusion b l q

theorem eq_ef_gap_proved : EqEfGap := by
  obtain ⟨n,hn⟩ := exists_nat_gt (128*exp 32)
  obtain ⟨k,hk⟩ := Table.decay_large
  refine ⟨max n k,?_⟩
  intro b hb l hl hu V G μ _ hT hreg hg hm
  obtain ⟨N,hN,a,hs⟩ := regular_tree_shape hT (Nat.succ_pos b) hreg
  haveI := ports_countable hN hT.1
  let ν := μ.map (Pure.lift N)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map (Pure.lift_meas N).aemeasurable
  have hr := Pure.lifted_reversible hN (hN.gibbs_iff.mp hg) hl
  have hm' : TreeMarkovLaw G (b+1) (ν.map Table.spins) l := by
    rw [Pure.project]; exact hm
  have hn' : 128*exp 32 ≤ (b:ℝ) := hn.le.trans (Nat.cast_le.mpr (by omega))
  have hb' : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<128*exp 32) hn')
  haveI : IsProbabilityMeasure (ν.map Table.spins) :=
    isProbabilityMeasure_map Table.spins_continuous.measurable.aemeasurable
  obtain ⟨p,q,_,hM⟩ := Table.markov_model (Nat.succ_pos b) hN hT hl hm' a
  have he : l*(1-q)^(b+1) = q := by rw [pow_succ,← mul_assoc]; exact hM.fix
  have hp : Params b q l := ⟨hn',hl,by linarith,hM.pos,hM.lt,he⟩
  have hmix : Table.Mixing G N a ν l p q :=
    ⟨hr,hM,hk b (by omega) _ _ hl.le hp.bounded hp.lower.le hp.upper hM.fix⟩
  let v := Classical.choice hT.1.nonempty
  let H := Table.Heap.build a v ⟨0,Nat.succ_pos b⟩ hb'
  haveI := hmix.slice_prob v
  exact ⟨q,hp.lower,hp.upper,(div_eq_iff (sub_pos.mpr hp.upper).ne').mpr hM.fix.symm,
    (H.family hs hmix).toLayer.branch_gap hp⟩

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.eq_ef_gap_proved
#print axioms Transition.BranchHeap.GapConclusion.variance
