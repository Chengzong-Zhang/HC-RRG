import Transition.BranchHeapSites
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


def emptyLayer (b : ℕ) : Set (Forest b) := {x | ∀ i, (x i).1 = false}

def forestEnergy (b : ℕ) (l : ℝ) (ν : Measure (Forest b)) (F : Forest b → ℝ) :=
  ∑' v : Site b, ENNReal.ofReal l *
    ∫⁻ x in openAt v, ENNReal.ofReal ((F (insertAt v x)-F x)^2) ∂ν

theorem empty_meas (b : ℕ) : MeasurableSet (emptyLayer b) := by
  simp only [emptyLayer,Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton _)

theorem Layer.empty_match (H : Layer b l q μ M spin T e)
    {F : Forest b → ℝ} (hF : Measurable F) :
    (∫⁻ x in emptyLayer b, ENNReal.ofReal ((F x)^2) ∂μ.map (assemble e ∘ spin)) =
    ∫⁻ x in vacant b spin, ENNReal.ofReal ((F (assemble e (spin x)))^2) ∂μ := by
  have hr := (assemble_meas e).comp H.read
  have he : (assemble e ∘ spin) ⁻¹' emptyLayer b = vacant b spin := by
    ext x
    simp only [vacant,atom,historyAtom,Set.mem_preimage,Set.mem_singleton_iff,emptyLayer,
      Set.mem_setOf_eq,assemble,comp_apply,roots,funext_iff,packet,mul_zero,zero_add]
  rw [Measure.restrict_map hr (empty_meas _),lintegral_map (hF.pow_const 2).ennreal_ofReal hr,he]
  rfl

theorem Layer.energy_match (H : Layer b l q μ M spin T e)
    {F : Forest b → ℝ} (hF : Measurable F) :
    dirichlet μ spin T (F ∘ assemble e ∘ spin) =
      forestEnergy b l (μ.map (assemble e ∘ spin)) F := by
  let E : Site b ≃ ℕ := Equiv.ofBijective (code e) H.split
  let r := assemble e ∘ spin
  have hr := (assemble_meas e).comp H.read
  unfold dirichlet forestEnergy
  rw [← Equiv.tsum_eq E]
  refine tsum_congr fun v => ?_
  let G := fun x => ENNReal.ofReal ((F (insertAt v x)-F x)^2)
  have hG : Measurable G := (((hF.comp (insertAt_meas v)).sub hF).pow_const 2).ennreal_ofReal
  have ht := lintegral_map (μ:=μ.restrict (occupied spin (code e v))) (hG.comp hr)
    (H.toggle (code e v))
  unfold occupied at ht
  rw [H.death,lintegral_smul_measure] at ht
  change _ = ENNReal.ofReal l * ∫⁻ x in openAt v, G x ∂μ.map r
  rw [Measure.restrict_map hr (openAt_meas _),lintegral_map hG hr,H.open_preimage v]
  refine Eq.trans ?_ ht.symm
  apply lintegral_congr_ae
  filter_upwards [H.insert_shift v] with x hx
  simp only [G,E,Equiv.ofBijective_apply,Function.comp_apply,hx]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.energy_match
