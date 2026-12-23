import Transition.RateSingleSite
import Mathlib.MeasureTheory.Constructions.Cylinders

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {l : ℝ}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

def CylinderSite (N : V → Fin d → V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∀ (i : V) (S : Finset V) (F : (↑S → Bool) → ℝ), (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
    (∫ s, F (readSpin S s) ∂ν) = ∫ s, resample N l i (F ∘ readSpin S) s ∂ν

def setRoot (i : V) (b : (V → Bool) → Bool) (s : V → Bool) :=
  Function.update s i (b s)

theorem setRoot_measurable (i : V) {b : (V → Bool) → Bool} (hb : Measurable b) :
    Measurable (setRoot i b) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j
    simp only [setRoot,Function.update_self]
    exact hb
  · simp only [setRoot,Function.update_of_ne hj]
    exact measurable_pi_apply _

theorem free_measurable (N : V → Fin d → V) (i : V) :
    Measurable (fun s => decide (available N i s)) := by
  let r := fun s : V → Bool => fun j => s (N i j)
  have hr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he : (fun s => decide (available N i s)) =
      (fun z : Fin d → Bool => decide (∀ j, z j = false)) ∘ r := by
    funext s
    by_cases h : available N i s
    · simp only [decide_eq_true h,Function.comp_apply]
      symm
      exact decide_eq_true (show ∀ j, r s j = false from h)
    · simp only [decide_eq_false h,Function.comp_apply]
      symm
      exact decide_eq_false (show ¬∀ j, r s j = false from h)
  rw [he]
  exact (measurable_of_countable _).comp hr

def stepLaw (N : V → Fin d → V) (l : ℝ) (i : V) (ν : Measure (V → Bool)) :=
  ENNReal.ofReal (1-l/(1+l)) • ν.map (setRoot i (fun _ => false)) +
    ENNReal.ofReal (l/(1+l)) • ν.map (setRoot i (fun s => decide (available N i s)))

instance finiteStepLaw (N : V → Fin d → V) (l : ℝ) (i : V)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] : IsFiniteMeasure (stepLaw N l i ν) := by
  letI := Measure.smul_finite (ν.map (setRoot i (fun _ => false)))
    (show ENNReal.ofReal (1-l/(1+l)) ≠ ⊤ from ENNReal.ofReal_ne_top)
  letI := Measure.smul_finite (ν.map (setRoot i (fun s => decide (available N i s))))
    (show ENNReal.ofReal (l/(1+l)) ≠ ⊤ from ENNReal.ofReal_ne_top)
  unfold stepLaw
  infer_instance

theorem update_integral (hl : 0 ≤ l) (N : V → Fin d → V) (i : V)
    (f : (V → Bool) → ℝ) (hf : Measurable f) (hb : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    (∫ s, f s ∂stepLaw N l i ν) = ∫ s, resample N l i f s ∂ν := by
  have hi (μ : Measure (V → Bool)) [IsFiniteMeasure μ] : Integrable f μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb s).1]; exact (hb s).2
  have ha : 0 ≤ 1-l/(1+l) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have ht : 0 ≤ l/(1+l) := by positivity
  have h₀ := setRoot_measurable i (b:=fun _ => false) measurable_const
  have h₁ := setRoot_measurable i (free_measurable N i)
  letI := Measure.smul_finite (ν.map (setRoot i (fun _ => false)))
    (show ENNReal.ofReal (1-l/(1+l)) ≠ ⊤ from ENNReal.ofReal_ne_top)
  letI := Measure.smul_finite (ν.map (setRoot i (fun s => decide (available N i s))))
    (show ENNReal.ofReal (l/(1+l)) ≠ ⊤ from ENNReal.ofReal_ne_top)
  unfold stepLaw resample
  rw [integral_add_measure (hi _) (hi _),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal ht,
    integral_map h₀.aemeasurable hf.aestronglyMeasurable,
    integral_map h₁.aemeasurable hf.aestronglyMeasurable,smul_eq_mul,smul_eq_mul,
    integral_add,integral_const_mul,integral_const_mul]
  · rfl
  · exact ((hi (ν.map (setRoot i (fun _ => false)))).comp_measurable h₀).const_mul _
  · exact ((hi (ν.map (setRoot i (fun s => decide (available N i s))))).comp_measurable h₁).const_mul _

theorem CylinderSite.step_eq (h : CylinderSite N ν l) (hl : 0 ≤ l) (i : V) :
    ν = stepLaw N l i ν := by
  have he (E : Set (V → Bool)) (hE : E ∈ measurableCylinders (fun _ : V => Bool)) :
      ν E = stepLaw N l i ν E := by
    have hm := MeasurableSet.of_mem_measurableCylinders hE
    let F := E.indicator (fun _ => (1:ℝ))
    have hb (s) : 0 ≤ F s ∧ F s ≤ 1 := by unfold F Set.indicator; split <;> norm_num
    have hh : (∫ s, F s ∂ν) = ∫ s, F s ∂stepLaw N l i ν := by
      rw [update_integral hl N i F (measurable_const.indicator hm) hb]
      obtain ⟨S,A,_,rfl⟩ := (mem_measurableCylinders _).mp hE
      exact h i S (A.indicator (fun _ => (1:ℝ))) (fun x => by
        unfold Set.indicator; split <;> norm_num)
    unfold F at hh
    rw [integral_indicator hm,integral_indicator hm,setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh
  exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders he (he _ (univ_mem_measurableCylinders _))

theorem CylinderSite.single (h : CylinderSite N ν l) (hl : 0 ≤ l) : SingleSite N ν l := by
  intro i f hf hb
  exact (congrArg (fun μ => ∫ s, f s ∂μ) (h.step_eq hl i)).trans (update_integral hl N i f hf hb)

end
end Transition.Band
#print axioms Transition.Band.CylinderSite.single
