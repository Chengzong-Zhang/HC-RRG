import Transition.BranchHeapDB
import Mathlib.MeasureTheory.Function.L2Space
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


theorem finite_integrable {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (obs : Ω → K) (ho : Measurable obs) (hf : Integrable f μ) (g : K → ℝ) :
    Integrable (fun x => g (obs x)*f x) μ := by
  have he : (fun x => g (obs x)*f x) = fun x =>
      ∑ i : K, g i * (historyAtom obs i).indicator f x := by
    funext x
    simp only [historyAtom,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,mul_ite,mul_zero]
    rw [sum_ite_eq]
    simp
  rw [he]
  exact integrable_finset_sum _ fun i _ => (hf.indicator (show MeasurableSet (historyAtom obs i)
    from ho (measurableSet_singleton i))).const_mul _

theorem legal_meas (hs : Measurable spin) (b v : ℕ) :
    MeasurableSet (legal b spin v) := by
  have h (u : ℕ) : MeasurableSet {x | spin x u = false} :=
    ((measurable_pi_apply u).comp hs) (measurableSet_singleton _)
  refine (h v).inter (MeasurableSet.inter ?_ ((packet_meas hs b (v+1))
    (measurableSet_singleton (fun _ => false))))
  change MeasurableSet {x | ∀ u, ∀ j : Fin b, b*(u+1)+j.val = v → spin x u = false}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => h u

theorem cancel (hb : 0 < b) (l q : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] (spin : Ω → ℕ → Bool)
    (f : Ω → ℝ) (k : ℕ) (i : Fin b) (x : Ω) :
    let v := b*k+i.val
    let g := fun z => (1-q)*grad b μ spin f k i z*f z
    coeff q (spin x v)*grad b μ spin f k i x*f x -
      penalty b l q (childGrad b μ spin f k i (past b spin (v+1) x)) (packet b spin (v+1) x)*f x =
      (occupied spin v).indicator g x - l*(legal b spin v).indicator g x := by
  dsimp only
  rw [childGrad_eq hb]
  by_cases ho : spin x (b*k+i.val) = true
  · simp [coeff,ho,occupied,legal,Set.indicator,penalty]
  have hv := Bool.eq_false_iff.mpr ho
  by_cases h : free (past b spin k x)
  · have hp := parent_vacant (i:=i) hb h
    simp only [occupied,legal,Set.indicator,Set.mem_setOf_eq,penalty,coeff,hv,
      Bool.false_eq_true,if_false,true_and]
    simp only [and_iff_right hp]
    split <;> ring
  simp [coeff,hv,occupied,legal,Set.indicator,penalty,grad,gradAt,h]

def D (μ : Measure Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (f : Ω → ℝ) (v : ℕ) :=
  ∫ x in occupied spin v, (f x-f (T v x))^2 ∂μ

theorem death_estimate (hs : Measurable spin) {v : ℕ} (ht : Measurable (T v))
    (hl : 0 ≤ l) (hf : Measurable f) (hf₂ : MemLp f 2 μ) {G : Ω → ℝ}
    (hG : Measurable G) (hg : Integrable (fun x => G x*f x) μ)
    (hg₂ : Integrable (fun x => (G x)^2) μ)
    (hi : ∀ᵐ x ∂μ, G (T v x) = G x)
    (hd : (μ.restrict (occupied spin v)).map (T v) =
      ENNReal.ofReal l • μ.restrict (legal b spin v)) :
    (∫ x in occupied spin v, G x*f x ∂μ) - l*(∫ x in legal b spin v, G x*f x ∂μ) ≤
      (∫ x in occupied spin v, (G x)^2 ∂μ)/4 + D μ spin T f v := by
  let ν := μ.restrict (occupied spin v)
  have hgm := (hG.mul hf).aestronglyMeasurable (μ:=ν.map (T v))
  have hgi : Integrable (fun x => G x * f x) (ν.map (T v)) := by
    unfold ν
    rw [hd]
    exact hg.restrict.smul_measure ENNReal.ofReal_ne_top
  have he := integral_map ht.aemeasurable hgm
  unfold ν at he
  rw [hd,integral_smul_measure,ENNReal.toReal_ofReal hl,smul_eq_mul] at he
  have hf' : MemLp (f ∘ T v) 2 ν := by
    apply MemLp.comp_of_map
    · unfold ν
      rw [hd]
      exact (hf₂.restrict _).smul_measure ENNReal.ofReal_ne_top
    · exact ht.aemeasurable
  have hsq : Integrable (fun x => (f x - f (T v x))^2) ν :=
    ((hf₂.restrict _).sub hf').integrable_sq
  have hj : Integrable (fun x => G (T v x)*f (T v x)) (μ.restrict (occupied spin v)) :=
    hgi.comp_measurable ht
  rw [he,← integral_sub hg.restrict hj,D,← integral_div,
    ← integral_add (hg₂.restrict.div_const _) hsq]
  apply integral_mono_ae (hg.restrict.sub (hgi.comp_measurable ht)) ((hg₂.restrict.div_const _).add hsq)
  filter_upwards [ae_restrict_of_ae hi] with x hx
  change G x*f x - G (T v x)*f (T v x) ≤ (G x)^2/4 + (f x-f (T v x))^2
  rw [hx]
  linarith only [sq_nonneg (G x-2*(f x-f (T v x)))]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.death_estimate
