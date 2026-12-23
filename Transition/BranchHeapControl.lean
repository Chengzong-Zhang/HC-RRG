import Transition.BranchHeapResidual
import Transition.BranchHeapAmplitude
import Transition.BranchHeapStep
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


def TraceBound (b : ℕ) (μ : Measure Ω) (M : Labels Ω) (spin : Ω → ℕ → Bool)
    (T : ℕ → Ω → Ω) (R : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Measurable f → MemLp f 2 μ →
    AEStronglyMeasurable[revealed M spin] f μ →
    (∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0) →
    (∫⁻ x in vacant b spin, ENNReal.ofReal ((f x)^2) ∂μ) ≤
      ENNReal.ofReal R * dirichlet μ spin T f

structure Params (b : ℕ) (q l : ℝ) : Prop where
  big : 128*exp 32 ≤ (b:ℝ)
  pos : 0 < l
  bounded : l ≤ 2
  lower : 0 < q
  upper : q < 1
  fixed : l*(1-q)^(b+1) = q

theorem Law.trace_coarse (H : Law b l q μ M spin T) (p : Params b q l) :
    TraceBound b μ M spin T 4 := by
  intro f hf hf₂ hF hc
  rw [ENNReal.ofReal_ofNat]
  exact le_trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    (H.gap hf hf₂ p.big p.pos.le p.bounded p.lower p.upper p.fixed hc hF)

theorem moment_le_cost {d : ℝ≥0∞} {C : ℝ} (hd : d ≠ ∞) (hc : 0 ≤ C)
    (hf : Measurable f) (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ ENNReal.ofReal C*d) :
    moment μ f ≤ C*d.toReal := by
  unfold moment
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (hf.pow_const 2).aestronglyMeasurable]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht

theorem D_eq (hf : Measurable f) (v : ℕ) (ht : Measurable (T v)) :
    D μ spin T f v = (birth μ spin T f v).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
    ((hf.sub (hf.comp ht)).pow_const 2).aestronglyMeasurable

theorem sum_real_le {I : Type} [Fintype I] {a : I → ℝ≥0∞} {d : ℝ≥0∞}
    (hd : d ≠ ∞) (ha : ∑ i, a i ≤ d) :
    ∑ i, (a i).toReal ≤ d.toReal := by
  have h := ENNReal.toReal_mono hd ha
  rwa [ENNReal.toReal_sum (fun i hi => ne_top_of_le_ne_top hd
    ((single_le_sum (f:=a) (fun _ _ => zero_le _) hi).trans ha))] at h

theorem Layer.control (H : Layer b l q μ M spin T e) (p : Params b q l)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hF : AEStronglyMeasurable[revealed M spin] f μ)
    (i : Fin b) (hd : branchCost μ spin T (e i) f ≠ ∞)
    (hc : TraceBound b (μ.restrict (slice spin i.val false)) (outside μ T (e i))
      (subspin spin (e i)) (T ∘ e i) R) :
    μ.real Set.univ * BranchCube.expect b q (cost q (rms b μ spin f) i) ≤
      (1+δ)*(birth μ spin T f i.val).toReal +
        2*(1+1/δ)*(4*q+l*R)*(branchCost μ spin T (e i) f).toReal := by
  let ν := μ.restrict (slice spin i.val false)
  let u := remainder μ T (e i) f
  let A := vacant b (subspin spin (e i))
  have hu : MemLp u 2 ν := (remainder_mem _ hf₂).restrict _
  have hm : Measurable u := remainder_meas _ hf
  have hh := (H.below i).gap hm hu p.big p.pos.le p.bounded p.lower p.upper p.fixed
    (fun _ h => H.center i hf₂ h) (H.remainder_ae i hF)
  have hv := hc u hm hu (H.remainder_ae i hF) (fun _ h => H.center i hf₂ h)
  have hx := remainder_cost (μ:=μ) (spin:=spin) (T:=T) (f:=f) (e i) (slice spin i.val false)
  have ha : moment (ν.restrict A) u ≤ R*(branchCost μ spin T (e i) f).toReal :=
    moment_le_cost hd hR hm (hv.trans (mul_le_mul_left' hx _))
  have h₀ : moment ν u ≤ 4*(branchCost μ spin T (e i) f).toReal := by
    apply moment_le_cost hd (by norm_num) hm
    rw [ENNReal.ofReal_ofNat]
    exact hh.trans (mul_le_mul_left' hx _)
  have hh' := H.amp_bound i p.pos p.lower.le p.upper hδ hf hf₂
    (project_meas (μ:=μ) (T:=T) (f:=f) (e i)) ((project_mem _ hf₂).restrict _)
  rw [← D_eq hf i.val (H.toggle i.val)]
  refine hh'.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (2*(1+1/δ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left ha p.pos.le)
    (mul_le_mul_of_nonneg_left h₀ p.lower.le)).trans_eq ?_
  ring

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.control
