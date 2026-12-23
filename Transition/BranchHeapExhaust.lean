import Transition.BranchHeapLabels
import Transition.BranchHeapAverage
import Mathlib.Probability.Martingale.Convergence
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

open Filter
open scoped Topology

def readLabel (t : ℕ → Set Ω) (k : ℕ) (x : Ω) : Fin k → Bool :=
  fun j => decide (x ∈ t j.val)

theorem readLabel_meas (t : ℕ → Set Ω) (ht : ∀ n, MeasurableSet (t n)) (k : ℕ) :
    Measurable (readLabel t k) := by
  apply measurable_pi_lambda
  intro i
  have he : (fun x => readLabel t k x i) = fun x => if x ∈ t i.val then true else false := by
    funext x; by_cases h : x ∈ t i.val <;> simp [readLabel,h]
  rw [he]
  exact Measurable.ite (ht i.val) measurable_const measurable_const

def observation (b : ℕ) (spin : Ω → ℕ → Bool) (t : ℕ → Set Ω) (k : ℕ) (x : Ω) :=
  (readLabel t k x,past b spin k x)

def process (b : ℕ) (hs : Measurable spin) (t : ℕ → Set Ω) (ht : ∀ n, MeasurableSet (t n)) :
    Filtration ℕ m where
  seq := fun k => MeasurableSpace.comap (observation b spin t k) inferInstance
  mono' := by
    intro i j h
    let p : (Fin j → Bool) × History b j → (Fin i → Bool) × History b i :=
      fun z => (fun r => z.1 (Fin.castLE h r),fun r => z.2 (Fin.castLE h r))
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨p ⁻¹' s, (measurable_of_finite p) hs,rfl⟩
  le' := fun k => ((readLabel_meas t ht k).prodMk (past_meas hs b k)).comap_le

theorem total_process (hs : Measurable spin) (hb : 0 < b) (t : ℕ → Set Ω)
    (ht : ∀ n, MeasurableSet (t n)) :
    let m' := ⨆ k, process b hs t ht k
    Measurable[m'] spin ∧ ∀ n, MeasurableSet[m'] (t n) := by
  dsimp only
  have hm (k) : Measurable[⨆ j, process b hs t ht j] (observation b spin t k) :=
    fun _ hg => (le_iSup (process b hs t ht) k) _ ⟨_,hg,rfl⟩
  letI : MeasurableSpace Ω := ⨆ k, process b hs t ht k
  constructor
  · refine measurable_pi_lambda _ fun i => ?_
    let a : Fin (i+1) := ⟨i/b,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
    let j : Fin b := ⟨i%b,Nat.mod_lt _ hb⟩
    let p : (Fin (i+1) → Bool) × History b (i+1) → Bool := fun z => z.2 a j
    have he : (fun x => spin x i) = p ∘ observation b spin t (i+1) := by
      funext x
      simp only [comp_apply,p,observation,past,packet,a,j,Nat.div_add_mod]
    rw [he]
    exact (measurable_of_finite p).comp (hm _)
  intro n
  let p : (Fin (n+1) → Bool) × History b (n+1) → Bool := fun z => z.1 (Fin.last n)
  have he : t n = (p ∘ observation b spin t (n+1)) ⁻¹' {true} := by
    ext x; simp [p,observation,readLabel]
  rw [he]
  exact ((measurable_of_finite p).comp (hm _)) (measurableSet_singleton _)

theorem Law.exhaustion (H : Law b l q μ M spin T) (hb : 0 < b)
    (hf : Integrable f μ) (hF : AEStronglyMeasurable[revealed M spin] f μ) :
    ∃ t : ℕ → Set Ω, (∀ n, MeasurableSet[M.sets] (t n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => historyMean μ (observation b spin t k) f
        (observation b spin t k x)) atTop (𝓝 (f x)) := by
  obtain ⟨t,ht,h⟩ := countable_labels hF.stronglyMeasurable_mk.measurable
  refine ⟨t,ht,?_⟩
  have ht' (n) := H.sub _ (ht n)
  let F := process b H.read t ht'
  have hp := total_process H.read hb t ht'
  have hm : Measurable[⨆ k, F k] (hF.mk f) := h _ hp.1 hp.2
  have he : μ[f|⨆ k, F k] =ᵐ[μ] f := by
    refine (condExp_congr_ae hF.ae_eq_mk).trans ?_
    rw [condExp_of_stronglyMeasurable (iSup_le F.le) hm.stronglyMeasurable
      (hf.congr hF.ae_eq_mk)]
    exact hF.ae_eq_mk.symm
  have hh (k) : (fun x => historyMean μ (observation b spin t k) f
      (observation b spin t k x)) =ᵐ[μ] μ[f|F k] :=
    condExp_of_finite_history _ ((readLabel_meas t ht' k).prodMk (past_meas H.read b k)) f hf
  filter_upwards [tendsto_ae_condExp (μ:=μ) (ℱ:=F) f,he,ae_all_iff.mpr hh] with x hx hx' hx''
  rw [← hx']
  exact hx.congr fun k => (hx'' k).symm

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Law.exhaustion
