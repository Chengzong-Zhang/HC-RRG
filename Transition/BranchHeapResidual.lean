import Transition.BranchHeapExterior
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


def project (μ : Measure Ω) (T : ℕ → Ω → Ω) (p : ℕ → ℕ) (f : Ω → ℝ) :=
  μ[f|(outside μ T p).sets]

def remainder (μ : Measure Ω) (T : ℕ → Ω → Ω) (p : ℕ → ℕ) (f : Ω → ℝ) :=
  f-project μ T p f

theorem project_meas (p : ℕ → ℕ) : Measurable[(outside μ T p).sets] (project μ T p f) :=
  stronglyMeasurable_condExp.measurable

theorem project_mem (p : ℕ → ℕ) (hf : MemLp f 2 μ) :
    MemLp (project μ T p f) 2 μ := hf.condExp

theorem remainder_meas (p : ℕ → ℕ) (hf : Measurable f) :
    Measurable (remainder μ T p f) :=
  hf.sub ((project_meas p).mono (outside_sub _ _ _) le_rfl)

theorem remainder_mem (p : ℕ → ℕ) (hf : MemLp f 2 μ) :
    MemLp (remainder μ T p f) 2 μ := hf.sub (project_mem p hf)

theorem remainder_center (p : ℕ → ℕ) (hf : MemLp f 2 μ)
    (hS : MeasurableSet[(outside μ T p).sets] S) :
    (∫ x in S, remainder μ T p f x ∂μ) = 0 := by
  have h := hf.integrable (by norm_num)
  simp only [remainder,Pi.sub_apply,project]
  rw [integral_sub h.restrict integrable_condExp.restrict,
    setIntegral_condExp (outside_sub _ _ _) h hS,sub_self]

theorem Layer.center (H : Layer b l q μ M spin T e) (i : Fin b) (hf : MemLp f 2 μ)
    (hS : MeasurableSet[(outside μ T (e i)).sets] S) :
    (∫ x in S, remainder μ T (e i) f x ∂μ.restrict (slice spin i.val false)) = 0 := by
  rw [Measure.restrict_restrict ((outside_sub _ _ _) _ hS)]
  exact remainder_center _ hf (hS.inter (H.slice_outside i))

theorem Layer.remainder_ae (H : Layer b l q μ M spin T e) (i : Fin b)
    (hF : AEStronglyMeasurable[revealed M spin] f μ) :
    AEStronglyMeasurable[revealed (outside μ T (e i)) (subspin spin (e i))]
      (remainder μ T (e i) f) (μ.restrict (slice spin i.val false)) := by
  refine ((hF.mono (H.reveal_below i)).sub ?_).restrict
  exact (project_meas _).stronglyMeasurable.aestronglyMeasurable.mono le_sup_left

def branchCost (μ : Measure Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω)
    (p : ℕ → ℕ) (f : Ω → ℝ) := ∑' v, birth μ spin T f (p v)

theorem remainder_cost (p : ℕ → ℕ) (S : Set Ω) :
    dirichlet (μ.restrict S) (subspin spin p) (T ∘ p) (remainder μ T p f) ≤
      branchCost μ spin T p f := by
  refine ENNReal.tsum_le_tsum fun v => ?_
  unfold birth
  refine le_trans (lintegral_mono'
    (Measure.restrict_mono (Set.Subset.refl _) (show μ.restrict S ≤ μ from Measure.restrict_le_self)) le_rfl) ?_
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (outside_eq (μ:=μ) (T:=T) p (project_meas (f:=f) p) v)] with x hx
  simp only [remainder,Pi.sub_apply,comp_apply,hx,sub_sub_sub_cancel_right]

theorem Layer.branch_total (H : Layer b l q μ M spin T e) (f : Ω → ℝ) :
    (∑ i, branchCost μ spin T (e i) f) ≤ dirichlet μ spin T f := by
  have hi : Injective (fun p : Fin b × ℕ => e p.1 p.2) := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    have he : ((i,some v) : Fin b × Option ℕ) = (j,some w) := H.split.1 h
    simpa using he
  have ht := ENNReal.tsum_comp_le_tsum_of_injective hi (birth μ spin T f)
  rw [ENNReal.tsum_prod',tsum_fintype] at ht
  exact ht

theorem root_total (f : Ω → ℝ) :
    (∑ i : Fin b, birth μ spin T f i.val) ≤ dirichlet μ spin T f := by
  rw [← tsum_fintype]
  exact ENNReal.tsum_comp_le_tsum_of_injective Fin.val_injective _

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.remainder_cost
#print axioms Transition.BranchHeap.Layer.remainder_ae
