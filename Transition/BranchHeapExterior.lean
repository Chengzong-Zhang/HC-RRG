import Transition.BranchHeapMask
import Transition.SmallActivityBridgeFamilyLabels
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


variable {e : Fin b → ℕ → ℕ}

def outside (μ : Measure Ω) (T : ℕ → Ω → Ω) (p : ℕ → ℕ) : Labels Ω where
  sets := {
    MeasurableSet' := fun S => MeasurableSet S ∧ ∀ v, ∀ᵐ x ∂μ, T (p v) x ∈ S ↔ x ∈ S
    measurableSet_empty := ⟨MeasurableSet.empty,fun _ => Filter.Eventually.of_forall fun _ => Iff.rfl⟩
    measurableSet_compl := fun _ h => ⟨h.1.compl, fun i =>
      (h.2 i).mono fun _ he => not_congr he⟩
    measurableSet_iUnion := by
      intro f hf
      refine ⟨MeasurableSet.iUnion fun i => (hf i).1,fun i => ?_⟩
      filter_upwards [ae_all_iff.mpr (fun j => (hf j).2 i)] with t ht
      simp only [Set.mem_iUnion]
      exact exists_congr ht
  }

theorem outside_sub (μ : Measure Ω) (T : ℕ → Ω → Ω) (p : ℕ → ℕ) :
    (outside μ T p).sets ≤ m := fun _ h => h.1

theorem outside_eq (p : ℕ → ℕ) (hf : Measurable[(outside μ T p).sets] f) (v : ℕ) :
    ∀ᵐ x ∂μ, f (T (p v) x) = f x := by
  have h (r : ℚ) : ∀ᵐ x ∂μ, f (T (p v) x) < (r:ℝ) ↔ f x < (r:ℝ) :=
    (hf (show MeasurableSet (Set.Iio (r:ℝ)) from measurableSet_Iio)).2 v
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply le_antisymm <;> by_contra! he
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
    exact not_le_of_gt hr' ((hx r).mpr hr).le
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
  exact not_le_of_gt hr' ((hx r).mp hr).le

def subspin (spin : Ω → ℕ → Bool) (p : ℕ → ℕ) (x : Ω) (v : ℕ) := spin x (p v)

theorem Layer.ne_root (H : Layer b l q μ M spin T e) (i j : Fin b) (v : ℕ) :
    j.val ≠ e i v := by
  intro h
  have he : ((j,none) : Fin b × Option ℕ) = (i,some v) := H.split.1 h
  cases he

theorem Layer.root_outside (H : Layer b l q μ M spin T e) (i j : Fin b) :
    Measurable[(outside μ T (e i)).sets] (fun x => spin x j.val) := by
  intro S hS
  refine ⟨((measurable_pi_apply _).comp H.read) hS,fun v => ?_⟩
  filter_upwards [H.untouched (e i v)] with x hx
  exact iff_of_eq (congrArg (· ∈ S) (hx _ (H.ne_root i j v)))

theorem Layer.slice_outside (H : Layer b l q μ M spin T e) (i : Fin b) :
    MeasurableSet[(outside μ T (e i)).sets] (slice spin i.val false) :=
  H.root_outside i i (measurableSet_singleton false)

theorem Layer.below (H : Layer b l q μ M spin T e) (i : Fin b) :
    Law b l q (μ.restrict (slice spin i.val false)) (outside μ T (e i))
      (subspin spin (e i)) (T ∘ e i) :=
  H.first_labels i _ (slice_meas H.read _ _) (H.slice_outside i).2 (fun _ h => h)
    _ (outside_sub _ _ _) (fun _ h => h.2)

theorem Layer.reveal_below (H : Layer b l q μ M spin T e) (i : Fin b) :
    revealed M spin ≤ revealed (outside μ T (e i)) (subspin spin (e i)) := by
  let X : Labels Ω := ⟨revealed (outside μ T (e i)) (subspin spin (e i))⟩
  have hl : (outside μ T (e i)).sets ≤ X.sets := le_sup_left
  refine sup_le (le_trans (show M.sets ≤ (outside μ T (e i)).sets from
    fun S h => ⟨H.sub _ h,fun v => H.inv _ h _⟩) hl) ?_
  suffices Measurable[X.sets] spin from this.comap_le
  have he (w : ℕ) : Measurable[X.sets] (fun x => spin x w) := by
    by_cases h : ∃ v, e i v = w
    · obtain ⟨v,rfl⟩ := h
      have hm : Measurable[X.sets] (subspin spin (e i)) := fun _ hg =>
        (show MeasurableSpace.comap (subspin spin (e i)) inferInstance ≤ X.sets from le_sup_right)
          _ ⟨_,hg,rfl⟩
      exact (measurable_pi_apply v).comp hm
    intro S hS
    apply hl
    refine ⟨((measurable_pi_apply w).comp H.read) hS,fun v => ?_⟩
    filter_upwards [H.untouched (e i v)] with x hx
    exact iff_of_eq (congrArg (· ∈ S) (hx _ (fun h' => h ⟨v,h'.symm⟩)))
  letI := X.sets
  exact measurable_pi_lambda _ he

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.reveal_below
