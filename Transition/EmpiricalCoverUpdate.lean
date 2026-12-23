import Transition.RateSingleSite
import Transition.EmpiricalTest
import Transition.SmallActivityBridge

namespace Transition.Empirical
open Classical P8Hardcore Finset Band Small
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance high] Small.stateFintype

variable {V : Type} {d n : ℕ} {G : Graph n} {N : V → Fin d → V}
variable {π : V → Fin n} (hπ : Covers N G π)

def coverSpin (π : V → Fin n) (X : State G) (v : V) : Bool := decide (π v ∈ X.val)

include hπ in
theorem cover_available (X : State G) (v : V) :
    Band.available N v (coverSpin π X) ↔ Available G (eraseState G X (π v)) (π v) := by
  rw [available_after_clear]
  simp only [Band.available,coverSpin,decide_eq_false_iff_not]
  refine ⟨fun h j hj => ?_,fun h i => h _ (hπ.adj v i)⟩
  obtain ⟨i,rfl⟩ := hπ.onto v j hj
  exact h i

include hπ in
theorem cover_resample_eq {z : ℝ} (hz : 0 < z) (v : V) (X : State G)
    (S : Finset V) (F : (↑S → Bool) → ℝ)
    (hinj : ∀ w ∈ S, π w = π v → w = v) :
    Band.resample N z v (F ∘ readSpin S) (coverSpin π X) =
      step (siteKernel G (fun _ => z) (π v)) (fun Y => F (readSpin S (coverSpin π Y))) X := by
  have hclear : readSpin S (Function.update (coverSpin π X) v false) =
      readSpin S (coverSpin π (eraseState G X (π v))) := by
    funext w
    by_cases h : w.val = v
    · change Function.update (coverSpin π X) v false w.val =
        decide (π w.val ∈ (eraseState G X (π v)).val)
      rw [h,Function.update_self]
      simp [eraseState]
    · simpa [readSpin,Function.update_of_ne h,coverSpin] using
        (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
          (eraseState_mem_of_ne G X (fun he => h (hinj w.val w.property he))).symm) :
          decide (π w.val ∈ X.val) = decide (π w.val ∈ (eraseState G X (π v)).val))
  have hfill : readSpin S (Function.update (coverSpin π X) v
      (decide (Band.available N v (coverSpin π X)))) =
      readSpin S (coverSpin π (occupyIfAvailable G X (π v))) := by
    funext w
    by_cases h : w.val = v
    · change Function.update (coverSpin π X) v (decide (Band.available N v (coverSpin π X))) w.val =
        decide (π w.val ∈ (occupyIfAvailable G X (π v)).val)
      rw [h,Function.update_self]
      exact Bool.eq_iff_iff.mpr (by
        simpa only [decide_eq_true_eq,occupyIfAvailable_mem] using cover_available hπ X v)
    · simpa [readSpin,Function.update_of_ne h,coverSpin] using
        (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
          (occupyIfAvailable_mem_of_ne G X (fun he => h (hinj w.val w.property he))).symm) :
          decide (π w.val ∈ X.val) = decide (π w.val ∈ (occupyIfAvailable G X (π v)).val))
  rw [Band.resample,Function.comp_apply,Function.comp_apply,hclear,hfill,
    site_step_eq_common_coin G z hz]

end
end Transition.Empirical

#print axioms Transition.Empirical.cover_resample_eq
