import Transition.SmallActivityPinnedLaw
import Transition.TreeFieldPinning

namespace Transition.Local
open Classical Finset P8Hardcore SimpleGraph Transition.TreeField
noncomputable section
set_option maxHeartbeats 2400000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

/-- Complete a residual independent set by restoring the pinned occupied exterior. -/
def pinnedObservable (f : State G → ℝ) (Z : State (Residual G B X)) : ℝ :=
  completeObservable G (fixedPart G B X) f (unpin G B X Z)

theorem pinned_unpin_residual (Z : State (Residual G B X)) :
    maskResidual G (fixedPart G B X) (unpin G B X Z) := by
  intro i hi
  have hf : i ∈ freeSet G B X := property_of_mem_map_subtype Z.val hi
  exact (mem_filter.mp hf).2

theorem pinned_complete_free (f : State G → ℝ) (Y : State G)
    (hY : Y ∈ extFiber G B X) :
    completeObservable G (fixedPart G B X) f (freePart G B Y) = f Y := by
  have hr : maskResidual G (fixedPart G B X) (freePart G B Y) := by
    intro i hi
    exact (mem_filter.mp (free_subset G B X hY hi)).2
  have he : maskComplete G (fixedPart G B X) (freePart G B Y) hr = Y := by
    apply Subtype.ext
    ext i
    have hm := congrArg (fun S : Finset (Fin n) => i ∈ S) (fixed_union G B X hY)
    simpa only [maskComplete, mem_union] using (Iff.of_eq hm)
  simp [completeObservable, hr, he]

/-- The whole pinned observable, not merely the occupied interior set,
has the law of its completion on the induced residual graph. -/
theorem pinned_full_moment (u : Fin n → ℝ) (hu : ∀ i, 0 < u i)
    (f : State G → ℝ) :
    mean (fiberK G (hardCore G u) B X) f =
      @mean _ (Small.stateFintype (Residual G B X))
        (hardCore (Residual G B X) (fun i => u i.val)) (pinnedObservable G B X f) := by
  have he : mean (fiberK G (hardCore G u) B X) f =
      mean (fiberK G (hardCore G u) B X)
        (fun Y => completeObservable G (fixedPart G B X) f (freePart G B Y)) := by
    unfold mean
    refine sum_congr rfl fun Y _ => ?_
    by_cases hY : Y ∈ extFiber G B X
    · change fiberK G (hardCore G u) B X Y * f Y = _ *
        completeObservable G (fixedPart G B X) f (freePart G B Y)
      rw [pinned_complete_free G B X f Y hY]
    · simp [fiberK, hY]
  calc
    _ = _ := he
    _ = @mean _ (Small.stateFintype (Residual G B X))
        (hardCore (Residual G B X) (fun i => u i.val))
        (fun Z => completeObservable G (fixedPart G B X) f (unpin G B X Z)) :=
          pinned_law G B X u hu _
    _ = _ := rfl
theorem pinned_full_variance (u : Fin n → ℝ) (hu : ∀ i, 0 < u i)
    (f : State G → ℝ) :
    variance (fiberK G (hardCore G u) B X) f =
      @variance _ (Small.stateFintype (Residual G B X))
        (hardCore (Residual G B X) (fun i => u i.val)) (pinnedObservable G B X f) := by
  have hm := pinned_full_moment G B X u hu f
  unfold variance
  rw [hm, pinned_full_moment G B X u hu]
  unfold mean
  refine sum_congr rfl fun Z _ => ?_
  have hr := pinned_unpin_residual G B X Z
  simp [pinnedObservable, completeObservable, hr]

end
end Transition.Local




