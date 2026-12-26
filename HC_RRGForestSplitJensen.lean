import HC_RRGForestMeanSquare

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B C : Finset V}

/-- Averaging over one component contracts each death gradient in the other. -/
theorem forest_avgC_death_le (s : Split G B C) (u : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (f : State G → ℝ)
    (X : State (blockGraph G B)) (i : ↥B) :
    deathAt (blockGraph G B) (avgC u s f) i X ≤
      mean (hardCore (blockGraph G C) (u ∘ Subtype.val))
        (fun Y => deathAt G f i.val (glue s X Y)) := by
  let p := hardCore (blockGraph G C) (u ∘ Subtype.val)
  have hp : IsProbability p := hc_prob (blockGraph G C) _ (fun i => hu i.val)
  have he : avgC u s f X - avgC u s f (eraseState (blockGraph G B) X i) =
      mean p (fun Y => f (glue s X Y) - f (glue s (eraseState (blockGraph G B) X i) Y)) := by
    simp only [avgC, p, mean, mul_sub, sum_sub_distrib]
  unfold deathAt
  rw [he]
  have h := forest_mean_sq_le p hp (fun Y =>
    f (glue s X Y) - f (glue s (eraseState (blockGraph G B) X i) Y))
  simpa only [← forest_glue_erase s X] using h

end
end Transition.Green

