import Transition.SmallActivityGreenProduct
import Transition.SmallActivityVariance

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B C : Finset V}

theorem forest_cov_self_eq_variance (u : V → ℝ) (hu : ∀ i, 0 ≤ u i)
    (f : State G → ℝ) : cov G u f f = variance (hardCore G u) f := by
  rw [Small.center_norm (hc_prob G u hu)]
  simp only [cov, normSq, pow_two]

/-- Exact variance decomposition across two graph components. -/
theorem forest_split_variance (s : Split G B C) (u : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (f : State G → ℝ) :
    variance (hardCore G u) f =
      variance (hardCore (blockGraph G B) (u ∘ Subtype.val)) (avgC u s f) +
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val))
        (fun X => variance (hardCore (blockGraph G C) (u ∘ Subtype.val))
          (fun Y => f (glue s X Y))) := by
  rw [← forest_cov_self_eq_variance u hu f, product_cov u s f f]
  rw [forest_cov_self_eq_variance (u ∘ Subtype.val) (fun i => hu i.val)]
  congr 1
  apply congrArg (mean _)
  funext X
  exact forest_cov_self_eq_variance (u ∘ Subtype.val) (fun i => hu i.val) _

end
end Transition.Green
