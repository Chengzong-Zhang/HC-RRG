import HC_RRGForestSplitErase

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
variable {S : Type} [Fintype S]

/-- Jensen's quadratic inequality for a finite probability law. -/
theorem forest_mean_sq_le (p : S → ℝ) (hp : IsProbability p) (g : S → ℝ) :
    (mean p g)^2 ≤ mean p (fun x => (g x)^2) := by
  have hv : 0 ≤ variance p g := by
    unfold variance mean
    exact sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
  rw [Small.center_norm hp] at hv
  change 0 ≤ mean p (fun x => (g x)^2) - (mean p g)^2 at hv
  linarith

end
end Transition.Green
