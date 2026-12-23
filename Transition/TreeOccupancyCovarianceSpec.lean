import Transition.TreeFieldMask

namespace Transition.TreeField

open Classical P8Hardcore
open scoped BigOperators

noncomputable section

/-- Operator bound for the normalized occupied-spin covariances of a finite
hard-core law. Spins pinned by a zero field have vanishing contribution. -/
def OccupancyCovarianceBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V → ℝ) (C : ℝ) : Prop :=
  ∀ f : State G → ℝ,
    let μ := hardCore G u
    (∑ i, let p := mean μ (maskOccupied G i)
      let c := mean μ (fun X => f X * maskOccupied G i X) - mean μ f * p
      c^2 / (p * (1 - p))) ≤ C * variance μ f

end

end Transition.TreeField
