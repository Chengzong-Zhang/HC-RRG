import Transition.SmallActivityBlockCost

namespace Transition.Local
open Classical Finset P8Hardcore
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The birth energy is exactly the death Dirichlet form appearing in J.1. -/
theorem forest_death_energy_eq_birth (u : V → ℝ) (hu : ∀ i, 0 < u i)
    (f : State G → ℝ) :
    (∑ X : State G, hardCore G u X *
      ∑ i ∈ X.val, (f X - f (eraseState G X i))^2) = birthEnergy G u f := by
  rw [← death_eq G u hu f]
  unfold mean
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_sum]
  congr 1
  change (∑ i ∈ X.val, deathAt G f i X) = ∑ i, deathAt G f i X
  apply sum_subset (subset_univ X.val)
  intro i _ hi
  simp [deathAt, eraseState_of_absent G i X hi]

end
end Transition.Local

