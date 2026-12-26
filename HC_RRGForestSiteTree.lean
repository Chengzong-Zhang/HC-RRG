import HC_RRGForestSiteLift
import Transition.TreeCovarianceFromSchedule

namespace Transition.TreeField
open Classical P8Hardcore
noncomputable section
attribute [local instance high] Small.stateFintype

/-- Uniform heterogeneous-activity Poincaré inequality on nonempty trees. -/
theorem siteTree_poincare_uniform :
    ∃ A : ℝ, 0 < A ∧ ∀ (V : Type) [Fintype V], ∀ G : SimpleGraph V, G.IsTree →
      ∀ o : V, ∀ z : V → ℝ, (∀ i, 0 < z i ∧ z i ≤ (21 / 20 : ℝ)) →
      ∀ f : State G → ℝ, variance (hardCore G z) f ≤ A * birthEnergy G z f := by
  obtain ⟨C, hC, hcov⟩ := tree_occupancyCovariance_uniform
  obtain ⟨K, hK, hP⟩ := Local.forest_poincare_uniform
    (by norm_num : (0 : ℝ) < 19 / 20) (by norm_num)
  refine ⟨Real.exp (C * 2) * K, by positivity, ?_⟩
  intro V _ G ht o z hz f
  have hcap : (21 / 20 : ℝ) ≤ (19 / 20) * Real.exp 2 := by
    have he := Real.add_one_le_exp (2 : ℝ)
    nlinarith
  exact siteAnnealed_birth_poincare G z (fun i => (hz i).1)
    (fun i => (hz i).2.trans hcap) hK (hcov V G ht o) (hP V G ht.2) f

end
end Transition.TreeField

