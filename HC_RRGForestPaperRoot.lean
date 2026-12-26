import HC_RRGForestPinnedLaw
import HC_RRGForestMain
import HC_RRGForestDeathEnergy

namespace Transition.Local
open Classical Finset P8Hardcore SimpleGraph
noncomputable section
private def forestAmbientDefault {n : ℕ} (G : Graph n) : Fintype (State G) := inferInstance
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1200000

/-- Appendix J: a single absolute constant works for every finite forest
and every feasible exterior pinning of a finite forest. -/
theorem finite_forest_gap_with_feasible_pinning :
    ∃ A : ℝ, 0 < A ∧
      (∀ (V : Type) [Fintype V], ∀ G : SimpleGraph V, G.IsAcyclic →
        ∀ u : V → ℝ, (∀ i, 0 < u i ∧ u i ≤ (21 / 20 : ℝ)) → ∀ f : State G → ℝ,
        variance (hardCore G u) f ≤ A *
          (∑ Z : State G, hardCore G u Z *
            ∑ i ∈ Z.val, (f Z - f (eraseState G Z i))^2)) ∧
      (∀ n : ℕ, ∀ G : Graph n, G.IsAcyclic → ∀ B : Finset (Fin n), ∀ X : State G,
        ∀ u : Fin n → ℝ, (∀ i, 0 < u i ∧ u i ≤ (21 / 20 : ℝ)) → ∀ f : State G → ℝ,
        variance (fiberK G (hardCore G u) B X) f ≤
          A * (∑ Z : State (Residual G B X), hardCore (Residual G B X) (fun i => u i.val) Z *
            ∑ i ∈ Z.val, (pinnedObservable G B X f Z -
              pinnedObservable G B X f (eraseState (Residual G B X) Z i))^2)) := by
  obtain ⟨A, hA, hforest⟩ := Green.forest_site_poincare
  refine ⟨A, hA, ?_, ?_⟩
  · intro V _ G hG u hu f
    rw [forest_death_energy_eq_birth G u (fun i => (hu i).1)]
    exact hforest V G hG u hu f
  · intro n G hG B X u hu f
    have hr : (Residual G B X).IsAcyclic :=
      acyclic_inj G _ Subtype.val Subtype.val_injective hG (fun _ _ h => h)
    let F (I : Fintype (State G)) := @variance _ I (fiberK G (hardCore G u) B X) f
    have hp := pinned_full_variance G B X u (fun i => (hu i).1) f
    have hv : F (Small.stateFintype G) =
        @variance _ (Small.stateFintype (Residual G B X))
          (hardCore (Residual G B X) (fun i => u i.val)) (pinnedObservable G B X f) := by
      have he : F (Small.stateFintype G) = F (forestAmbientDefault G) :=
        congrArg F (Subsingleton.elim _ _)
      exact he.trans hp
    change F (Small.stateFintype G) ≤ _
    rw [hv, forest_death_energy_eq_birth (Residual G B X) (fun i => u i.val) (fun i => (hu i.val).1)]
    exact hforest _ _ hr (fun i => u i.val) (fun i => hu i.val) _

end
end Transition.Local


