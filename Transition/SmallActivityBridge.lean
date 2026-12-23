import Transition.SmallActivityCoupling
namespace Transition.Small
open P8Hardcore
noncomputable section
open Classical
def stateFintype {V : Type} [Fintype V] (G : SimpleGraph V) : Fintype (State G) :=
  inferInstance
variable {n : ℕ} (G : Graph n)
theorem stateFintype_eq : (inferInstance : Fintype (State G)) = stateFintype G :=
  Subsingleton.elim _ _
theorem gap_bridge (z : ℝ) : gap G z =
    @spectralGap _ (stateFintype G) (law G z) (heatBath G z) :=
  congrArg (fun S => @spectralGap _ S (law G z) (heatBath G z)) (stateFintype_eq G)
theorem dist_bridge (z : ℝ) (t : ℕ) (X : State G) : distAt G z t X =
    @totalVariation _ (stateFintype G)
      ((@evolve _ (stateFintype G) (heatBath G z))^[t] (pointMass X)) (law G z) :=
  congrArg (fun S => @totalVariation _ S
    ((@evolve _ S (heatBath G z))^[t] (pointMass X)) (law G z)) (stateFintype_eq G)
theorem first_bridge (z ε : ℝ) (t : ℕ) : First G z ε t ↔
    (@Hit _ (stateFintype G) (law G z) (heatBath G z) ε t ∧
    ∀ u < t, ¬ @Hit _ (stateFintype G) (law G z) (heatBath G z) ε u) := by
  exact Iff.of_eq (congrArg (fun S => @Hit _ S (law G z) (heatBath G z) ε t ∧
    ∀ u < t, ¬ @Hit _ S (law G z) (heatBath G z) ε u) (stateFintype_eq G))
end
end Transition.Small
