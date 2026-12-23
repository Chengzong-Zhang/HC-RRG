import Transition.RelaxedThin
namespace Transition.Relaxed
open Finset P8Hardcore
noncomputable section
open Classical
variable {n : ℕ} (G : Graph n) (S : State G)

theorem concrete_rim (j : ℕ) :
    rim G S j = fun X => (X.val \ S.val).card = j := by
  let r := fun (a : DecidableEq (Fin n)) (X : State G) =>
    letI : DecidableEq (Fin n) := a
    (X.val \ S.val).card = j
  exact congrArg r (Subsingleton.elim (fun i j => Classical.propDecidable (i = j))
    (inferInstance : DecidableEq (Fin n)))

theorem concrete_rim_mass {z : ℝ} (hz : 0 < z) (j : ℕ) :
    ExitPath.mass (law G z) (fun X => (X.val \ S.val).card = j) =
      W G S true j z * ((1+z)^S.val.card / partition G (fun _ => z)) := by
  rw [← concrete_rim G S j]
  refine (congrArg (fun a => @ExitPath.mass _ a (law G z) (rim G S j))
    (Small.stateFintype_eq G)).trans ?_
  exact rim_eq G S hz j
end
end Transition.Relaxed
