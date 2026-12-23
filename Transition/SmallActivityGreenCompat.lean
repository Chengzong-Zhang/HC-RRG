import Transition.SmallActivityGreenBlocks
import Transition.SmallActivityLemma91
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

namespace Compat
scoped instance (priority := 2000) {T : Type} (D : Finset T) : DecidableEq ↥D :=
  fun x y => Classical.propDecidable (x = y)
end Compat

open scoped Compat
variable {G} {B C : Finset V}

theorem split_mean_product (s : Split G B C) (u : V → ℝ) (f : State G → ℝ) :
    mean (hardCore G u) f =
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
        mean (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y))) := by
  let Φ (I : Fintype (State (blockGraph G B))) (J : Fintype (State (blockGraph G C))) :=
    @mean _ I (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
      @mean _ J (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y)))
  exact (glue_mean s u f).trans (congrArg₂ Φ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

theorem sub_mean_compatible (f : State (blockGraph G B) → ℝ) :
    mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) f =
      @mean _ (Small.stateFintype (blockGraph G B)) (hardCore (blockGraph G B) (u ∘ Subtype.val)) f :=
  rfl

theorem sub_insert_compatible (X : State (blockGraph G B)) (i : ↥B)
    (hi : Available _ X i) : (insertState _ X i hi).val = insert i X.val := rfl

end
end Transition.Green
#print axioms Transition.Green.split_mean_product