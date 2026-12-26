import HC_RRGForestSplitVariance
import Transition.SmallActivityBlockCost

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B C : Finset V}

/-- Removing a vertex in the first block commutes with gluing. -/
theorem forest_glue_erase (s : Split G B C) (X : State (blockGraph G B))
    (Y : State (blockGraph G C)) (i : ↥B) :
    eraseState G (glue s X Y) i.val =
      glue s (eraseState (blockGraph G B) X i) Y := by
  apply Subtype.ext
  change (glue s X Y).val.erase i.val = (glue s (eraseState (blockGraph G B) X i) Y).val
  rw [glue_val, glue_val]
  have hi : i.val ∉ (blockStateEquiv G C Y).val.val := by
    intro h
    exact disjoint_left.mp s.disjoint i.property ((blockStateEquiv G C Y).property h)
  rw [erase_union_distrib, erase_eq_of_not_mem hi]
  congr 1
  change (X.val.map (Function.Embedding.subtype (· ∈ B))).erase i.val =
    (X.val.erase i).map (Function.Embedding.subtype (· ∈ B))
  exact (map_erase _ _ _).symm

end
end Transition.Green


