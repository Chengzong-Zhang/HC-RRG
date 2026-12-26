import Transition.SmallActivityGreenPseudo
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Transition.Green
open Classical Finset SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Each nonempty connected component of a finite forest is a tree. -/
theorem forest_component_isTree (hG : G.IsAcyclic) (c : G.ConnectedComponent) :
    (blockGraph G c.supp.toFinset).IsTree := by
  have hs : (↑c.supp.toFinset : Set V) = c.supp := Set.coe_toFinset _
  have hc : (blockGraph G c.supp.toFinset).Connected := by
    change (G.induce (↑c.supp.toFinset : Set V)).Connected
    rw [hs]
    exact c.connected_induce_supp
  exact ⟨hc, Local.acyclic_inj G _ Subtype.val Subtype.val_injective hG (fun _ _ h => h)⟩

end
end Transition.Green
