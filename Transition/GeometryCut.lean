import Transition.PairingCondition
import P8Hardcore.GraphEvent

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ}

def jointEdges (G : P8Hardcore.Graph n) (S T : Finset (Fin n)) :=
  (S ×ˢ T).filter fun xy => G.Adj xy.1 xy.2

theorem jointEdges_cut (G : P8Hardcore.Graph n) (S T : Finset (Fin n)) :
    ((jointEdges G S T).card:ℝ) = P8Hardcore.cutCount G S T := by
  unfold jointEdges P8Hardcore.cutCount P8Hardcore.adjacencyEntry
  rw [← sum_boole, sum_product]

theorem jointEdges_pairing (p : SimpleFunctionPairing n d) (S T : Finset (Fin n)) :
    (univ.filter fun x : Stub n d => x.1 ∈ S ∧ (p.val.val x).1 ∈ T).card =
      (jointEdges (graphOfPairing p).val S T).card := by
  have h := function_pairing_realizes p
  apply card_bij (fun x _ => (x.1,(p.val.val x).1))
  · rintro ⟨v,i⟩ hx
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hx).2,(h.2 _ _).mpr ⟨i,rfl⟩⟩
  · rintro ⟨v,i⟩ _ ⟨w,j⟩ _ hxy
    have h₁ : v = w := congrArg Prod.fst hxy
    subst w
    exact Prod.ext rfl (h.1 v (congrArg Prod.snd hxy))
  · rintro ⟨v,w⟩ hy
    obtain ⟨hvw,hAdj⟩ := mem_filter.mp hy
    obtain ⟨i,hi⟩ := (h.2 v w).mp hAdj
    change (p.val.val (v,i)).1 = w at hi
    subst w
    exact ⟨(v,i),mem_filter.mpr ⟨mem_univ _,mem_product.mp hvw⟩,rfl⟩

end
end Transition
#print axioms Transition.jointEdges_pairing
