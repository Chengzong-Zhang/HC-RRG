import Transition.TreeLeafInnovation
import Transition.SmallActivityBridgeLeaf

/-! Leaves can be eliminated in nonincreasing distance from a fixed root. -/
namespace Transition.Local
noncomputable section
open Classical Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) (ht : G.IsTree)

theorem rooted_leaf (S : Finset V) (o i : V) (hi : i ∈ S) (hio : i ≠ o)
    (hmax : ∀ k ∈ S, TreeLaw.depth ht o k ≤ TreeLaw.depth ht o i) :
    ∃ j, G.Adj i j ∧ TreeLaw.depth ht o j < TreeLaw.depth ht o i ∧ Leaf G S i j := by
  obtain ⟨j,hji,hdepth,hpath⟩ := TreeLaw.leaf_side ht o i hio
  refine ⟨j,hji.symm,hdepth,hi,Or.inr hji.symm,?_⟩
  intro k hk hik
  by_contra hkj
  have hp : (Walk.cons hji (Walk.cons hik Walk.nil)).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨(Path.singleton hik).2, by simp [hji.ne, Ne.symm hkj]⟩
  exact hpath k hik.ne.symm (hmax k hk) _ hp

theorem rooted_leaf_exists (S : Finset V) {o : V} (ho : o ∈ S) (hne : S ≠ {o}) :
    ∃ i j, i ≠ o ∧ G.Adj i j ∧
      TreeLaw.depth ht o j < TreeLaw.depth ht o i ∧ Leaf G S i j ∧
      (∀ k ∈ S, TreeLaw.depth ht o k ≤ TreeLaw.depth ht o i) := by
  let D := S.image (TreeLaw.depth ht o)
  have hD : D.Nonempty := ⟨TreeLaw.depth ht o o,mem_image.mpr ⟨o,ho,rfl⟩⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp (max'_mem D hD)
  have hmax (v : V) (hv : v ∈ S) : TreeLaw.depth ht o v ≤ TreeLaw.depth ht o i := by
    rw [he]
    exact le_max' D _ (mem_image.mpr ⟨v,hv,rfl⟩)
  have hio : i ≠ o := by
    intro e
    subst i
    have hzero : TreeLaw.depth ht o o = 0 := TreeLaw.depth_eq ht Walk.IsPath.nil
    apply hne
    ext v
    constructor
    · intro hv
      by_contra hvo
      have hvo' : v ≠ o := fun he => hvo (mem_singleton.mpr he)
      obtain ⟨j,_,hj,_⟩ := TreeLaw.leaf_side ht o v hvo'
      have h := hmax v hv
      omega
    · intro hv
      rw [mem_singleton.mp hv]
      exact ho
  obtain ⟨j,hij,hdepth,hl⟩ := rooted_leaf G ht S o i hi hio hmax
  exact ⟨i,j,hio,hij,hdepth,hl,hmax⟩

include ht in
theorem rooted_leaf_pruning (S : Finset V) {o : V} (ho : o ∈ S) (u : V → ℝ) :
    ∃ v, LeafPruning G S u {o} v := by
  induction S using Finset.strongInductionOn generalizing u
  next S ih =>
    by_cases h : S = {o}
    · subst S
      exact ⟨u,.nil _ _⟩
    obtain ⟨i,j,hio,_,_,hl,_⟩ := rooted_leaf_exists G ht S ho h
    have hroot : o ∈ S.erase i := mem_erase.mpr ⟨hio.symm,ho⟩
    obtain ⟨v,hv⟩ := ih (S.erase i) (erase_ssubset hl.1) hroot (prune u i j)
    exact ⟨v,.cons hl hv⟩

end
end Transition.Local

#print axioms Transition.Local.rooted_leaf_pruning
