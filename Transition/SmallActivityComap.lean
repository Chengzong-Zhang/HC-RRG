import Transition.SmallActivityBlockCost
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V W : Type} (G : SimpleGraph V)

theorem acyclic_inj (H : SimpleGraph W) (e : W → V) (he : Function.Injective e)
    (ha : G.IsAcyclic) (h : ∀ i j, H.Adj i j → G.Adj (e i) (e j)) : H.IsAcyclic := by
  let f : H →g G := ⟨e,fun {i j} => h i j⟩
  intro i p hp
  exact ha (p.map f) ((Walk.map_isCycle_iff_of_injective (f:=f) he).mpr hp)

theorem cycle_comap (e : W → V) (he : Function.Injective e) (ha : SingleCycle G) :
    SingleCycle (G.comap e) := by
  rcases ha with h|⟨i,j,h⟩
  · exact .inl (acyclic_inj G _ e he h (fun _ _ h => h))
  by_cases hpre : ∃ a b, e a = i ∧ e b = j
  · obtain ⟨a,b,rfl,rfl⟩ := hpre
    refine .inr ⟨a,b,acyclic_inj _ _ e he h ?_⟩
    intro x y hxy
    obtain ⟨h1,h2⟩ := deleteEdges_adj.mp hxy
    refine deleteEdges_adj.mpr ⟨h1,?_⟩
    simpa only [Set.mem_singleton_iff,Sym2.eq_iff,he.eq_iff] using h2
  · refine .inl (acyclic_inj _ _ e he h ?_)
    intro x y hxy
    refine deleteEdges_adj.mpr ⟨hxy,?_⟩
    intro h'
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h') with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact hpre ⟨x,y,h1,h2⟩
    · exact hpre ⟨y,x,h2,h1⟩

theorem degree_comap [Fintype V] (e : W → V) (he : Function.Injective e) {d}
    (hd : DegreeLE G d) : DegreeLE (G.comap e) d := by
  intro i
  exact (Set.ncard_le_ncard_of_injOn e (fun _ h => h) he.injOn).trans (hd (e i))

def pushState (e : W ≃ V) (X : State (G.comap e)) : State G := by
  refine ⟨X.val.map e.toEmbedding,(isIndepSet_iff _).mpr ?_⟩
  intro i hi j hj hne hadj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
  exact (isIndepSet_iff _).mp X.property hk hl (fun h => hne (congrArg e h)) hadj

theorem push_mem (e : W ≃ V) (X : State (G.comap e)) (i : W) :
    e i ∈ (pushState G e X).val ↔ i ∈ X.val := by
  change e i ∈ X.val.map e.toEmbedding ↔ _
  simp

def relabel (e : W ≃ V) : State (G.comap e) ≃ State G where
  toFun := pushState G e
  invFun := fun X => by
    refine ⟨X.val.map e.symm.toEmbedding,(isIndepSet_iff _).mpr ?_⟩
    intro i hi j hj hne hadj
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
    have hne' : k ≠ l := fun h => hne (congrArg e.symm h)
    apply (isIndepSet_iff _).mp X.property hk hl hne'
    simpa only [comap_adj,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hadj
  left_inv := by
    intro X
    apply Subtype.ext
    ext i
    simp [pushState]
  right_inv := by
    intro X
    apply Subtype.ext
    ext i
    simp [pushState]

theorem push_erase (e : W ≃ V) (X : State (G.comap e)) (i : W) :
    pushState G e (eraseState (G.comap e) X i) = eraseState G (pushState G e X) (e i) := by
  apply Subtype.ext
  ext j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [push_mem,show (eraseState G (pushState G e X) (e i)).val =
      (pushState G e X).val.erase (e i) from rfl,mem_erase,push_mem]
  simp [eraseState]
end
end Transition.Local
#print axioms Transition.Local.push_erase
