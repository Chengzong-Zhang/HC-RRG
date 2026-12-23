import Transition.SmallActivityUnicycle
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} (G : SimpleGraph V)

def Leaf (S : Finset V) (i j : V) : Prop :=
  i ∈ S ∧ (i = j ∨ G.Adj i j) ∧ ∀ k ∈ S, G.Adj i k → k = j

theorem initial_vertex (ha : G.IsAcyclic) {i j k z : V}
    (hij : G.Adj i j) (p : G.Walk j z) (hp : (p.cons hij).IsPath)
    (hk : k ∈ (p.cons hij).support) (hik : G.Adj i k) : k = j := by
  have hk' := (List.mem_cons.mp hk).resolve_left hik.ne.symm
  have hh := ha.path_unique ⟨_,hp.takeUntil hk⟩ (Path.singleton hik)
  have he : (p.cons hij).takeUntil k hk = Walk.cons hik Walk.nil := congrArg Subtype.val hh
  rw [Walk.takeUntil_cons hk' hik.ne hij] at he
  exact (show j = k from by simpa using congrArg (fun q => q.getVert 1) he).symm

theorem leaf_exists [Fintype V] (ha : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    ∃ i j, Leaf G S i j := by
  let A := (range (Fintype.card V)).filter fun m =>
    ∃ i z, ∃ p : G.Walk i z, p.IsPath ∧ (∀ k ∈ p.support, k ∈ S) ∧ p.length = m
  have hn : A.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    have hnil : (Walk.nil : G.Walk i i).IsPath := Walk.IsPath.nil
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr hnil.length_lt,
      i,i,Walk.nil,hnil,by simpa using hi,rfl⟩⟩
  obtain ⟨i,z,p,hp,hv,he⟩ := (mem_filter.mp (max'_mem A hn)).2
  have hh (k) (hk : k ∈ S) (hik : G.Adj i k) : k ∈ p.support := by
    by_contra h
    have hp' : (p.cons hik.symm).IsPath := hp.cons h
    have hmem : (p.cons hik.symm).length ∈ A := mem_filter.mpr
      ⟨mem_range.mpr hp'.length_lt,k,z,_,hp',by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hk
        · exact hv _ ht,rfl⟩
    have hcontra : (p.cons hik.symm).length ≤ A.max' hn := le_max' A _ hmem
    rw [Walk.length_cons,← he] at hcontra
    omega
  have hi := hv i p.start_mem_support
  cases p with
  | nil =>
    refine ⟨i,i,hi,.inl rfl,?_⟩
    intro k hk hik
    simpa using hh k hk hik
  | @cons i j z hij p =>
    exact ⟨i,j,hi,.inr hij,fun k hk hik => initial_vertex G ha hij p hp (hh k hk hik) hik⟩

end
end Transition.Local
#print axioms Transition.Local.leaf_exists
