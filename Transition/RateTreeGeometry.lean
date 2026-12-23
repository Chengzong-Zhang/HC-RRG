import Transition.RateTreeGeometryPaths

namespace Transition.Band
open Classical Finset SimpleGraph
noncomputable section

variable {V : Type} {d : ℕ} {G : SimpleGraph V} {N : V → Fin d → V}
variable (hN : TreePorts G N) (a : Forward N)

include hN in
theorem treeShape_of_isAcyclic (hG : G.IsAcyclic) : TreeShape a := by
  have hunique := isAcyclic_iff_path_unique.mp hG
  have hroot (v : V) (k : ℕ) : PartitionAt v (a.sites k v) := by
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      obtain ⟨p,hp,_⟩ := (sites_path hN a hG k v i v).mp hi
      exact ((Walk.cons_isPath_iff _ _).mp hp).2 p.end_mem_support
    · intro i _ j _ hne
      refine disjoint_left.mpr fun w hi hj => hne (hN.inj v ?_)
      obtain ⟨p,hp,_⟩ := (sites_path hN a hG k v i w).mp hi
      obtain ⟨q,hq,_⟩ := (sites_path hN a hG k v j w).mp hj
      have he := congrArg Subtype.val (hunique
        (⟨Walk.cons (hN.adj v i) p,hp⟩ : G.Path v w) ⟨Walk.cons (hN.adj v j) q,hq⟩)
      simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using
        congrArg (fun p : G.Walk v w => p.getVert 1) he
  refine ⟨hroot,?_,?_,?_⟩
  · intro v i k
    have h := hroot (N v i) k
    constructor
    · intro hv
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
      exact h.1 (mem_biUnion.mpr ⟨a.next v i j,mem_univ _,hj⟩)
    · intro j _ j' _ hj
      exact h.2 (mem_univ _) (mem_univ _) (fun he => hj (a.inj v i he))
  · intro v k
    ext w
    rw [radius_path hN,mem_insert]
    constructor
    · rintro ⟨p,hp⟩
      generalize hq_eq : p.bypass = q
      have hq : q.IsPath := hq_eq ▸ p.bypass_isPath
      have hk : q.length ≤ k := hq_eq ▸ p.length_bypass_le.trans hp
      cases q with
      | nil => exact Or.inl rfl
      | @cons v u w hvu q =>
        obtain ⟨i,rfl⟩ := hN.complete v u hvu
        exact Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,
          (sites_path hN a hG k v i w).mpr ⟨q,hq,Nat.lt_of_succ_le hk⟩⟩)
    · rintro (rfl|hw)
      · exact ⟨.nil,Nat.zero_le _⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
        obtain ⟨p,_,hp⟩ := (sites_path hN a hG k v i w).mp hi
        exact ⟨.cons (hN.adj v i) p,Nat.succ_le_of_lt hp⟩
  · intro v k i
    refine disjoint_left.mpr fun w hw hball => ?_
    obtain ⟨p,hp,hk⟩ := (front_path hN a hG k v i w).mp hw
    obtain ⟨q,hq⟩ := (radius_path hN k v w).mp hball
    have he := congrArg Subtype.val (hunique
      (⟨Walk.cons (hN.adj v i) p,hp⟩ : G.Path v w) ⟨q.bypass,q.bypass_isPath⟩)
    have hlen := congrArg Walk.length he
    simp only [Walk.length_cons,hk] at hlen
    exact (Nat.not_succ_le_self k) (hlen.trans_le (q.length_bypass_le.trans hq))

/-- Every ordinary d-regular tree admits the finite-ball representation
used in the empirical Gibbs occupancy theorem. -/
theorem regular_tree_shape (hT : G.IsTree) (hd : 0 < d)
    (hreg : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ N : V → Fin d → V, TreePorts G N ∧ ∃ a : Forward N, TreeShape a := by
  obtain ⟨N,hN⟩ := regular_tree_ports (G := G) hd hreg
  obtain ⟨a⟩ := hN.forward
  exact ⟨N,hN,a,treeShape_of_isAcyclic hN a hT.2⟩

end
end Transition.Band

#print axioms Transition.Band.regular_tree_shape
