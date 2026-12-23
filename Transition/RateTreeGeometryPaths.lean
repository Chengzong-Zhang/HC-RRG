import Transition.RateTreeShape
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Transition.Band
open Classical Finset SimpleGraph
noncomputable section

variable {V : Type} {d : ℕ} {G : SimpleGraph V} {N : V → Fin d → V}

/-- The enumeration represents the actual neighbor set bijectively. -/
structure TreePorts (G : SimpleGraph V) (N : V → Fin d → V) : Prop where
  adj : ∀ v i, G.Adj v (N v i)
  inj : ∀ v, Function.Injective (N v)
  complete : ∀ v w, G.Adj v w → ∃ i, N v i = w

theorem regular_tree_ports (hd : 0 < d) (hG : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ N : V → Fin d → V, TreePorts G N := by
  let e (v : V) : G.neighborSet v ≃ Fin d := by
    have hc : Nat.card (G.neighborSet v) = d := (Set.Nat.card_coe_set_eq _).trans (hG v)
    letI : Finite (G.neighborSet v) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hd.ne')
    letI : Fintype (G.neighborSet v) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hc)
  refine ⟨fun v i => ((e v).symm i).val, ⟨fun v i => ((e v).symm i).property,?_,?_⟩⟩
  · exact fun v _ _ h => (e v).symm.injective (Subtype.ext h)
  · intro v w h
    exact ⟨e v ⟨w,h⟩,congrArg Subtype.val ((e v).symm_apply_apply ⟨w,h⟩)⟩

theorem TreePorts.forward (hN : TreePorts G N) : Nonempty (Forward N) := by
  have hrev (v : V) (i : Fin d) : ∃ j, N (N v i) j = v :=
    hN.complete _ _ (hN.adj v i).symm
  choose rev hrev_eq using hrev
  let e (v : V) (i : Fin d) : {j : Fin d // N (N v i) j ≠ v} ≃ Fin (d-1) := by
    apply Fintype.equivFinOfCardEq
    rw [Fintype.card_subtype]
    have he : univ.filter (fun j => N (N v i) j ≠ v) = (univ : Finset (Fin d)).erase (rev v i) := by
      ext j
      have h : N (N v i) j = v ↔ j = rev v i :=
        ⟨fun h => hN.inj _ (h.trans (hrev_eq v i).symm),fun h => h ▸ hrev_eq v i⟩
      simp [h]
    rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  refine ⟨⟨fun v i => ⟨rev v i,hrev_eq v i⟩,fun v i j => ((e v i).symm j).val,?_,?_,?_⟩⟩
  · exact fun v i _ _ h => (e v i).symm.injective (Subtype.ext h)
  · exact fun v i j => ((e v i).symm j).property
  · intro v i j hj
    exact ⟨e v i ⟨j,hj⟩,congrArg Subtype.val ((e v i).symm_apply_apply ⟨j,hj⟩)⟩

theorem prepend_path (hG : G.IsAcyclic) {v u w : V}
    (huv : G.Adj v u) (q : G.Walk u w) (hq : q.IsPath) (hn : q.getVert 1 ≠ v) :
    (Walk.cons huv q).IsPath := by
  refine (Walk.cons_isPath_iff _ _).mpr ⟨hq,?_⟩
  intro hv
  have hne : u ≠ v := fun h => G.loopless v (h ▸ huv)
  have hshort : (huv.symm.toWalk).IsPath := by
    rw [Adj.toWalk, Walk.cons_isPath_iff]
    simp [hne]
  have he := congrArg Subtype.val ((isAcyclic_iff_path_unique.mp hG)
    (⟨q.takeUntil v hv,hq.takeUntil hv⟩ : G.Path u v) ⟨huv.symm.toWalk,hshort⟩)
  cases q with
  | nil => simpa [hne.symm] using hv
  | @cons u z w huz p =>
    have hv' : v ∈ p.support := by simpa [Walk.support_cons,hne.symm] using hv
    have he' := congrArg (fun p : G.Walk u v => p.getVert 1) he
    change ((Walk.cons huz p).takeUntil v hv).getVert 1 = huv.symm.toWalk.getVert 1 at he'
    rw [Walk.takeUntil_cons hv' hne huz] at he'
    exact hn (by simpa [Adj.toWalk,Walk.getVert_cons_succ] using he')

variable (hN : TreePorts G N) (a : Forward N)

theorem sites_path (hG : G.IsAcyclic) :
    ∀ k v i w, w ∈ a.sites k v i ↔
      ∃ q : G.Walk (N v i) w, (Walk.cons (hN.adj v i) q).IsPath ∧ q.length < k := by
  intro k
  induction k with
  | zero => simp [Forward.sites]
  | succ k ih =>
    intro v i w
    simp only [Forward.sites,mem_insert,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro (rfl|⟨j,hj⟩)
      · exact ⟨.nil,by simp [Walk.cons_isPath_iff,(hN.adj v i).ne],Nat.zero_lt_succ k⟩
      · obtain ⟨p,hp,hk⟩ := (ih _ _ _).mp hj
        let q := Walk.cons (hN.adj (N v i) (a.next v i j)) p
        have hne : q.getVert 1 ≠ v := by
          simpa only [q,Walk.getVert_cons_succ,Walk.getVert_zero] using a.away v i j
        exact ⟨q,prepend_path hG (hN.adj v i) q hp hne,Nat.succ_lt_succ hk⟩
    · rintro ⟨q,hq,hk⟩
      cases q with
      | nil => exact Or.inl rfl
      | @cons u z w huz p =>
        obtain ⟨j,rfl⟩ := hN.complete (N v i) z huz
        have hne : N (N v i) j ≠ v := by
          intro h
          have hm : N (N v i) j ∈ (Walk.cons huz p).support := by
            simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using
              (Walk.cons huz p).getVert_mem_support 1
          exact ((Walk.cons_isPath_iff _ _).mp hq).2
            (Eq.mp (congrArg (fun x => x ∈ (Walk.cons huz p).support) h) hm)
        obtain ⟨j',he⟩ := a.onto v i j hne
        subst j
        exact Or.inr ⟨j',(ih _ _ _).mpr ⟨p,((Walk.cons_isPath_iff _ _).mp hq).1,
          Nat.lt_of_succ_lt_succ hk⟩⟩

theorem front_path (hG : G.IsAcyclic) :
    ∀ k v i w, w ∈ a.front k v i ↔
      ∃ q : G.Walk (N v i) w, (Walk.cons (hN.adj v i) q).IsPath ∧ q.length = k := by
  intro k
  induction k with
  | zero =>
    intro v i w
    rw [Forward.front,mem_singleton]
    refine ⟨?_,?_⟩
    · rintro rfl
      exact ⟨.nil,by simp [Walk.cons_isPath_iff,(hN.adj v i).ne],rfl⟩
    · rintro ⟨q,_,hq⟩
      cases q with
      | nil => rfl
      | cons _ _ => simp at hq
  | succ k ih =>
    intro v i w
    simp only [Forward.front,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨p,hp,hk⟩ := (ih _ _ _).mp hj
      let q := Walk.cons (hN.adj (N v i) (a.next v i j)) p
      have hne : q.getVert 1 ≠ v := by
        simpa only [q,Walk.getVert_cons_succ,Walk.getVert_zero] using a.away v i j
      exact ⟨q,prepend_path hG (hN.adj v i) q hp hne,congrArg Nat.succ hk⟩
    · rintro ⟨q,hq,hk⟩
      cases q with
      | nil => simp at hk
      | @cons u z w huz p =>
        obtain ⟨j,rfl⟩ := hN.complete (N v i) z huz
        have hne : N (N v i) j ≠ v := by
          intro h
          have hm : N (N v i) j ∈ (Walk.cons huz p).support := by
            simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using
              (Walk.cons huz p).getVert_mem_support 1
          exact ((Walk.cons_isPath_iff _ _).mp hq).2
            (Eq.mp (congrArg (fun x => x ∈ (Walk.cons huz p).support) h) hm)
        obtain ⟨j',he⟩ := a.onto v i j hne
        subst j
        exact ⟨j',(ih _ _ _).mpr ⟨p,((Walk.cons_isPath_iff _ _).mp hq).1,
          Nat.succ.inj hk⟩⟩

include hN in
theorem radius_path : ∀ k v w, w ∈ radius N k v ↔ ∃ q : G.Walk v w, q.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v w
    rw [radius, mem_singleton]
    refine ⟨?_,?_⟩
    · rintro rfl
      exact ⟨.nil,le_rfl⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ k ih =>
    intro v w
    simp only [radius,mem_insert,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro (rfl|⟨i,hi⟩)
      · exact ⟨.nil,Nat.zero_le _⟩
      · obtain ⟨q,hq⟩ := (ih _ _).mp hi
        exact ⟨.cons (hN.adj v i) q,Nat.succ_le_succ hq⟩
    · rintro ⟨q,hq⟩
      cases q with
      | nil => exact Or.inl rfl
      | @cons v u w hvu p =>
        obtain ⟨i,rfl⟩ := hN.complete v u hvu
        exact Or.inr ⟨i,(ih _ _).mpr ⟨p,Nat.succ_le_succ_iff.mp hq⟩⟩

end
end Transition.Band
