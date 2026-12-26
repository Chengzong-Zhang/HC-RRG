import HC_RRGForestComponent

namespace Transition.Green
open Classical Finset SimpleGraph
noncomputable section

/-- Induction over components of an arbitrary finite forest. -/
theorem forest_component_induction {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic)
    (P : ∀ (T : Type) [Fintype T], SimpleGraph T → Prop)
    (empty : ∀ (T : Type) [Fintype T] (H : SimpleGraph T), IsEmpty T → P T H)
    (tree : ∀ (T : Type) [Fintype T] (H : SimpleGraph T), H.IsTree → P T H)
    (step : ∀ (T : Type) [Fintype T] (H : SimpleGraph T) (B C : Finset T),
      Split H B C → P ↥B (blockGraph H B) → P ↥C (blockGraph H C) → P T H) : P V G := by
  suffices ∀ n : ℕ, ∀ (T : Type) [Fintype T] (H : SimpleGraph T),
      H.IsAcyclic → Fintype.card T ≤ n → P T H from this _ V G hG le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT H hH hn
    have he : IsEmpty T := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    exact empty T H he
  | succ n ih =>
    intro T hT H hH hn
    cases isEmpty_or_nonempty T with
    | inl ht => exact empty T H ht
    | inr ht =>
      obtain ⟨x⟩ := ht
      let c := H.connectedComponentMk x
      let B := c.supp.toFinset
      let C := univ \ B
      have hb : x ∈ B := by simp [B, c]
      have hs : Split H B C := by
        refine ⟨disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _), ?_⟩
        intro i hi j hj ha
        have hi' : i ∈ c.supp := by simpa [B] using hi
        have hj' : j ∈ c.supp := (c.mem_supp_congr_adj ha).mp hi'
        exact (mem_sdiff.mp hj).2 (by simpa [B] using hj')
      have hc : Fintype.card ↥C ≤ n := by
        rw [Fintype.card_coe]
        have hh : C ⊂ univ := ⟨subset_univ _, fun h => (mem_sdiff.mp (h (mem_univ x))).2 hb⟩
        have hm := card_lt_card hh
        rw [card_univ] at hm
        omega
      have htree : (blockGraph H B).IsTree := forest_component_isTree H hH c
      have hacyc : (blockGraph H C).IsAcyclic :=
        Local.acyclic_inj H _ Subtype.val Subtype.val_injective hH (fun _ _ h => h)
      exact step T H B C hs (tree _ _ htree) (ih _ _ hacyc hc)

end
end Transition.Green
