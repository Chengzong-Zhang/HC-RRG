import Transition.RelaxedAnchorReach
import Transition.PairingInsertion
namespace Transition.Relaxed
open Finset Equiv Equiv.Perm Real
noncomputable section
open Classical
variable {n d m k : ℕ} {E : Pairing n d → Prop} {q : Pairing n d}

theorem agree_off (h : Reach E q k) :
    ∃ p, E p ∧ ∃ B : Finset (Fin n), B.card ≤ 4*k ∧
      ∀ i : Stub n d, i.1 ∉ B → q.val i = p.val i := by
  induction h with
  | base p hp => exact ⟨p,hp,∅,by simp,fun _ _ => rfl⟩
  | step r j x y _ ih =>
    obtain ⟨p,hp,B,hB,he⟩ := ih
    let C := insert x.1 (insert y.1 (insert (r.val x).1 (insert (r.val y).1 B)))
    refine ⟨p,hp,C,?_,?_⟩
    · have h1 := card_insert_le (r.val y).1 B
      have h2 := card_insert_le (r.val x).1 (insert (r.val y).1 B)
      have h3 := card_insert_le y.1 (insert (r.val x).1 (insert (r.val y).1 B))
      have h4 := card_insert_le x.1 (insert y.1 (insert (r.val x).1 (insert (r.val y).1 B)))
      unfold C
      omega
    · intro i hi
      simp only [C,mem_insert,not_or] at hi
      obtain ⟨h1,h2,h3,h4,h5⟩ := hi
      have h6 : i ≠ x := fun h => h1 (congrArg Prod.fst h)
      have h7 : i ≠ y := fun h => h2 (congrArg Prod.fst h)
      have h8 : r.val i ≠ x := fun h => h3 (by rw [← h,r.property.1 i])
      have h9 : r.val i ≠ y := fun h => h4 (by rw [← h,r.property.1 i])
      change swap x y (r.val (swap x y i)) = p.val i
      rw [swap_apply_of_ne_of_ne h6 h7,swap_apply_of_ne_of_ne h8 h9,he i h5]

theorem anchor_survives {m' : ℕ} (p : SimpleFunctionPairing n d)
    (hr : Reach (fun q => 0 < anchorCount m q) p.val k) (hk : m'+4*k ≤ m) :
    ∃ S : P8Hardcore.State (graphOfPairing p).val, S.val.card = m' := by
  obtain ⟨q,hq,B,hB,he⟩ := agree_off hr
  have hx : ∃ S ∈ powersetCard m univ, noInternalPairs S q := by
    by_contra! h
    have h0 : anchorCount m q = 0 := by
      unfold anchorCount
      exact sum_eq_zero fun S hS => if_neg (h S hS)
    exact hq.ne' h0
  obtain ⟨S,hS,hs⟩ := hx
  have hc := (mem_powersetCard.mp hS).2
  have hm : m' ≤ (S \ B).card := by
    have ha := card_le_card (show S ⊆ (S \ B) ∪ B by intro i hi; simp [hi])
    have hb := card_union_le (S \ B) B
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hm
  refine ⟨⟨T,(noInternalPairs_graph p T).mp ?_⟩,ht⟩
  intro i hi hi'
  obtain ⟨hsi,hbi⟩ := mem_sdiff.mp (hT hi)
  rw [he i hbi] at hi'
  exact hs i hsi (mem_sdiff.mp (hT hi')).1
end
end Transition.Relaxed
