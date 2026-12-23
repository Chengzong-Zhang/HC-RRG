import Transition.ExposureGroups

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

def exteriorStubs : Finset (Stub n d) := ((univ \ (S ∪ B)) ×ˢ univ)
def missingExterior : Finset (Stub n d) :=
  (exteriorStubs S B).filter fun x => x ∈ exposedStubs S B σ p

theorem exteriorStubs_card (hSB : Disjoint S B) :
    (exteriorStubs (d:=d) S B).card = (n-S.card-B.card)*d := by
  rw [exteriorStubs, card_product, card_sdiff (subset_univ _), card_union_of_disjoint hSB,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Nat.sub_sub]

theorem missingExterior_card : (missingExterior S B σ p).card ≤ B.card*d := by
  rw [← show (B ×ˢ (univ : Finset (Fin d))).card = B.card*d by simp]
  apply card_le_card_of_injOn p.val
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hxB := (mem_sdiff.mp (mem_product.mp hx).1).2
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    exact he.elim And.left fun h => (hxB (mem_union_right S h.1)).elim
  · exact p.property.1.injective.injOn

def remainingPoolExterior :
    remainingPool S B σ p ≃ {x // x ∈ exteriorStubs S B \ missingExterior S B σ p} :=
  ⟨fun x => ⟨x.val.val, mem_sdiff.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_union.mp h).elim x.property.1 x.property.2⟩,mem_univ _⟩,
        fun h => x.val.property (mem_filter.mp h).2⟩⟩,
    fun x => by
      have hx := mem_sdiff.mp x.property
      have he := (mem_sdiff.mp (mem_product.mp hx.1).1).2
      exact ⟨⟨x.val,fun h => hx.2 (mem_filter.mpr ⟨hx.1,h⟩)⟩,
        fun hs => he (mem_union_left B hs),fun hb => he (mem_union_right S hb)⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem remainingPool_card_bounds (hSB : Disjoint S B) :
    (n-S.card-2*B.card)*d ≤ Fintype.card (remainingPool S B σ p) ∧
      Fintype.card (remainingPool S B σ p) ≤ n*d := by
  have hm' : missingExterior S B σ p ⊆ exteriorStubs S B := filter_subset _ _
  rw [Fintype.card_congr (remainingPoolExterior S B σ p),Fintype.card_coe,
    card_sdiff hm',exteriorStubs_card S B hSB]
  have hm := missingExterior_card S B σ p
  constructor
  · rw [show n-S.card-2*B.card = (n-S.card-B.card)-B.card by omega, Nat.sub_mul]
    exact Nat.sub_le_sub_left hm _
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by omega))

theorem candidate_card_false (hSB : Disjoint S B) :
    (candidateVertices S B false p).card = n-S.card-B.card := by
  simp only [candidateVertices, Bool.false_eq_true, if_false]
  rw [sdiff_sdiff]
  change (univ \ (B ∪ S)).card = _
  rw [union_comm,card_sdiff (subset_univ _),card_union_of_disjoint hSB,
    card_univ,Fintype.card_fin,Nat.sub_sub]

end
end Transition
