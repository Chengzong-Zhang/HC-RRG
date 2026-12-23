import Transition.ExposureMark

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

theorem exposed_partner_value (hp : noInternalPairs S p)
    (q : ExposureAndIndependent S B σ p) (x : remainingSource S B σ p) :
    (exposurePartnerMap S B σ p hp q x).val.val = q.val.val x.val.val := rfl

def stubHits (R : Finset (remainingSource S B σ p)) (q : Pairing n d) (v : Fin n) :=
  (R.filter fun x => (q.val x.val.val).1 = v).card

theorem candidate_hit_count (hp : noInternalPairs S p)
    (q : ExposureAndIndependent S B σ p) (R : Finset (remainingSource S B σ p))
    (v : Fin n) (hv : v ∈ candidateVertices S B σ p) :
    ((R.map (exposurePartnerMap S B σ p hp q)) ∩
      (univ.map (candidateStubs S B σ p v hv))).card = stubHits S B σ p R q.val v := by
  let e := exposurePartnerMap S B σ p hp q
  let C := univ.map (candidateStubs S B σ p v hv)
  have hC (y : remainingPool S B σ p) : y ∈ C ↔ y.val.val.1 = v := by
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      rfl
    · intro hy
      refine Finset.mem_map.mpr ⟨y.val.val.2,mem_univ _,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hy.symm rfl
  have he : R.map e ∩ C =
      (R.filter fun x => (q.val.val x.val.val).1 = v).map e := by
    ext y
    constructor
    · intro hy
      obtain ⟨hx,hy⟩ := mem_inter.mp hy
      obtain ⟨x,hR,rfl⟩ := mem_map.mp hx
      refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hR,?_⟩,rfl⟩
      rw [← exposed_partner_value S B σ p hp q x]
      exact (hC (e x)).mp hy
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨mem_map.mpr ⟨x,hx,rfl⟩,(hC (e x)).mpr ?_⟩
      rw [exposed_partner_value S B σ p hp q x]
      exact hx'
  change (R.map e ∩ C).card = _
  rw [he,card_map]
  rfl

end
end Transition
