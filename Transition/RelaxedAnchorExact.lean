import Transition.RelaxedAvoid
namespace P8Hardcore.Pairing
open Finset Real
noncomputable section
open Classical
variable {A : Type} [Fintype A] (S : Finset A)

theorem avoid_extend {x y : A} (hxy : x ≠ y) (hy : y ∉ S)
    (p : PairingWith x y)
    (h : avoids (remSet S x y) (deletePairEquiv x y hxy p)) : avoids S p.val := by
  intro i hi ht
  by_cases e : i = x
  · rw [e,p.property] at ht
    exact hy ht
  let z : WithoutPair x y := ⟨i,e,fun eq => hy (eq ▸ hi)⟩
  exact h z (mem_filter.mpr ⟨mem_univ _,hi⟩) (mem_filter.mpr ⟨mem_univ _,ht⟩)

theorem avoid_surj {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    Function.Surjective (avoidEmbed S hx hy) := by
  rintro ⟨z,q⟩
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  let a := partnerEquiv x y hxy
  let b := deletePairEquiv x y hxy
  let w : {i : A // i ≠ x} := ⟨z.val,fun e => z.property (e.symm ▸ hx)⟩
  let p := a.symm (w,b.symm q.val)
  have ha : a p = (w,b.symm q.val) := a.apply_symm_apply _
  have hq : avoids S (b.symm q.val).val := by
    apply avoid_extend S hxy hy
    change avoids _ (b (b.symm q.val))
    rw [b.apply_symm_apply]
    exact q.property
  have hp : avoids S p := by
    intro i hi hi'
    let e := Equiv.swap y z.val
    have he (i : A) (hi : i ∈ S) : e i = i :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hi)) (fun h => z.property (h ▸ hi))
    have h : e (p.val i) ∈ S := by rw [he _ hi']; exact hi'
    change e (e.symm ((b.symm q.val).val.val (e i))) ∈ S at h
    rw [e.apply_symm_apply,he _ hi] at h
    exact hq i hi h
  refine ⟨⟨p,hp⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact congrArg (fun t => t.1.val) ha
  · change b (a p).2 = q.val
    rw [ha,b.apply_symm_apply]

theorem avoid_card_exact {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    Nat.card (Avoiders S) = (Fintype.card A - S.card)*Nat.card (Avoiders (remSet S x y)) := by
  let e := Equiv.ofBijective (avoidEmbed S hx hy)
    ⟨(avoidEmbed S hx hy).injective,avoid_surj S hx hy⟩
  rw [Nat.card_congr e,Nat.card_prod]
  have he : Nat.card {i : A // i ∉ S} = Fintype.card A - S.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· ∈ S),Fintype.card_coe]
  rw [he]
end
end P8Hardcore.Pairing
