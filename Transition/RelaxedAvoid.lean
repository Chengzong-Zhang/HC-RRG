import P8Hardcore.PairingDeletion
namespace P8Hardcore.Pairing
open Finset Real
noncomputable section
open Classical
variable {A : Type} [Fintype A] (S : Finset A)

def avoids (p : Pairing A) := ∀ i ∈ S, p.val i ∉ S
abbrev Avoiders := {p : Pairing A // avoids S p}

def remSet (x y : A) := univ.filter fun a : WithoutPair x y => a.val ∈ S

theorem remSet_card {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    (remSet S x y).card = S.card - 1 := by
  rw [← card_erase_of_mem hx]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_erase.mpr ⟨i.property.1,(mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact Subtype.ext he
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_erase.mp hi
    exact ⟨⟨i,h1,fun e => hy (e ▸ h2)⟩,mem_filter.mpr ⟨mem_univ _,h2⟩,rfl⟩

theorem switched_avoids {x y : A} (hx : x ∈ S) (hy : y ∉ S)
    (hxy : x ≠ y) (p : Avoiders S) :
    avoids S (partnerEquiv x y hxy p.val).2.val := by
  let e := Equiv.swap y (p.val.val x)
  have he (i : A) (hi : i ∈ S) : e i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hi))
      (fun h => p.property x hx (h ▸ hi))
  intro i hi h
  change e (p.val.val (e.symm i)) ∈ S at h
  rw [e.symm_apply_eq.mpr (he i hi).symm] at h
  have hfix := he _ h
  exact p.property i hi (e.injective hfix ▸ h)

def avoidEmbed {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    Avoiders S ↪ {i : A // i ∉ S} × Avoiders (remSet S x y) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  let e := partnerEquiv x y hxy
  let f := deletePairEquiv x y hxy
  have ha (p : Avoiders S) : avoids (remSet S x y) (f (e p.val).2) := by
    intro i hi hh
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hh).2
    exact switched_avoids S hx hy hxy p _ h1 h2
  refine ⟨fun p => (⟨p.val.val x,p.property x hx⟩,⟨f (e p.val).2,ha p⟩),?_⟩
  intro p q hpq
  apply Subtype.ext
  apply e.injective
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun t => t.1.val) hpq)
  · exact f.injective (congrArg (fun t => t.2.val) hpq)

theorem avoid_card {x y : A} (hx : x ∈ S) (hy : y ∉ S) :
    Nat.card (Avoiders S) ≤ (Fintype.card A - S.card) * Nat.card (Avoiders (remSet S x y)) := by
  have h := Nat.card_le_card_of_injective _ (avoidEmbed S hx hy).injective
  rw [Nat.card_prod] at h
  have he : Nat.card {i : A // i ∉ S} = Fintype.card A - S.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· ∈ S),Fintype.card_coe]
  rw [he] at h
  exact h
end
end P8Hardcore.Pairing
