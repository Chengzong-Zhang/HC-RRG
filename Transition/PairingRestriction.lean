import Mathlib.Data.Fintype.Perm

namespace Transition
noncomputable section
open Classical

abbrev PairingOn (A : Type*) := {p : A → A // Function.Involutive p ∧ ∀ x, p x ≠ x}

variable {A : Type*}

def PairingOn.restrict (p : PairingOn A) (T : Set A)
    (h : ∀ x ∈ T, p.val x ∈ T) : PairingOn T :=
  ⟨fun x => ⟨p.val x, h x x.property⟩,
    fun x => Subtype.ext (p.property.1 x),
    fun x he => p.property.2 x (congrArg Subtype.val he)⟩

def PairingOn.glue (T : Set A) (p : PairingOn T) (q : PairingOn {x : A // x ∉ T}) : PairingOn A := by
  let f (x : A) := if hx : x ∈ T then (p.val ⟨x,hx⟩).val else (q.val ⟨x,hx⟩).val
  have h₁ (x : A) (hx : x ∈ T) : f x = (p.val ⟨x,hx⟩).val := dif_pos hx
  have h₂ (x : A) (hx : x ∉ T) : f x = (q.val ⟨x,hx⟩).val := dif_neg hx
  refine ⟨f, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ T
    · rw [h₁ x hx, h₁ _ (p.val ⟨x,hx⟩).property]
      exact congrArg Subtype.val (p.property.1 ⟨x,hx⟩)
    · rw [h₂ x hx, h₂ _ (q.val ⟨x,hx⟩).property]
      exact congrArg Subtype.val (q.property.1 ⟨x,hx⟩)
  · intro x he
    by_cases hx : x ∈ T
    · exact p.property.2 ⟨x,hx⟩ (Subtype.ext ((h₁ x hx).symm.trans he))
    · exact q.property.2 ⟨x,hx⟩ (Subtype.ext ((h₂ x hx).symm.trans he))

theorem PairingOn.glue_on (T : Set A) (p : PairingOn T) (q : PairingOn {x : A // x ∉ T})
    {x : A} (hx : x ∈ T) : (PairingOn.glue T p q).val x = (p.val ⟨x,hx⟩).val := dif_pos hx

theorem PairingOn.glue_off (T : Set A) (p : PairingOn T) (q : PairingOn {x : A // x ∉ T})
    {x : A} (hx : x ∉ T) : (PairingOn.glue T p q).val x = (q.val ⟨x,hx⟩).val := dif_neg hx

theorem PairingOn.compl_closed (p : PairingOn A) (T : Set A)
    (h : ∀ x ∈ T, p.val x ∈ T) : ∀ x ∈ Tᶜ, p.val x ∈ Tᶜ := by
  intro x hx hpx
  exact hx (p.property.1 x ▸ h (p.val x) hpx)

def PairingOn.fixed (T : Set A) (p : PairingOn T) (q : PairingOn A) :=
  ∀ x (hx : x ∈ T), q.val x = (p.val ⟨x,hx⟩).val

theorem PairingOn.fixed_closed {T : Set A} {p : PairingOn T} {q : PairingOn A}
    (hq : PairingOn.fixed T p q) : ∀ x ∈ T, q.val x ∈ T := by
  intro x hx
  rw [hq x hx]
  exact (p.val ⟨x,hx⟩).property

/-- Prescribing the matching on a union of pairs leaves a free pairing
on precisely the complement. This is an equivalence of finite sample spaces. -/
def pairingComplementEquiv (T : Set A) (p : PairingOn T) :
    {q : PairingOn A // PairingOn.fixed T p q} ≃ PairingOn {x : A // x ∉ T} where
  toFun q := q.val.restrict Tᶜ (q.val.compl_closed T (PairingOn.fixed_closed q.property))
  invFun r := ⟨PairingOn.glue T p r, fun _ hx => PairingOn.glue_on T p r hx⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ T
    · exact (PairingOn.glue_on T p _ hx).trans (q.property x hx).symm
    · exact PairingOn.glue_off T p _ hx
  right_inv r := by
    apply Subtype.ext
    funext x
    exact Subtype.ext (PairingOn.glue_off T p r x.property)

@[simp] theorem pairingComplementEquiv_apply (T : Set A) (p : PairingOn T)
    (q : {q : PairingOn A // PairingOn.fixed T p q}) (x : {x : A // x ∉ T}) :
    ((pairingComplementEquiv T p q).val x).val = q.val.val x := rfl

end
end Transition
