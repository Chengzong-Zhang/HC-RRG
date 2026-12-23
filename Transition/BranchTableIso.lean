import Transition.ColorCounts

/-! Count color-preserving, partner-commuting bijections between
canonically ordered lists of two-element blocks. -/
namespace Transition.EdgeTable
noncomputable section
open Finset Classical
variable {X Y C : Type} [Fintype X] [Fintype Y] [Fintype C] [LinearOrder C]

def turn (a b : Bool) := if b then !a else a
def rev (x : X × Bool) : X × Bool := (x.1,!x.2)
def tint (s : X → C × C) (x : X × Bool) := if x.2 then (s x.1).2 else (s x.1).1

abbrev EPerm (s : X → C × C) (t : Y → C × C) := {e : X ≃ Y // t ∘ e = s}
abbrev Options (c : C × C) := {b : Bool // b = true → c.1 = c.2}
abbrev FlipChoices (s : X → C × C) := ∀ x, Options (s x)
abbrev Iso (s : X → C × C) (t : Y → C × C) :=
  {e : X × Bool ≃ Y × Bool // (∀ z, tint t (e z) = tint s z) ∧ (∀ z, e (rev z) = rev (e z))}

def blockPerm (e : X ≃ Y) (w : X → Bool) : X × Bool ≃ Y × Bool where
  toFun z := (e z.1,turn (w z.1) z.2)
  invFun z := (e.symm z.1,turn (w (e.symm z.1)) z.2)
  left_inv := by
    rintro ⟨x,b⟩
    simp only [Equiv.symm_apply_apply]
    cases w x <;> cases b <;> rfl
  right_inv := by
    rintro ⟨y,b⟩
    simp only [Equiv.apply_symm_apply]
    cases w (e.symm y) <;> cases b <;> rfl

variable (s : X → C × C) (t : Y → C × C)

def toIso (u : EPerm s t × FlipChoices s) : Iso s t := by
  refine ⟨blockPerm u.1.val (fun x => (u.2 x).val),?_,?_⟩
  · rintro ⟨x,b⟩
    have h : t (u.1.val x) = s x := congrFun u.1.property x
    have hw := (u.2 x).property
    change (if turn (u.2 x).val b then (t (u.1.val x)).2 else (t (u.1.val x)).1) =
      (if b then (s x).2 else (s x).1)
    rw [h]
    cases hx : (u.2 x).val
    · cases b <;> rfl
    cases b <;> simp [turn,hw hx]
  rintro ⟨x,b⟩
  exact Prod.ext rfl (show turn (u.2 x).val (!b) = !(turn (u.2 x).val b)
    by cases b <;> simp [turn])

theorem toIso_inj : Function.Injective (toIso s t) := by
  intro u v h
  have h' (x : X) : (u.1.val x,(u.2 x).val) = (v.1.val x,(v.2 x).val) :=
    congrArg (fun e : Iso s t => e.val (x,false)) h
  exact Prod.ext (Subtype.ext (Equiv.ext (fun x => congrArg Prod.fst (h' x))))
    (funext fun x => Subtype.ext (congrArg Prod.snd (h' x)))

theorem toIso_surj (hs : ∀ x, (s x).1 ≤ (s x).2) (ht : ∀ y, (t y).1 ≤ (t y).2) :
    Function.Surjective (toIso s t) := by
  intro e
  let g := fun x => (e.val (x,false)).1
  let w := fun x => (e.val (x,false)).2
  have he (x : X) (b : Bool) : e.val (x,b) = (g x,turn (w x) b) := by
    cases b
    · rfl
    exact e.property.2 (x,false)
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have hh : (x,false) = (y,turn (w y) (w x)) := by
        apply e.val.injective
        rw [he,he,h]
        cases w x <;> cases w y <;> rfl
      exact congrArg Prod.fst hh
    intro y
    obtain ⟨⟨x,b⟩,h⟩ := e.val.surjective (y,false)
    rw [he] at h
    exact ⟨x,congrArg Prod.fst h⟩
  have hc (x) : t (g x) = s x ∧ (w x = true → (s x).1 = (s x).2) := by
    have ha := e.property.1 (x,false)
    have hb := e.property.1 (x,true)
    rw [he] at ha hb
    cases hw : w x
    · simp [hw,tint,turn] at ha hb
      exact ⟨Prod.ext ha hb,by simp⟩
    simp [hw,tint,turn] at ha hb
    have ha' := ht (g x)
    rw [ha,hb] at ha'
    have eq := le_antisymm (hs x) ha'
    exact ⟨Prod.ext (hb.trans eq.symm) (ha.trans eq),fun _ => eq⟩
  refine ⟨(⟨Equiv.ofBijective g hg,funext fun x => (hc x).1⟩,
    fun x => ⟨w x,(hc x).2⟩),?_⟩
  exact Subtype.ext (Equiv.ext (fun ⟨x,b⟩ => (he x b).symm))

def codesEquiv :
    EPerm s t ≃ ((c : C × C) → {x // s x = c} ≃ {y // t y = c}) where
  toFun e c := e.val.subtypeEquiv fun a => by
    change s a = c ↔ (t ∘ e.val) a = c
    rw [e.property]
  invFun E :=
    ⟨(Equiv.sigmaFiberEquiv s).symm.trans
        ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv t)),
      funext fun a => (E (s a) ⟨a,rfl⟩).property⟩
  left_inv e := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv E := by
    funext c
    apply Equiv.ext
    intro x
    obtain ⟨a,rfl⟩ := x
    rfl

theorem options_card (c : C × C) :
    Fintype.card (Options c) = if c.1 = c.2 then 2 else 1 := by
  rw [Fintype.card_subtype]
  by_cases h : c.1 = c.2 <;> simp [h,Bool.univ_eq,filter_insert,filter_singleton]

theorem iso_card (hs : ∀ x, (s x).1 ≤ (s x).2) (ht : ∀ y, (t y).1 ≤ (t y).2)
    (hc : colorCount s = colorCount t) :
    Fintype.card (Iso s t) =
      (∏ c, (colorCount s c).factorial) *
        ∏ x, if (s x).1 = (s x).2 then 2 else 1 := by
  rw [← Fintype.card_congr (Equiv.ofBijective (toIso s t) ⟨toIso_inj s t,toIso_surj s t hs ht⟩),
    Fintype.card_prod,Fintype.card_congr (codesEquiv s t),Fintype.card_pi,Fintype.card_pi]
  congr 1
  · apply prod_congr rfl
    intro c _
    have h₁ : Fintype.card {x // s x = c} = colorCount s c := by
      unfold colorCount
      congr 1; exact Subsingleton.elim _ _
    have h₂ : Fintype.card {y // t y = c} = colorCount t c := by
      unfold colorCount
      congr 1; exact Subsingleton.elim _ _
    have he := h₁.trans ((congrFun hc c).trans h₂.symm)
    rw [Fintype.card_equiv (Fintype.equivOfCardEq he),h₁]
  exact prod_congr rfl (fun x _ => options_card _)

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.iso_card



