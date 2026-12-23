import Transition.ColorCounts
import P8Hardcore.Pairing

namespace Transition.EdgeTable
noncomputable section
open Finset Classical
variable {A C : Type} [Fintype A] [Fintype C] [LinearOrder C]

abbrev Match := P8Hardcore.Pairing
variable (f : A → C) (p : Match A)

def IsHead (a : A) : Prop :=
  f a < f (p.val a) ∨
  (f a = f (p.val a) ∧ Fintype.equivFin A a < Fintype.equivFin A (p.val a))

abbrev Head := {a : A // IsHead f p a}

theorem head_flip (a : A) : IsHead f p (p.val a) ↔ ¬ IsHead f p a := by
  unfold IsHead
  rw [p.property.1]
  rcases lt_trichotomy (f a) (f (p.val a)) with h|h|h
  · simp [h,h.ne,not_lt_of_ge h.le,h.le,h.ne']
  · rw [h]
    have hn := (Fintype.equivFin A).injective.ne (p.property.2 a)
    simp only [lt_self_iff_false,eq_self_iff_true,true_and,false_or,not_lt]
    exact ⟨le_of_lt,fun hle => lt_of_le_of_ne hle hn⟩
  simp [h,h.ne,not_lt_of_ge h.le,h.le,h.ne']

def pick (x : Head f p) (b : Bool) : A := if b then p.val x.val else x.val

theorem pick_flip (x : Head f p) (b : Bool) :
    p.val (pick f p x b) = pick f p x (!b) := by
  cases b
  · rfl
  exact p.property.1 x.val

def ends : Head f p × Bool ≃ A := Equiv.ofBijective (fun z => pick f p z.1 z.2) (by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ h
    change pick f p x b = pick f p y c at h
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext h) rfl
    · change x.val = p.val y.val at h
      exact ((head_flip f p y.val).mp (h ▸ x.property) y.property).elim
    · change p.val x.val = y.val at h
      exact ((head_flip f p x.val).mp (h.symm ▸ y.property) x.property).elim
    exact Prod.ext (Subtype.ext (p.val.injective h)) rfl
  intro a
  by_cases h : IsHead f p a
  · exact ⟨(⟨a,h⟩,false),rfl⟩
  exact ⟨(⟨p.val a,(head_flip f p a).mpr h⟩,true),p.property.1 a⟩)

def label (a : A) := (f a, f (p.val a))
def code (x : Head f p) := label f p x.val

theorem sorted (x : Head f p) : (code f p x).1 ≤ (code f p x).2 :=
  x.property.elim le_of_lt (fun h => h.1.le)

theorem as_sum {D : Type} [Fintype D] (u : A → D) (i : D) :
    colorCount u i = ∑ a, if u a = i then 1 else 0 := by
  rw [colorCount,Fintype.card_subtype]
  simp

theorem label_split (c : C × C) : colorCount (label f p) c =
    colorCount (code f p) c + colorCount (code f p) c.swap := by
  rw [as_sum,as_sum,as_sum,← (ends f p).sum_comp,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool,add_comm]
  have h : label f p (ends f p (x,true)) = (code f p x).swap :=
    Prod.ext rfl (congrArg f (p.property.1 x.val))
  rw [h]
  simp only [Prod.swap_eq_iff_eq_swap]
  rw [show label f p (ends f p (x,false)) = code f p x from rfl]
  split_ifs <;> rfl

theorem code_count (c : C × C) :
    colorCount (code f p) c =
      if c.1 < c.2 then colorCount (label f p) c
      else if c.1 = c.2 then colorCount (label f p) c / 2 else 0 := by
  have hz (i : C × C) (h : i.2 < i.1) : colorCount (code f p) i = 0 := by
    rw [as_sum]
    exact sum_eq_zero fun x _ => if_neg (fun he : code f p x = i => not_le_of_gt h (by rw [← he]; exact sorted f p x))
  rcases c with ⟨a,b⟩
  rw [label_split]
  rcases lt_trichotomy a b with h|h|h
  · simp [h,hz (b,a) h]
  · subst b; simp [← two_mul]
  simp [h.ne',not_lt_of_ge h.le,h.le,hz (a,b) h]

theorem label_symm (c : C × C) :
    colorCount (label f p) c = colorCount (label f p) c.swap := by
  rw [label_split,label_split,Prod.swap_swap,add_comm]

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.code_count


