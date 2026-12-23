import Transition.BranchTableHead
import Transition.BranchTableIso

namespace Transition.EdgeTable
noncomputable section
open Classical Finset
variable {A C : Type} [Fintype A] [Fintype C] [LinearOrder C]
variable (f : A → C) (p q : Match A)

abbrev Orbit := {q : Match A // colorCount (label f p) = colorCount (label f q)}
abbrev Stabilizer := {e : Equiv.Perm A // f ∘ e = f}

theorem commute (e : Equiv.Perm A) :
    P8Hardcore.Pairing.relabel e p = q ↔ ∀ a, e (p.val a) = q.val (e a) := by
  constructor
  · rintro rfl a
    rw [P8Hardcore.Pairing.relabel_apply,e.symm_apply_apply]
  intro h
  exact Subtype.ext (Equiv.ext (fun a => by
    rw [P8Hardcore.Pairing.relabel_apply,h,e.apply_symm_apply]))

def action (e : Stabilizer f) : Orbit f p := by
  let r := P8Hardcore.Pairing.relabel e.val p
  have he (a) : f (e.val a) = f a := congrFun e.property a
  have h (a) : label f r (e.val a) = label f p a := by
    unfold label
    rw [he,← (commute p r e.val).mp rfl a,he]
  refine ⟨r,funext fun c => ?_⟩
  rw [as_sum,as_sum]
  symm
  exact (Fintype.sum_equiv e.val _ _ (fun a => by simp [h])).symm

abbrev Maps := {e : Equiv.Perm A // f ∘ e = f ∧ ∀ a, e (p.val a) = q.val (e a)}

def actionFiber (r : Orbit f p) : {e : Stabilizer f // action f p e = r} ≃ Maps f p r.val where
  toFun e := ⟨e.val.val,e.val.property,(commute p r.val e.val.val).mp (congrArg Subtype.val e.property)⟩
  invFun u := ⟨⟨u.val,u.property.1⟩,Subtype.ext ((commute p r.val u.val).mpr u.property.2)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem ends_tint (z : Head f p × Bool) : f (ends f p z) = tint (code f p) z := by
  rcases z with ⟨x,b⟩
  cases b <;> rfl

theorem ends_rev (z : Head f p × Bool) :
    p.val (ends f p z) = ends f p (rev z) := pick_flip f p z.1 z.2

def mapsIso : Iso (code f p) (code f q) ≃ Maps f p q :=
  ((ends f p).equivCongr (ends f q)).subtypeEquiv (by
    intro e
    let E := (ends f p).equivCongr (ends f q) e
    have he (z) : E (ends f p z) = ends f q (e z) := by simp [E]
    change ((∀ z, tint (code f q) (e z) = tint (code f p) z) ∧
      (∀ z, e (rev z) = rev (e z))) ↔ f ∘ E = f ∧ ∀ a, E (p.val a) = q.val (E a)
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor
      · funext a
        obtain ⟨z,rfl⟩ := (ends f p).surjective a
        rw [Function.comp_apply,he,ends_tint f q,ends_tint f p,h₁]
      intro a
      obtain ⟨z,rfl⟩ := (ends f p).surjective a
      rw [ends_rev,he,he,h₂,ends_rev]
    rintro ⟨h₁,h₂⟩
    constructor
    · intro z
      rw [← ends_tint,← ends_tint,← he]
      exact congrFun h₁ _
    intro z
    apply (ends f q).injective
    rw [← he,← ends_rev f p,← ends_rev f q,← he,h₂])

private theorem uniform_fibers {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y) (M : ℕ)
    (h : ∀ y, Nat.card {x // g x = y} = M) :
    Fintype.card Y * M = Nat.card X := by
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Fintype.card_sigma] at hh
  have he (y) : Fintype.card {x // g x = y} = M :=
    Nat.card_eq_fintype_card.symm.trans (h y)
  rw [Nat.card_eq_fintype_card]
  simpa only [he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using hh

private theorem change_card {X : Type} {n : ℕ} (I : Fintype X)
    (h : @Fintype.card X I = n) : Nat.card X = n := by
  letI := I
  exact Nat.card_eq_fintype_card.trans h

private theorem stab_card {D : Type} [Fintype D] (g : A → D) :
    Nat.card (Stabilizer g) = ∏ c, (colorCount g c).factorial :=
  change_card _ (card_colorPerm g g rfl)

private theorem codes_eq (r : Orbit f p) : colorCount (code f p) = colorCount (code f r.val) := by
  funext c
  rw [code_count,code_count,← r.property]

private theorem fiber_card (r : Orbit f p) :
    Nat.card {x // action f p x = r} =
      (∏ c, (colorCount (code f p) c).factorial) *
        ∏ x, if (code f p x).1 = (code f p x).2 then 2 else 1 := by
  have h := iso_card _ _ (sorted f p) (sorted f r.val) (codes_eq f p r)
  exact (Nat.card_congr (actionFiber f p r)).trans
    ((Nat.card_congr (mapsIso f p r.val).symm).trans (change_card _ h))

theorem table_count_unpacked :
    Fintype.card (Orbit f p) *
    ((∏ c, (colorCount (code f p) c).factorial) *
        ∏ x, if (code f p x).1 = (code f p x).2 then 2 else 1) =
    ∏ c, (colorCount f c).factorial := by
  exact (uniform_fibers (action f p) _ (fiber_card f p)).trans (stab_card f)

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.table_count_unpacked
