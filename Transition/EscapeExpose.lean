import Transition.EscapePalette
import Transition.PairingInsertion

namespace Transition.EscapeMarks
noncomputable section
open Finset Classical Vacancy
variable {n d : ℕ} {C : Type} (S B : Finset (Fin n)) (p : Pairing n d)

def partnerPalette (S : Finset (Fin n)) (f : Fin n → C) (b : C)
    (p : Pairing n d) (v : Fin n) (j : Fin d) :=
  if (p.val (v,j)).1 ∈ S then f (p.val (v,j)).1 else b

def sourceColor (f : Fin n → C) (x : remainingSource S B true p) := f x.val.val.1

theorem remaining_iff (hSB : Disjoint S B) (u : Fin n) (hu : u ∈ S) (j : Fin d) :
    (u,j) ∉ exposedStubs S B true p ↔ (p.val (u,j)).1 ∉ B := by
  have hn : u ∉ B := disjoint_left.mp hSB hu
  change ¬ recordedEither S B true (u,j) (p.val (u,j)) ↔ _
  simp [recordedEither,recordedDirection,hn]

def hitsB (B : Finset (Fin n)) (p : Pairing n d) (v : Fin n) :=
  (univ.filter (fun j : Fin d => (p.val (v,j)).1 ∈ B)).card

theorem hitsB_exposure (q : ExposureAndIndependent S B true p) (v : Fin n) :
    hitsB B q.val v = hitsB B p v := by
  unfold hitsB
  congr 1
  apply filter_congr
  intro j _
  constructor
  · intro h
    have hh := exposure_agrees S B true q.property.1.symm (v,j)
      (Or.inl ⟨h,Or.inl rfl⟩)
    change p.val (v,j) = q.val.val (v,j) at hh
    rw [hh]
    exact h
  · intro h
    have hh := exposure_agrees S B true q.property.1 (v,j) (Or.inl ⟨h,Or.inl rfl⟩)
    change q.val.val (v,j) = p.val (v,j) at hh
    rw [hh]
    exact h

theorem source_sum (hSB : Disjoint S B) (f : Fin n → C) (r : C → ℝ) :
    (∑ x, r (sourceColor S B p f x)) =
      ∑ u ∈ S, ((d:ℝ)-hitsB B p u)*r (f u) := by
  let U := (S ×ˢ (univ : Finset (Fin d))).filter (fun x => (p.val x).1 ∉ B)
  have he : (∑ x, r (sourceColor S B p f x)) = ∑ y ∈ U, r (f y.1) := by
    apply sum_bij (fun x _ => x.val.val)
    · intro x _
      have hx : x.val.val.1 ∈ S := x.property
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,
        (remaining_iff S B p hSB _ hx x.val.val.2).mp x.val.property⟩
    · exact fun _ _ _ _ e => Subtype.ext (Subtype.ext e)
    · rintro ⟨u,j⟩ hu
      obtain ⟨hu,hb⟩ := mem_filter.mp hu
      have hs := (mem_product.mp hu).1
      exact ⟨⟨⟨(u,j),(remaining_iff S B p hSB u hs j).mpr hb⟩,hs⟩,mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  rw [he]
  unfold U
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul]
  have hc := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun j : Fin d => (p.val (u,j)).1 ∈ B)
  rw [card_univ,Fintype.card_fin] at hc
  unfold hitsB
  rw [eq_sub_of_add_eq' (by exact_mod_cast hc :
    ((univ.filter (fun j : Fin d => (p.val (u,j)).1 ∈ B)).card : ℝ) +
    ((univ.filter (fun j : Fin d => (p.val (u,j)).1 ∉ B)).card : ℝ) = d)]

theorem partner_placement (hp : noInternalPairs S p)
    (q : ExposureAndIndependent S B true p) (f : Fin n → C) (b : C)
    (v : {v // v ∈ candidateVertices S B true p}) (j : Fin d) :
    partnerPalette S f b q.val v.val j =
      paint (sourceColor S B p f) b (exposurePartnerMap S B true p hp q)
        (allCandidateStubs S B true p (v,j)) := by
  let y := allCandidateStubs S B true p (v,j)
  let e := exposurePartnerMap S B true p hp q
  let x := q.val.val (v.val,j)
  have hx : x ∉ exposedStubs S B true p := by
    intro h
    have hh := exposure_agrees S B true q.property.1 x h
    change q.val.val x = p.val x at hh
    have hz := exposed_closed S B true p x h
    rw [← hh,show q.val.val x = (v.val,j) from q.val.property.1 _] at hz
    exact y.val.property hz
  unfold partnerPalette
  split
  · rename_i hs
    let a : remainingSource S B true p := ⟨⟨x,hx⟩,hs⟩
    have he : e a = y := Subtype.ext (Subtype.ext (q.val.property.1 _))
    change f x.1 = paint _ _ e y
    rw [← he,paint_on]
    rfl
  · rename_i hs
    refine (paint_off _ _ _ _ ?_).symm
    rintro ⟨a,ha⟩
    have hh : q.val.val a.val.val = (v.val,j) :=
      congrArg (fun y : remainingPool S B true p => y.val.val) ha
    apply hs
    rw [← hh,q.val.property.1]
    exact a.property

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.partner_placement
#print axioms Transition.EscapeMarks.source_sum
