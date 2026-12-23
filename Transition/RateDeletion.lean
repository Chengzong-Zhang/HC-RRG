import Transition.RateSingleSite

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ}
  {ν : Measure (V → Bool)} {S : Finset V} {g : (V → Bool) → ℝ}

theorem TreeShape.loopless (h : TreeShape a) (v : V) (j : Fin d) : N v j ≠ v := by
  intro he
  apply (h.root v 1).1
  exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [Forward.sites,he]⟩

def clear (x : ↑S → Bool) (i : ↑S) : ↑S → Bool := Function.update x i false

theorem plug_clear (x : ↑S → Bool) (i : ↑S) (s : V → Bool) (u : V) (hu : u ≠ i.val) :
    plug S s (clear x i) u = plug S s x u := by
  unfold plug
  split
  · exact Function.update_of_ne (fun h => hu (congrArg Subtype.val h)) _ _
  · rfl

theorem legal_clear (a : Forward N) {x : ↑S → Bool} {i : ↑S} (hi : x i = true) (s : V → Bool) :
    legal N S (plug S s x) ↔
      legal N S (plug S s (clear x i)) ∧ available N i.val (plug S s x) := by
  have hx : plug S s x i.val = true := by simp [plug,i.property,hi]
  have hc : plug S s (clear x i) i.val = false := by simp [plug,i.property,clear]
  constructor
  · intro h
    constructor
    · rintro v hv j ⟨h₁,h₂⟩
      by_cases hvi : v = i.val
      · simp [hvi,hc] at h₁
      by_cases hni : N v j = i.val
      · simp [hni,hc] at h₂
      rw [plug_clear _ _ _ _ hvi] at h₁
      rw [plug_clear _ _ _ _ hni] at h₂
      exact h v hv j ⟨h₁,h₂⟩
    · intro j
      exact Bool.eq_false_iff.mpr (fun hn => h _ i.property j ⟨hx,hn⟩)
  · rintro ⟨h,hf⟩ v hv j ⟨h₁,h₂⟩
    by_cases hvi : v = i.val
    · rw [hvi,hf j] at h₂
      contradiction
    by_cases hni : N v j = i.val
    · obtain ⟨u,hu⟩ := a.rev v j
      rw [hni] at hu
      have hh := hf u
      rw [hu,h₁] at hh
      contradiction
    exact h v hv j ⟨(plug_clear _ _ _ _ hvi).trans h₁,(plug_clear _ _ _ _ hni).trans h₂⟩

def occCount (x : ↑S → Bool) := (S.filter (fun v => fillSpin S x v = true)).card

theorem count_clear {x : ↑S → Bool} {i : ↑S} (hi : x i = true) :
    occCount x = occCount (clear x i)+1 := by
  have he : S.filter (fun v => fillSpin S x v = true) =
      insert i.val (S.filter (fun v => fillSpin S (clear x i) v = true)) := by
    ext v
    by_cases hvi : v = i.val
    · simp [hvi,fillSpin,i.property,hi]
    have hh : fillSpin S (clear x i) v = fillSpin S x v :=
      plug_clear x i (fun _ => false) v hvi
    simp [hh,hvi]
  unfold occCount
  rw [he,card_insert_of_not_mem]
  simp [fillSpin,i.property,clear]

theorem W_eq (N : V → Fin d → V) (l : ℝ) (x : ↑S → Bool) (s : V → Bool) :
    W N l S x s = if legal N S (plug S s x) then l^occCount x else 0 := by
  have he : S.filter (fun v => plug S s x v = true) =
      S.filter (fun v => fillSpin S x v = true) :=
    filter_congr (fun v hv => by simp [fillSpin,plug,hv])
  unfold W legalWeight occCount
  rw [he]

theorem W_clear (a : Forward N) {x : ↑S → Bool} {i : ↑S} (hi : x i = true) (s : V → Bool) :
    W N l S x s =
      l*(if available N i.val (plug S s x) then W N l S (clear x i) s else 0) := by
  rw [W_eq,W_eq,legal_clear a hi,count_clear hi,pow_succ]
  by_cases h : available N i.val (plug S s x)
  · simp only [h,and_true,if_true]
    split <;> ring
  · simp [h]

end
end Transition.Band
#print axioms Transition.Band.W_clear
