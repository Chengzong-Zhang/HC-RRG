import Transition.GeometryVacancySlot
import Transition.MarkBlocks

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {A E C : Type} [Fintype A] [Fintype E]

def paint (f : A → C) (b : C) (e : A ↪ E) :=
  stubColor (markEmbedEquiv e) f b

theorem paint_on (f : A → C) (b : C) (e : A ↪ E) (x : A) :
    paint f b e (e x) = f x := by
  unfold paint stubColor
  rw [← markEmbedEquiv_inl e x,Equiv.symm_apply_apply]
  rfl

theorem paint_off (f : A → C) (b : C) (e : A ↪ E) (y : E) (hy : y ∉ Set.range e) :
    paint f b e y = b := by
  have he : markEmbedEquiv e (Sum.inr ⟨y,hy⟩) = y := rfl
  unfold paint stubColor
  rw [← he,Equiv.symm_apply_apply]
  rfl

theorem paint_relabel (f : A → C) (b : C) (e : A ↪ E) (σ : Equiv.Perm E) :
    paint f b (Equiv.embeddingCongr (Equiv.refl A) σ.symm e) = paint f b e ∘ σ := by
  let e' := Equiv.embeddingCongr (Equiv.refl A) σ.symm e
  funext y
  by_cases hy : y ∈ Set.range e'
  · obtain ⟨x,rfl⟩ := hy
    change paint f b e' (e' x) = paint f b e (σ (σ.symm (e x)))
    rw [paint_on,Equiv.apply_symm_apply,paint_on]
  · have h : σ y ∉ Set.range e := by
      rintro ⟨x,hx⟩
      exact hy ⟨x,(show σ.symm (e x) = y by rw [hx,Equiv.symm_apply_apply])⟩
    exact (paint_off f b e' y hy).trans (paint_off f b e _ h).symm

variable [Fintype C]

theorem paint_moment [Nonempty E] (f : A → C) (b : C) (e : A ↪ E)
    (r : C → ℝ) (hb : r b = 0) :
    Fintype.card E * expectation (empirical (paint f b e)) r = ∑ i, r (f i) := by
  rw [empirical_moment]
  calc
    _ = ∑ y ∈ univ.map e, r (paint f b e y) := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      exact (congrArg r (paint_off f b e _ (fun ⟨x,hx⟩ => hy
        (mem_map.mpr ⟨x,mem_univ _,hx⟩)))).trans hb
    _ = _ := by rw [sum_map]; simp_rw [paint_on]

theorem injection_condition (f : A → C) (b : C) (test : (E → C) → Prop)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e : A ↪ E,
      (∑ g : E → C, if test g then colorWeight (empirical (paint f b e)) g else 0) ≤ r) :
    (∑ e : A ↪ E, if test (paint f b e) then (1:ℝ) else 0) / Fintype.card (A ↪ E) ≤
      ((Fintype.card E:ℝ)+1)^Fintype.card C*r := by
  let F := fun g => if test g then (1:ℝ) else 0
  let D := ((Fintype.card E:ℝ)+1)^Fintype.card C
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ (e : A ↪ E) :
      (∑ σ : Equiv.Perm E, F (paint f b e ∘ σ))/Fintype.card (Equiv.Perm E) ≤ D*r :=
    (probability_relabel_color_bound (paint f b e) test).trans
      (mul_le_mul_of_nonneg_left (h e) hD)
  have h₂ (σ : Equiv.Perm E) :
      (∑ e : A ↪ E, F (paint f b e ∘ σ)) = ∑ e : A ↪ E, F (paint f b e) :=
    Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl A) σ.symm) _ _
      (fun e => congrArg F (paint_relabel f b e σ).symm)
  have h₃ := sum_le_sum (s:=univ) (fun p _ => h₁ p)
  rw [← sum_div,sum_comm,sum_congr rfl (fun σ _ => h₂ σ),
    sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Fintype.card_pos (α:=Equiv.Perm E)).ne')] at h₃
  by_cases hA : Fintype.card (A ↪ E) = 0
  · rw [hA,Nat.cast_zero,div_zero]
    exact mul_nonneg hD hr
  · rw [mul_comm (Fintype.card (A ↪ E):ℝ)] at h₃
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))).mpr h₃

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.injection_condition
#print axioms Transition.EscapeMarks.paint_moment
