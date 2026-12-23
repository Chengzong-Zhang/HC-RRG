import Transition.GeometryVacancyFieldBands

namespace Transition.Field
noncomputable section
open Finset Classical

variable {I : Type} {k : I → I → ℝ} {a b e : I → ℝ} {γ : ℝ}

theorem band_total (hγ : 0 < γ) (hγ' : γ < 1) (hs : ∀ i j, k i j = k j i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, 0 ≤ e i)
    (hnear : ∀ T : Finset I, ∀ t : ℝ, 0 ≤ t →
      (∀ i ∈ T, γ*(γ*t) < e i ∧ e i ≤ t) → |form k T T| ≤ ∑ i ∈ T, a i)
    (hfar : ∀ i, ∀ T : Finset I, (∀ j ∈ T, e j ≤ γ*e i) → |∑ j ∈ T, k i j| ≤ b i)
    (S : Finset I) {t : ℝ} (ht : 0 ≤ t) (hu : ∀ i ∈ S, e i ≤ t) :
    |form k S S|+2*(∑ i ∈ band e γ t S, a i) ≤
      3*(∑ i ∈ S, a i)+2*(∑ i ∈ S, b i) := by
  induction S using Finset.strongInductionOn generalizing t
  rename_i S ih
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp [form,band]
  obtain ⟨i,hi,hmax⟩ := exists_max_image S e h
  have hsub : band e γ t S ⊆ band e γ (e i) S := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
      (mul_le_mul_of_nonneg_left (hu i hi) hγ.le).trans_lt (mem_filter.mp hj).2⟩
  have hA := sum_le_sum_of_subset_of_nonneg (f:=a) hsub (fun j _ _ => ha j)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 2))) ?_
  rcases (he i).eq_or_lt with hzero|hpos
  · have hempty : band e γ (e i) S = ∅ := by
      apply filter_false_of_mem
      intro j hj
      rw [← hzero,mul_zero]
      exact not_lt.mpr ((hmax j hj).trans hzero.ge)
    have h₁ : |form k S S| ≤ ∑ i ∈ S, b i := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hfar j S (fun l hl => ?_))
      exact (hmax l hl).trans (hzero.ge.trans (mul_nonneg hγ.le (he j)))
    rw [hempty,sum_empty]
    linarith only [h₁,sum_nonneg (s:=S) (fun j _ => ha j),sum_nonneg (s:=S) (fun j _ => hb j)]
  have hx : i ∈ band e γ (e i) S :=
    mem_filter.mpr ⟨hi,mul_lt_of_lt_one_left hpos hγ'⟩
  refine band_step hγ hs ha hb hnear hfar S hpos.le hmax
    (mul_le_of_le_one_left hpos.le hγ'.le) ?_
  rintro T hT rfl
  have hlt : S \ band e γ (e i) S ⊂ S :=
    ⟨hT,fun h' => (mem_sdiff.mp (h' hi)).2 hx⟩
  refine ih _ hlt (mul_nonneg hγ.le hpos.le) (fun j hj => ?_)
  exact not_lt.mp fun h' => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hT hj,h'⟩)
end
end Transition.Field
#print axioms Transition.Field.band_total
