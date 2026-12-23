import Transition.GeometryVacancyFineNearProfile
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


theorem level_subset (hab : a ≤ b) : level b p ⊆ level a p :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,hab.trans_lt (mem_filter.mp hi).2⟩

theorem level_size (d : ℕ) (p : Fin n → ℝ) (hab : a ≤ b) :
    size d (level a p) = size d (level b p)+size d (level a p \ level b p) := by
  have hh := level_subset (p:=p) hab
  rw [size,size,size,card_sdiff hh,Nat.cast_sub (card_le_card hh),← add_div]
  ring

theorem level_mass (d : ℕ) (p : Fin n → ℝ) (hab : a ≤ b) :
    B d (level a p) p ≤ B d (level b p) p+b*size d (level a p \ level b p) := by
  rw [mass_eq,mass_eq,← sum_sdiff (level_subset hab),size,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
  rw [add_comm]
  apply add_le_add le_rfl
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => le_of_not_gt fun h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem strong_mass (d : ℕ) (p : Fin n → ℝ) (θ : ℝ) :
    B d (strong p) p = θ*size d (strong p)-deficit d θ p := by
  rw [mass_eq,size,deficit,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem top_mass (d : ℕ) (p : Fin n → ℝ) :
    B d (strong p) p ≤ B d (top p) p+0.498*(size d (strong p)-size d (top p)) := by
  have h := level_mass d p (by norm_num : (0.35:ℝ) ≤ 0.498)
  have h' := level_size d p (by norm_num : (0.35:ℝ) ≤ 0.498)
  change B d (level 0.35 p) p ≤ B d (level 0.498 p) p+0.498*(size d (level 0.35 p)-size d (level 0.498 p))
  linarith only [h,h']

theorem mass_mono (d : ℕ) (e : Supersolution G l p) (hab : a ≤ b) :
    B d (level b p) p ≤ B d (level a p) p := by
  rw [mass_eq,mass_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (level_subset hab)
    (fun i _ _ => (e.sites i).1.le)) (by unfold N; positivity)

theorem top_loss (q : Degree d) (hs : Scale d s) (h : Close d s θ p) :
    size d (top p) ≤ 3*L d ∧
    max 0 (s-size d (top p)) ≤ 2*L d ∧
    max 0 (s-size d (strong p)) ≤ 2*L d := by
  have h₁ := (scale_sandwich q.pos q.hL hs).2.1
  have h₂ : 1/(d:ℝ) ≤ 1 := (div_le_one q.hp).mpr q.one
  exact ⟨by linarith only [h.2.2.2.1,h.2.1,h₁,h₂,q.hl],
    max_le (by linarith [q.hl]) (by linarith only [h.2.2.1,h₁,q.hl]),
    max_le (by linarith [q.hl]) (by linarith only [h.1,h₁,q.hl])⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.top_loss
