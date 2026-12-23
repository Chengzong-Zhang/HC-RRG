import Transition.GeometryVacancyFineSection
import Transition.GeometryVacancyFineHitSize
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


structure Degree (d : ℕ) : Prop extends Hit.Large d where
  big : 1000000000000 ≤ L d
  loglo : 100 ≤ log (L d)
  loghi : log (L d) ≤ 0.0000000001*L d

theorem degree_large : ∀ᶠ d in atTop, Degree d := by
  filter_upwards [Hit.large,geom_log.eventually (eventually_ge_atTop 1000000000000),
    (tendsto_log_atTop.comp geom_log).eventually (eventually_ge_atTop 100),
    geom_ll.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0000000001))] with d r h₁ h₂ h₃
  exact ⟨r,h₁,h₂,((div_lt_iff₀ (by linarith : 0 < L d)).mp h₃).le⟩

theorem logistic_upper (ha : 0 ≤ a) : h a ≤ 1/2+a/4 := by
  rcases ha.eq_or_lt with h₀|h₀
  · rw [← h₀]; norm_num [h]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope h logisticD h₀
    (fun t _ => (logistic_hasDeriv t).continuousAt.continuousWithinAt)
    (fun t _ => logistic_hasDeriv t)
  rw [eq_div_iff (sub_pos.mpr h₀).ne',show h 0 = 1/2 by norm_num [h]] at he
  linarith only [he,mul_le_mul_of_nonneg_right (logisticD_bounds x).2 ha]

theorem theta_scale (r : Degree d) (hs : Scale d s) (hl : 0 < l)
    (hu : l ≤ exp (5*log (L d)/L d)) :
    l/(1+l)*s ≤ L d+1.9*log (L d) := by
  have hp : 0 < L d := by linarith [r.hL]
  obtain ⟨h₁,h₂,_⟩ := scale_sandwich r.pos r.hL hs
  have h₃ : s/2 ≤ L d+1-log (L d) := by
    linarith only [(scale_eq r.pos hs.1).mp hs,log_le_log hp (by linarith : L d ≤ s)]
  have h₄ : l/(1+l) ≤ h (5*log (L d)/L d) := by
    unfold h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hu]
  have h₅ : 0 ≤ 5*log (L d)/L d := div_nonneg (by linarith [r.loglo]) hp.le
  have h₆ := mul_le_mul_of_nonneg_right (h₄.trans (logistic_upper h₅)) hs.1.le
  have h₈ := mul_le_mul_of_nonneg_left h₂ h₅
  rw [show 5*log (L d)/L d*(2*L d) = 10*log (L d) by field_simp; ring] at h₈
  linarith only [h₃,h₆,h₈,r.loglo]

def top (p : Fin n → ℝ) := level 0.498 p

theorem top_sub (p : Fin n → ℝ) : top p ⊆ strong p := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [(mem_filter.mp hi).2]⟩

theorem deficit_lower (e : Supersolution G l p) (hθ : 0.4995 ≤ l/(1+l)) :
    0.0015*((strong p).card/N n d-(top p).card/N n d) ≤ deficit d (l/(1+l)) p := by
  have h₁ : 0.0015*((strong p \ top p).card:ℝ) ≤
      ∑ i ∈ strong p, (l/(1+l)-p i) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show strong p \ top p ⊆ strong p from sdiff_subset)
      (fun i _ _ => sub_nonneg.mpr (e.sites i).2))
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have h : p i ≤ 0.498 :=
      le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    linarith only [h,hθ]
  rw [card_sdiff (top_sub p),Nat.cast_sub (card_le_card (top_sub p))] at h₁
  rw [← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h₁ (by unfold N; positivity)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.theta_scale
#print axioms Transition.Field.Fine.Refined.deficit_lower
