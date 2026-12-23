import Transition.GeometryVacancyFineNearSecond
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {c f : ℝ}

theorem absorb (q : Degree d) (θ : ℝ) (hθ : 0.4995 ≤ θ) (hθ' : θ ≤ 0.5001)
    (ht : t ≤ s+1/d) (hv : v ≤ t) (hD : 0.0015*(t-v) ≤ D) :
    θ*t-D+0.468*max 0 (s-t)+0.0001*max 0 (s-v)
      ≤ θ*s-0.5*D-0.02*max 0 (s-t)+power d (-0.241) := by
  have h₁ : max 0 (s-v) ≤ max 0 (s-t)+(t-v) :=
    max_le (by linarith only [hv,le_max_left (0:ℝ) (s-t)])
      (by linarith only [le_max_right (0:ℝ) (s-t)])
  have h₂ : 1/(d:ℝ) ≤ power d (-0.241) := by
    rw [one_div,← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le q.one (by norm_num)
  have h₃ : 0 ≤ power d (-0.241) := rpow_nonneg q.hp.le _
  rcases le_total t s with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)] at h₁ ⊢
    linarith only [h₁,h₃,h,hv,hD,mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonpos.mpr h)] at h₁ ⊢
  linarith only [h₁,h₂,h₃,hv,hD,ht,mul_le_mul_of_nonneg_right hθ' (sub_nonneg.mpr h)]

theorem second (q : Degree d) (h : Levels d a b c f) (hs : Scale d s)
    (e : Supersolution G l p) (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (h₀ : Close d s (l/(1+l)) p) (hg : Rate.Event d n G) :
    Second d s (l/(1+l)) a b c f p := by
  obtain ⟨ha,hb,hc,hf⟩ := h.order q
  obtain ⟨h₁,h₂⟩ := tail_loss q h hs e hθ' h₀ hg
  refine ⟨h₁,h₂,count_high q h hs e hθ' h₀ hg,?_⟩
  have hm : B d (level f p) p ≤ B d (strong p) p+
      0.468*max 0 (s-size d (strong p))+0.0001*max 0 (s-size d (top p))+8*power d (-0.241) := by
    unfold band at h₁ h₂
    rw [show strong p = level 0.35 p from rfl] at h₁ ⊢
    linarith only [h₁,h₂,level_mass d p ha,level_mass d p hb,level_mass d p hc,
      level_mass d p hf,level_mass d p (by norm_num : (0.00001:ℝ) ≤ 0.35)]
  refine ⟨hm,?_⟩
  rw [strong_mass d p (l/(1+l))] at hm
  linarith only [hm,absorb q _ hθ hθ' h₀.2.1 h₀.2.2.2.1 h₀.2.2.2.2.1]

theorem high_bounds (q : Degree d) (h : Levels d a b c f) (hs : Scale d s)
    (e : Supersolution G l p) (hu : l ≤ exp (5*log (L d)/L d))
    (hh : Concentrated d l p) (h₀ : Close d s (l/(1+l)) p)
    (h₁ : Second d s (l/(1+l)) a b c f p) :
    L d-0.1 ≤ B d (level f p) p ∧ B d (level f p) p ≤ L d+2*log (L d) := by
  have hin (i) (hi : i ∈ level (power d (-β)) p) : power d (-β)/2 ≤ p i := by
    linarith only [(e.sites i).1,(mem_filter.mp hi).2]
  have hout (i) (hi : i ∉ level (power d (-β)) p) : p i ≤ power d (-β) :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hf : f ≤ power d (-β) := h.hf.2.trans (rpow_le_rpow_of_exponent_le q.one
    (by norm_num [β]))
  refine ⟨(hh _ hin hout).1.trans (mass_mono d e hf),?_⟩
  have h₂ : power d (-0.241) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
  exact h₁.2.2.2.2.trans (by linarith only [h₂,theta_scale q hs e.activity hu,
    h₀.2.2.2.1,h₀.2.2.2.2.1,le_max_left (0:ℝ) (s-size d (strong p)),q.loglo])

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.second
#print axioms Transition.Field.Fine.Refined.high_bounds
