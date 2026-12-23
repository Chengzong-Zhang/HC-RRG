import Transition.GeometryVacancyFineNearEffective
import Transition.GeometryVacancyFineNearLog
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


theorem absorb₂ (q : Degree d) (hθ : 0.499 ≤ θ) (hθ' : θ ≤ 1)
    (ht : t ≤ s+1/d) (hv : v ≤ t) :
    θ*v+0.498*(t-v)+0.468*max 0 (s-t)+0.0001*max 0 (s-v)
      ≤ θ*s+power d (-0.241) := by
  have h₁ : max 0 (s-v) ≤ max 0 (s-t)+(t-v) :=
    max_le (by linarith only [hv,le_max_left (0:ℝ) (s-t)])
      (by linarith only [le_max_right (0:ℝ) (s-t)])
  have h₂ : 1/(d:ℝ) ≤ power d (-0.241) := by
    rw [one_div,← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le q.one (by norm_num)
  have h₃ : 0 ≤ power d (-0.241) := rpow_nonneg q.hp.le _
  have h₄ := mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hv)
  rcases le_total t s with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)] at h₁ ⊢
    linarith only [h₁,h₃,h₄,h,hv,mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonpos.mpr h)] at h₁ ⊢
  linarith only [h₁,h₂,h₄,hv,ht,mul_le_mul_of_nonneg_right hθ' (sub_nonneg.mpr h)]

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem logistic_bounds :
    0.499 ≤ h (log l-M d H p) ∧ h (log l-M d H p) ≤ 1 := by
  have he : h (log l) = l/(1+l) := by rw [h,exp_log W.e.activity]
  have h₀ := logistic_difference (log l) W.small_mass.1
  have h₁ := logistic_inc (sub_le_self (log l) W.small_mass.1.le)
  rw [he] at h₀ h₁
  exact ⟨by linarith only [h₀,W.small_mass.2,W.θlo],h₁.trans (W.θhi.trans (by norm_num))⟩

theorem top_bound :
    B d (top p) p ≤ h (log l-M d H p)*size d (top p)+3*power d (-0.242) := by
  let Y := (top p).filter fun i => z l (p i) < M d H p
  have h₁ := W.shortfall (Y:=Y) (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  unfold Y at h₁
  rw [sum_filter] at h₁
  have h₂ (i : Fin n) : p i ≤ h (log l-M d H p) +
      (if z l (p i) < M d H p then M d H p-z l (p i) else 0) := by
    split
    next hh =>
      have h₃ := logistic_shift (a:=log l-z l (p i)) (b:=log l-M d H p)
        (sub_nonneg.mpr hh.le) (by linarith)
      rw [W.e.logistic] at h₃
      linarith only [h₃]
    next hh =>
      rw [add_zero,← W.e.logistic i]
      exact logistic_inc (by linarith)
  have h₄ := div_le_div_of_nonneg_right (sum_le_sum (s:=top p) (fun i _ => h₂ i)) W.hN.le
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_comm (↑(top p).card : ℝ),
    mul_div_assoc] at h₄
  rw [mass_eq,size]
  exact h₄.trans (add_le_add le_rfl h₁)

theorem finite_profile
    (hh : B d H p ≤ B d (strong p) p+0.468*max 0 (s-size d (strong p))+
       0.0001*max 0 (s-size d (top p))+8*power d (-0.241)) :
    slope d s (M d H p) (log l) ≤ 13*power d (-0.241) ∧
      |Vacancy.mass d p-(L d+log l-log (M d H p))| ≤ power d (-0.242) := by
  have h₀ := absorb₂ W.q W.logistic_bounds.1 W.logistic_bounds.2 W.hot.2.1 W.hot.2.2.2.1
  obtain ⟨h₁,h₂⟩ := abs_le.mp W.match_log
  constructor
  · unfold slope
    linarith only [h₀,h₁,W.top_bound,top_mass d p,hh,W.q.mono (by norm_num : (0.241:ℝ) ≤ 0.242)]
  rw [mass_split d H p]
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.finite_profile
