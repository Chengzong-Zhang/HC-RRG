import Transition.GeometryVacancyFineNearDensity
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

theorem log_bound (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (h₁ : 1/2 ≤ t*a) (h₂ : 1/2 ≤ t*b) (he : |a-b| ≤ D) :
    |log a-log b| ≤ 2*t*D := by
  have hh (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1/2 ≤ t*y) (he : x-y ≤ D) :
      log x-log y ≤ 2*t*D := by
    rw [← log_div hx.ne' hy.ne']
    refine (log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    linarith only [he,mul_le_mul_of_nonneg_right h hD]
  obtain ⟨h₃,h₄⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [hh b a hb ha h₁ (by linarith only [h₃])],hh a b ha hb h₂ h₄⟩

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem target_lower : 0.99 ≤ L d^2*target d l H p := by
  have h₀ : 0 < L d := by linarith only [W.q.hl]
  have h₁ := exp_le_exp.mpr (show 0 ≤ L d+2*log (L d)-B d H p by linarith only [W.mass.2])
  rw [exp_zero,sub_eq_add_neg,exp_add,exp_add,two_mul,exp_add,exp_log h₀,L,exp_log W.q.hp] at h₁
  have h₂ : 1 ≤ L d^2*(d*exp (-B d H p)) := by unfold L; linarith only [h₁]
  unfold target
  rw [mul_left_comm]
  exact W.factor_bounds.1.trans (le_mul_of_one_le_right (by linarith only [W.factor_bounds.1]) h₂)

theorem match_log :
    |log (M d H p)-(log l+L d-B d H p-M d H p)| ≤ power d (-0.242) := by
  have hl : 0 < L d := by linarith only [W.q.hl]
  have hD : 0 ≤ power d (-0.243) := rpow_nonneg W.q.hp.le _
  have h₀ : 1/2 ≤ L d^2*M d H p := by
    linarith only [W.target_lower,mul_le_mul_of_nonneg_left
      (abs_le.mp W.matching).1 (sq_nonneg (L d)),
      W.q.decay (by decide : 2 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.243)]
  have hp : 0 < target d l H p := mul_pos
    (by linarith only [W.factor_bounds.1] : 0 < factor d l H p)
    (mul_pos W.q.hp (exp_pos _))
  have hh := log_bound W.small_mass.1 hp (by positivity)
    h₀ (by linarith only [W.target_lower]) W.matching
  have h₁ : log (target d l H p) = log l+L d-B d H p-M d H p := by
    unfold target factor
    have := W.e.activity
    have := W.q.hp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_exp,L]
    ring
  rw [h₁] at hh
  apply hh.trans
  convert W.q.absorb (by decide : 2 ≤ 22) (by norm_num : (10:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.243-0.242) using 1
  ring

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.match_log
