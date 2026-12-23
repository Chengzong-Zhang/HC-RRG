import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem early_lower (w : Wide d β) {m R : ℝ}
    (hm : 0 < m) (hu : m ≤ 2*L d) (hl : power d (-β)/2 ≤ l)
    (hR : power d 0.01 ≤ R) (hJ : log (l*R/m) ≤ m+radius d β) :
    0.005*L d ≤ m := by
  have r := w.toReady
  have hd := r.hp
  have h₁ : 0 < power d (-β) := rpow_pos_of_pos hd _
  have h₂ : 0 < power d 0.01 := rpow_pos_of_pos hd _
  have hp : 0 < l := by linarith
  have hq : 0 < R := by linarith
  have h₃ : log (power d (-β)/2) ≤ log l := log_le_log (by positivity) hl
  have h₄ : log (power d 0.01) ≤ log R := log_le_log h₂ hR
  have h₅ : log m ≤ log (power d β) := log_le_log hm (hu.trans (by
    nlinarith [r.margin,r.logbig]))
  have h₆ : radius d β ≤ 1 := by
    have h := w.budget (show -β/2+β/1000 ≤ 0 by linarith [r.pos])
    rw [show power d 0 = 1 from rpow_zero _] at h
    unfold radius tiny
    linarith only [h,mul_nonneg (sq_nonneg (L d)) (show 0 ≤ power d (-β/2) from r.ht.le)]
  rw [log_div h₁.ne' (by norm_num),power,log_rpow hd] at h₃
  rw [power,log_rpow hd] at h₄ h₅
  rw [log_div (mul_pos hp hq).ne' hm.ne',log_mul hp.ne' hq.ne'] at hJ
  unfold L at *
  linarith only [h₃,h₄,h₅,h₆,hJ,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    show 100000000 ≤ log d from r.logbig,
    mul_le_mul_of_nonneg_right r.small (log_nonneg r.one)]

theorem early_budget (w : Wide d β) {m : ℝ} (hm : 0.005*L d ≤ m) :
    y d β*(β*L d+log 2.1) < 0.25*y d β*m-power d (-β/5) := by
  have r := w.toReady
  have hp : 0 < y d β := rpow_pos_of_pos r.hp _
  have h₀ : 0 ≤ power d (-β/5) := rpow_nonneg r.hp.le _
  have h₁ : 100000*L d^2*power d (-β/5) ≤ y d β := w.budget (by linarith [r.pos])
  have h₂ : 1 ≤ L d^2 := one_le_pow₀ r.hL
  have h₃ : β*L d+log 2.1+2 ≤ 0.25*m := by
    linarith only [hm,r.logbig,mul_le_mul_of_nonneg_right r.small (by linarith [r.hL] : 0 ≤ L d),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.1)]
  linarith only [hp,h₀,h₁,mul_le_mul_of_nonneg_right h₂ h₀,mul_le_mul_of_nonneg_left h₃ hp.le]
end
end Transition.Field
#print axioms Transition.Field.early_lower
#print axioms Transition.Field.early_budget
