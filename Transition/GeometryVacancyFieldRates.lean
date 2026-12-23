import Transition.GeometryVacancyFieldSlack
namespace Transition.Field
noncomputable section
open Real Finset Classical Filter Vacancy
variable {n d : ℕ} {β : ℝ}

structure Wide (d : ℕ) (β : ℝ) : Prop extends Ready d β where
  extra : 100000*L d^2 < power d (β/1000)

theorem wide_eventually (hp : 0 < β) (hu : β ≤ 0.001) : ∀ᶠ d in atTop, Wide d β := by
  filter_upwards [ready_eventually hp hu,slack (by positivity : 0 < β/1000)]
    with d hr hs
  exact ⟨hr,hs⟩

namespace Wide
variable (w : Wide d β)
include w

theorem budget {a b : ℝ} (h : a+β/1000 ≤ b) :
    100000*L d^2*power d a ≤ power d b := by
  refine (mul_le_mul_of_nonneg_right w.extra.le (rpow_nonneg w.hp.le _)).trans ?_
  unfold power
  rw [← rpow_add w.hp,add_comm]
  exact rpow_le_rpow_of_exponent_le w.one h

theorem l1_error {M : ℝ} (hm : M ≤ 2*L d) :
    2*M*(4104*tiny d β*L d^2) ≤ (power d (-β/5))^2 := by
  have hl : 0 < L d := by linarith [w.hL]
  have h₁ := w.budget (show -β/2+β/1000 ≤ -0.45*β by linarith [w.pos])
  have h₂ := w.budget (show -0.45*β+β/1000 ≤ -β/5+-β/5 by linarith [w.pos])
  have hp : 0 ≤ power d (-0.45*β) := rpow_nonneg w.hp.le _
  have hq : 0 ≤ power d (-β/2) := w.ht.le
  have h₃ : L d ≤ L d^2 := by nlinarith [w.hL]
  rw [sq (power d _),show power d (-β/5)*power d (-β/5) =
    power d (-β/5+-β/5) from (rpow_add w.hp _ _).symm]
  unfold tiny
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ hp,mul_le_mul_of_nonneg_left h₁ hl.le,
    mul_nonneg hl.le hp,mul_nonneg (pow_nonneg hl.le 3) hq,
    mul_le_mul_of_nonneg_right hm (mul_nonneg hq (sq_nonneg (L d)))]

theorem distance_error {M : ℝ} (hm : M ≤ 2*L d) :
    4104*tiny d β*L d^2 + (1+M)*(14*power d (-β/3)) ≤ power d (-β/5) := by
  have h₁ := w.budget (show -β/3+β/1000 ≤ -β/5 by linarith [w.pos])
  have h₂ : tiny d β ≤ power d (-β/3) :=
    rpow_le_rpow_of_exponent_le w.one (by linarith [w.pos])
  have h₃ : 1 ≤ L d^2 := one_le_pow₀ w.hL
  have h₄ : L d ≤ L d^2 := by nlinarith [w.hL]
  have hp := w.ht.le.trans h₂
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (L d)),
    mul_le_mul_of_nonneg_right h₃ hp,mul_le_mul_of_nonneg_right h₄ hp,
    mul_le_mul_of_nonneg_right hm hp,mul_nonneg (sq_nonneg (L d)) hp]

theorem early_test : 2*L d*1 ≤ power d (-β)*power d 0.01 := by
  have h := w.budget (show 0+β/1000 ≤ -β+0.01 by linarith [w.small])
  rw [power,rpow_zero,mul_one] at h
  rw [power,power,← rpow_add w.hp]
  unfold power at h
  nlinarith [w.hL]

theorem middle_test : 2*L d*trunc d β ≤ power d (-β)*(power d (-β/5)/2) := by
  have h := w.budget (show -2*β+β/1000 ≤ -β+-β/5 by linarith [w.pos])
  have h₁ : L d ≤ L d^2 := by nlinarith [w.hL]
  have hp : 0 ≤ power d (-2*β) := rpow_nonneg w.hp.le _
  rw [← mul_div_assoc,show power d (-β)*power d (-β/5)=power d (-β+-β/5)
    from (rpow_add w.hp _ _).symm]
  unfold trunc
  linarith only [h,mul_le_mul_of_nonneg_right h₁ hp,mul_nonneg (sq_nonneg (L d)) hp]

theorem small_relative : 7*power d (-β/3) ≤ 1/2 := by
  have h := w.budget (show -β/3+β/1000 ≤ 0 by linarith [w.pos])
  rw [show power d 0 = 1 from rpow_zero _] at h
  have hp : 0 ≤ power d (-β/3) := rpow_nonneg w.hp.le _
  linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ w.hL : 1 ≤ L d^2) hp]
end Wide
end
end Transition.Field
#print axioms Transition.Field.Wide.l1_error
#print axioms Transition.Field.Wide.distance_error
