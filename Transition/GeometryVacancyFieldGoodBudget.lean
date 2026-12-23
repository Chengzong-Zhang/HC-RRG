import Transition.GeometryVacancyFieldRates
import Transition.GeometryVacancyTests
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {d n : ℕ} {β : ℝ} {Y : Finset (Fin n)}

theorem good_budget (w : Wide d β) {m v : ℝ} (hm : m ≤ 2*L d) (hv : 0.486 ≤ v) :
    y d β*v*(m-√(y d β)) <
      y d β*(v-23*y d β)*m-power d (-β/5) := by
  have r := w.toReady
  have hp : 0 < y d β := rpow_pos_of_pos r.hp _
  have h₀ : √(y d β) = power d (-(β/100)/2) := by
    rw [sqrt_eq_rpow,y,power,power,← Real.rpow_mul r.hp.le]
    congr 1
    ring
  have h₁ : 100000*L d^2*y d β ≤ √(y d β) := by
    rw [h₀]
    exact w.budget (by linarith [r.pos])
  have h₂ : 100000*L d^2*power d (-β/5) ≤ y d β*√(y d β) := by
    rw [h₀,y,power,power,power,← Real.rpow_add r.hp]
    exact w.budget (by linarith [r.pos])
  have hL := r.hL
  have h₃ : L d ≤ L d^2 := by nlinarith
  have h₄ : 1 ≤ L d^2 := one_le_pow₀ r.hL
  have h₅ : 0 ≤ power d (-β/5) := rpow_nonneg r.hp.le _
  have hh : 0 < √(y d β) := by positivity
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right h₄ h₅,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (y d β)),mul_le_mul_of_nonneg_right hm
      (sq_nonneg (y d β)),mul_le_mul_of_nonneg_right hv (mul_pos hp hh).le,
    mul_pos hp hh]

theorem test_nonempty (r : Ready d β) (hy : y d β ≤ 0.01) (hf : 1 ≤ y d β^2*N n d)
    (hY : Y.card = ⌊y d β*N n d⌋₊) : Y.Nonempty := by
  have hp : 0 ≤ y d β := rpow_nonneg r.hp.le _
  have hn : 0 ≤ N n d := by unfold N; positivity
  have hh : y d β^2 ≤ y d β := by nlinarith
  exact card_pos.mp (hY.symm ▸ Nat.floor_pos.mpr (hf.trans (mul_le_mul_of_nonneg_right hh hn)))

theorem violations_upper (r : Ready d β) (hn : 0 < n)
    (hY : Y.card = ⌊y d β*N n d⌋₊) {a : ℝ} (ha : 0 ≤ a)
    {p A : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 0.514)
    (h : ∀ i ∈ Y, A i ≤ (1-p i)*a) :
    (d:ℝ)/n*(∑ i ∈ Y, A i) ≤ y d β*(1-wMean Y p)*a := by
  have hd := r.hp
  have hn' : (0:ℝ) < n := by positivity
  have hv : 0 ≤ 1-wMean Y p := by linarith [(wmean_range Y hp).1]
  have hc : (Y.card:ℝ)*wMean Y p = ∑ i ∈ Y, p i := by
    by_cases h : Y.card = 0
    · simp [card_eq_zero.mp h]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)
  have hh : (d:ℝ)/n*Y.card ≤ y d β := by
    rw [hY]
    have h₀ : 0 < y d β := rpow_pos_of_pos r.hp _
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by unfold N; positivity : 0 ≤ y d β*N n d))
      (by positivity : 0 ≤ (d:ℝ)/n)).trans_eq ?_
    unfold N
    field_simp <;> ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity : 0 ≤ (d:ℝ)/n)).trans ?_
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← hc]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hv ha)]

end
end Transition.Field
#print axioms Transition.Field.good_budget

