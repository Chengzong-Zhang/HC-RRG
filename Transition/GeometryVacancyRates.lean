import Transition.GeometryExponent

namespace Transition.Vacancy
noncomputable section
open Real Filter
variable {d : ℕ} {β : ℝ}

def cap (d : ℕ) (a : ℝ) := 10*L d*power d (-1+a)
def trunc (d : ℕ) (β : ℝ) := power d (-2*β)
def error (d : ℕ) (β : ℝ) := power d (-1-β)

theorem slack (hβ : 0 < β) :
    ∀ᶠ d in atTop, 100000*(L d)^2 < power d β := by
  filter_upwards [large_degree,(log_power_small (by positivity : 0 < β/2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))] with d hd hh
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hL : 0 < L d := by linarith [hd.2]
  have hi : L d * power d (-(β/2)) < 0.001 := hh
  have hl : L d < 0.001 * power d (β/2) := by
    unfold power at *
    rw [rpow_neg hp.le,← div_eq_mul_inv] at hi
    exact (div_lt_iff₀ (by positivity)).mp hi
  have he : power d β = power d (β/2)^2 := by
    unfold power
    rw [sq,← rpow_add hp,add_halves]
  rw [he]
  linarith only [pow_lt_pow_left₀ hl hL.le (by decide : (2:ℕ) ≠ 0),sq_nonneg (L d)]

theorem cap_rates (hd : 2 ≤ d) (hL : 100000000 ≤ L d) (hβ : 0 < β)
    (hu : β ≤ 0.001) (hs : 100000*(L d)^2 < power d β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ β) :
    0 ≤ cap d a ∧ cap d a ≤ 1/2 ∧
    6*L d*cap d a+1/d < power d (-1+a+β)/1000 := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < (d:ℝ) := by linarith
  have h₂ : 0 < L d := by linarith
  have h₃ : 0 < power d (-1+a) := by unfold power; positivity
  have h₄ : 1/(d:ℝ) ≤ power d (-1+a) := by
    unfold power
    simpa only [Real.rpow_neg hp.le, Real.rpow_one, one_div] using (rpow_le_rpow_of_exponent_le h₁ (show (-1:ℝ) ≤ -1+a by linarith))
  have h₅ : power d (-1+a+β) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos h₁ (by linarith)
  have h₆ : power d (-1+a+β) = power d (-1+a) * power d β := rpow_add hp _ _
  have h₇ : 6*L d*cap d a+1/d < power d (-1+a+β)/1000 := by
    rw [h₆]
    unfold cap
    have hh : 1 ≤ (L d)^2 := one_le_pow₀ (by linarith)
    linarith only [mul_lt_mul_of_pos_left hs h₃,h₄,mul_le_mul_of_nonneg_left hh h₃.le,h₃]
  have hc : 0 ≤ cap d a := by unfold cap; positivity
  exact ⟨hc,by linarith only [mul_le_mul_of_nonneg_right hL hc,h₇,h₅,
    (by positivity : 0 ≤ 1/(d:ℝ))],h₇⟩

theorem product_rate (hd : 2 ≤ d) (hu : β ≤ 0.001) :
    power d (-1+β)/1000 ≤
      (error d β)^2/(8*(power d (-1.45)+trunc d β*error d β)) := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < (d:ℝ) := by linarith
  have h : power d (-1.45) ≤ trunc d β*error d β := by
    unfold trunc error power
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hh : power d (-1+β)*trunc d β = error d β := by
    unfold error trunc power
    rw [← rpow_add hp]
    congr 1
    ring
  have h₀ : 0 < power d (-1+β) := by unfold power; positivity
  have h₂ : 0 < power d (-1.45) := by unfold power; positivity
  apply (le_div_iff₀ (by linarith : 0 < 8*(power d (-1.45)+trunc d β*error d β))).mpr
  linarith only [mul_le_mul_of_nonneg_left h h₀.le,congrArg (· * error d β) hh,
    sq_nonneg (error d β)]

theorem exceptional_rate (hd : 2 ≤ d) (hL : 100000000 ≤ L d) :
    6*L d*cap d 0+1/d < 0.2*L d*(L d^2/d)-power d (-1.4)*exp (0.2*L d) := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < (d:ℝ) := by linarith
  have h : power d (-1.4)*exp (0.2*L d) ≤ 1/d := by
    have he : exp (0.2*L d) = power d 0.2 := by
      rw [power,rpow_def_of_pos hp,mul_comm]; rfl
    rw [he,power,power,← rpow_add hp]
    simpa only [Real.rpow_neg hp.le, Real.rpow_one, one_div] using (rpow_le_rpow_of_exponent_le h₁ (show (-1.4:ℝ)+0.2 ≤ -1 by norm_num))
  have hc : cap d 0 = 10*L d*(1/d) := by simp [cap,power,Real.rpow_neg hp.le]
  have h₂ : 60*L d^2+2 < 0.2*L d*L d^2 := by
    linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg (L d)),
      (one_le_pow₀ (show 1 ≤ L d by linarith) : 1 ≤ L d ^ 2)]
  rw [hc]
  have h₃ := div_lt_div_of_pos_right h₂ hp
  simp only [div_eq_mul_inv] at h h₃ ⊢
  linarith only [h,h₃]
end
end Transition.Vacancy
#print axioms Transition.Vacancy.cap_rates
#print axioms Transition.Vacancy.product_rate
#print axioms Transition.Vacancy.exceptional_rate

