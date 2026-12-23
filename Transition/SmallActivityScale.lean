import Transition.SmallActivityVacant
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {n : ℕ} {q m c : ℝ}

theorem field_bound (hq : 0 < q) (hq' : q ≤ 1) (hm : 0 < m) (hc : c = 1000/q^2)
    {t b v : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : v ≤ 1.05)
    (hb : q*|b| ≤ m) : v * exp (t*(b/(c*m))) ≤ 2 := by
  have hc' : 0 < c := by rw [hc]; positivity
  have hh : 10 ≤ q*c := by
    rw [hc,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < q^2)]
    nlinarith only [mul_le_mul_of_nonneg_left hq' hq.le,hq]
  have hb' : b/(c*m) ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity : 0 < c*m)]
    apply le_of_mul_le_mul_left _ hq
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self b) hq.le,hb,mul_le_mul_of_nonneg_right hh hm.le]
  have hx : t*(b/(c*m)) ≤ 1/10 := (mul_le_mul_of_nonneg_left hb' ht.1).trans
    (mul_le_of_le_one_left (by norm_num) ht.2)
  have he : exp (1/10) ≤ 3/2 := by
    have h := Real.add_one_le_exp (-(1/10))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
    linarith
  exact (mul_le_mul hv ((Real.exp_le_exp.mpr hx).trans he)
    (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem cost_sum (hq : 0 < q) (hm : 0 < m) (hc : c = 1000/q^2)
    (B : Finset (Fin n)) (b D : Fin n → ℝ) (hz : ∀ i, i ∉ B → b i = 0)
    (hb : ∀ i ∈ B, q^2 * (b i)^2 ≤ D i) :
    502 * (∑ i, (b i / (c*m))^2) ≤ (∑ i ∈ B, D i) / (c*m^2) := by
  have hc' : 0 < c := by rw [hc]; positivity
  have hz' : (∑ i, (b i / (c*m))^2) = ∑ i ∈ B, (b i / (c*m))^2 :=
    (sum_subset (subset_univ B) fun i _ hi => by simp [hz i hi]).symm
  rw [hz',mul_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hb i hi) (by positivity))
  refine (mul_le_mul_of_nonneg_right (by norm_num : (502:ℝ) ≤ 1000) (sq_nonneg _)).trans_eq ?_
  rw [hc,div_pow]
  field_simp <;> ring
end
end Transition.Local
#print axioms Transition.Local.cost_sum
