import Transition.GeometryVacancyFineRateUnion
namespace Transition.Field.Fine.Rate
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

theorem log_1000 : log (1/0.001) ≤ 7 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/0.001)]
  rw [show (7:ℝ)=(7:ℕ)*1 by norm_num,exp_nat_mul]
  exact le_trans (by norm_num : (1:ℝ)/0.001 ≤ 2.7^7)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

theorem log_105000 : log 105000 ≤ 12 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 105000)]
  rw [show (12:ℝ)=(12:ℕ)*1 by norm_num,exp_nat_mul]
  exact le_trans (by norm_num : (105000:ℝ) ≤ 2.7^12)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

set_option maxHeartbeats 900000 in
theorem log_08 : log (1/0.08) ≤ 2.53 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/0.08)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.53) 9
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem log_13 : log (1/0.13) ≤ 2.041 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/0.13)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.041) 10
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem log_16 : log (1/0.16) ≤ 1.833 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/0.16)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.833) 10
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem log_18 : log (1/0.18) ≤ 1.715 := by
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 1/0.18)]
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.715) 9
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem log_65 : 0.43 ≤ -log 0.65 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.43)
    (by norm_num : (0.43:ℝ) ≤ 1) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [← log_inv,le_log_iff_exp_le (by norm_num : (0:ℝ) < 0.65⁻¹)]
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem log_502 : 0.689 ≤ -log 0.502 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.689)
    (by norm_num : (0.689:ℝ) ≤ 1) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [← log_inv,le_log_iff_exp_le (by norm_num : (0:ℝ) < 0.502⁻¹)]
  linarith only [h]

end
end Transition.Field.Fine.Rate
#print axioms Transition.Field.Fine.Rate.log_502
#print axioms Transition.Field.Fine.Rate.log_18
