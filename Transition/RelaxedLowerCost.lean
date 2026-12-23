import Transition.RelaxedUpperCost
namespace Transition.Relaxed
open Real Filter
noncomputable section
open Classical
variable {d : ℕ} {B : ℝ}

theorem coarse_first_budget :
    ∀ᶠ d : ℕ in atTop, 32*(1+0.09*L d) ≤ (d:ℝ)*power d (-0.302)^2 := by
  filter_upwards [large_degree,(log_times_power (a:=0.396) (by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/64))]
    with d hd h
  have h1 : 1 ≤ L d := by linarith [hd.2]
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hz : 0 < power d (-0.396) := by unfold power; positivity
  have hp : (d:ℝ)*power d (-0.302)^2*power d (-0.396) = 1 := by
    unfold power
    rw [sq,← Real.rpow_add hd',mul_assoc,← Real.rpow_add hd',
      show (-0.302:ℝ)+ -0.302 + -0.396 = -1 by norm_num,Real.rpow_neg_one,
      mul_inv_cancel₀ hd'.ne']
  apply le_of_mul_le_mul_right _ hz
  rw [hp]
  linarith [mul_le_mul_of_nonneg_right h1 hz.le]

theorem coarse_second_budget :
    ∀ᶠ d : ℕ in atTop,
      2*power d (-0.33)*(1+L d)+power d (-0.15)+power d (-0.15) ≤ power d (-0.14) := by
  filter_upwards [large_degree,coarse_rate,
    (neg_power_limit (a:=0.01) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))]
    with d hd hr h
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have h2 : power d (-0.302) ≤ power d (-0.15) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hp : power d (-0.01)*power d (-0.14) = power d (-0.15) := by
    unfold power
    rw [← Real.rpow_add hd']
    norm_num
  linarith [mul_le_mul_of_nonneg_right h.le (by unfold power; positivity : 0 ≤ power d (-0.14))]

theorem fine_first_budget (hd : 0 < d) (hl : 100000000 ≤ L d) (hb : 1 ≤ B) :
    32*(1+(5/L d)*L d) ≤ (d:ℝ)*(B*L d*zeta d)^2 := by
  have hp : 0 < L d := by linarith
  have hz : (zeta d)^2 = ((d:ℝ)*L d)⁻¹ := by
    unfold zeta
    rw [sq,← Real.rpow_add (by positivity : 0 < (d:ℝ)*L d),
      show (-0.5:ℝ)+ -0.5 = -1 by norm_num,Real.rpow_neg_one]
  rw [div_mul_cancel₀ _ hp.ne',mul_pow,hz,
    show (d:ℝ)*((B*L d)^2*((d:ℝ)*L d)⁻¹) = B^2*L d by field_simp; ring]
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n:=2)) hp.le]
end
end Transition.Relaxed
