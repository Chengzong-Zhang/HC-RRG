import Transition.GeometryRate

namespace Transition
open Real Filter Finset
noncomputable section
variable {d : ℕ}

/-- A single tilting parameter works for every internal-edge count. -/
def thinTilt (d : ℕ) := 4*Real.log (L d)/L d

theorem thin_tilt (hd : 0 < d) (hL : 8 ≤ L d) :
    thinTilt d * L d = 4*Real.log (L d) ∧
    power d (-thinTilt d) = 1/(L d)^4 := by
  have hl : 0 < L d := by linarith
  have h : thinTilt d * L d = 4*Real.log (L d) := div_mul_cancel₀ _ hl.ne'
  refine ⟨h,?_⟩
  unfold power
  rw [Real.rpow_def_of_pos (by positivity),show Real.log d = L d by rfl,
    mul_comm,neg_mul,h,Real.exp_neg,one_div,
    show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hl]

theorem thin_exponent_all {u v : ℝ} (hd : 0 < d) (hL : 8 ≤ L d)
    (hv : 0 ≤ v) (hf : 2*L d+8*Real.log (L d)*(1+v)/L d < u) :
    jointRate d (thinTilt d) u 0 v ≤ -1 := by
  have hl : 0 < L d := by linarith
  have he : 1 ≤ Real.log (L d) :=
    (Real.le_log_iff_exp_le hl).mpr (by linarith [Real.exp_one_lt_d9])
  have he' : 0 ≤ Real.log (L d) := by linarith
  have hu' : 2*L d ≤ u := (le_add_of_nonneg_right (by positivity)).trans hf.le
  have hp : 0 < u := by linarith
  have hbase : Real.log (exp 1*d/u) ≤ L d := by
    rw [Real.log_div (by positivity) hp.ne',Real.log_mul (exp_pos _).ne' (by positivity),
      Real.log_exp,show Real.log d = L d by rfl]
    linarith [(Real.le_log_iff_exp_le hp).mpr (show exp 1 ≤ u by
      linarith [Real.exp_one_lt_d9])]
  have hb : 1/(L d)^4 * u^2 / 2 ≤ (u-2*L d)^2/4+1 := by
    have h2 := pow_le_pow_left₀ (by norm_num) hL 2
    have hm : 1/(L d)^4 ≤ 1/(4*L d^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (L d)),sq_nonneg (L d)]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (sq_nonneg u)) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by norm_num : (0:ℝ)<2),
      div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (u-4*L d),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (u-2*L d)),sq_nonneg (u-2*L d)]
  have ht := (div_lt_iff₀ hl).mp (show 8*Real.log (L d)*(1+v)/L d < u-2*L d by linarith only [hf])
  obtain ⟨hκ,hκ'⟩ := thin_tilt hd hL
  unfold jointRate
  simp only [hκ,hκ',zero_mul,mul_zero,sub_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_left hbase hp.le,sq_nonneg (u-2*L d),
    ht,he,hb,mul_nonneg he' hv]

theorem thin_exponent {u v : ℝ} (hd : 0 < d) (hL : 8 ≤ L d) (_hu : u ≤ 8*L d)
    (hv : 0 ≤ v) (hf : 2*L d+8*Real.log (L d)*(1+v)/L d < u) :
    jointRate d (thinTilt d) u 0 v ≤ -1 :=
  thin_exponent_all hd hL hv hf

end
end Transition
#print axioms Transition.thin_exponent_all
#print axioms Transition.thin_exponent
