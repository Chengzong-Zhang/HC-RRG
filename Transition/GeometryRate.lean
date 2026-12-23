import Transition.GeometryExponent
import Transition.RelaxedFirstMoment

namespace Transition
open Real Filter Finset
noncomputable section
variable {n d : ℕ}

theorem joint_binomial (hn : 0 < n) (hd : 0 < d) (k : ℕ) :
    (n.choose k:ℝ) ≤ exp (N n d * (k/N n d * Real.log (exp 1*d/(k/N n d)))) := by
  by_cases hk : k = 0
  · simp [hk]
  have hN : 0 < N n d := by unfold N; positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hp : 0 < (k:ℝ) := by positivity
  refine (Relaxed.binomial_tilt n k (show 0 < (k:ℝ)/n by positivity)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hN.ne',mul_div_cancel₀ _ hn'.ne',
    show exp 1*d/(k/N n d) = exp 1/((k:ℝ)/n) by unfold N; field_simp; ring,
    Real.log_div (exp_pos _).ne' (by positivity),Real.log_exp]
  congr 1
  ring

def jointLogProb (n d i j k : ℕ) (κ : ℝ) :=
    (exp (-κ*L d)-1)*(i:ℝ)^2/(2*N n d)+(exp (-6)-1)*i*j/N n d
      - (-κ*L d)*(k:ℝ)/2-(-6)*(0.001*L d*j)

set_option maxHeartbeats 900000 in
theorem joint_combined (hn : 0 < n) (hd : 0 < d) (i j k : ℕ) (κ : ℝ) :
    (n.choose i:ℝ) * n.choose j * exp (jointLogProb n d i j k κ) ≤
      exp (N n d * jointRate d κ (i/N n d) (j/N n d) (k/(2*N n d))) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have he : exp (-κ*L d) = power d (-κ) := by
    rw [power,Real.rpow_def_of_pos hd',mul_comm]
    rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (joint_binomial hn hd i)
    (joint_binomial hn hd j) (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add,jointLogProb,jointRate,he]
  congr 1
  field_simp
  ring

theorem joint_decay (d : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)*d+1)^6 * exp (-a*n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => ((d:ℝ)+1)^6 * ((n:ℝ)^6 * exp (-a*n))) atTop (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 a ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,show (6:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast,mul_zero]
      using (tendsto_const_nhds (x:=((d:ℝ)+1)^6)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with n hh hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ hh.le
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (exp_nonneg _)

end
end Transition
#print axioms Transition.joint_combined

