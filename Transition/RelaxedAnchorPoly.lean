import Transition.RelaxedAnchorSecond
namespace Transition.Relaxed
open Real Filter
noncomputable section
variable {n d m : ℕ} {a ε : ℝ}

def anchorConst (d : ℕ) := 2*((d:ℝ)+1)^4*d^4*exp 4*exp 6

theorem momentPoly_bound (hn : 0 < n) (hd : 0 < d) (hm : m ≤ n) :
    momentPoly n d m ≤ anchorConst d * n^15 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ)+1 ≤ 2*n := by linarith [Nat.cast_le (α:=ℝ) |>.mpr hm]
  have hD : (n:ℝ)*d+1 ≤ (d+1:ℝ)*n := by linarith
  have hE (x : ℝ) (hx : 0 < x) (k : ℕ) :
      exp ((k:ℝ)*(1+Real.log x)) = exp k * x^k := by
    rw [mul_add,mul_one,exp_add,exp_nat_mul,exp_log hx]
  have h4 : exp (4*(1+Real.log ((n:ℝ)*d))) = exp 4 * ((n:ℝ)*d)^4 := by
    simpa using hE ((n:ℝ)*d) (by positivity) 4
  have h6 : exp (6*(1+Real.log n)) = exp 6 * (n:ℝ)^6 := by
    simpa using hE n (by positivity) 6
  rw [momentPoly,anchorPoly,edgePoly,h4,h6]
  have h := pow_le_pow_left₀ (by positivity) hD 4
  refine (mul_le_mul hm' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ exp 4 * ((n:ℝ)*d)^4))
      (by positivity : 0 ≤ exp 6 * (n:ℝ)^6)) (by positivity) (by positivity)).trans_eq ?_
  unfold anchorConst
  ring

theorem moment_decay (hd : 0 < d) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, momentPoly n d m * exp (-a*n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => anchorConst d*((n:ℝ)^15 * exp (-a*n))) atTop (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 15 a ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,show (15:ℝ) = (15:ℕ) by norm_num,Real.rpow_natCast,mul_zero]
      using (tendsto_const_nhds (x:=anchorConst d)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)] with n hh hn m hm
  apply le_trans (mul_le_mul_of_nonneg_right (momentPoly_bound hn hd hm) (exp_nonneg _))
  rw [mul_assoc]
  exact hh.le
end
end Transition.Relaxed
