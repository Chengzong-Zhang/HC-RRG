import Transition.ScaleRoot
import Transition.Scales
import Mathlib.Data.Nat.Choose.Sum

namespace Transition.Relaxed
open Real Filter Finset
noncomputable section
open Classical
variable {n d k : ℕ} {s : ℝ}

theorem binomial_tilt (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    (n.choose k:ℝ) ≤ exp (n*x - k*Real.log x) := by
  rw [exp_sub,exp_nat_mul,exp_nat_mul,exp_log hx]
  rw [le_div_iff₀ (by positivity : 0 < x^k)]
  by_cases hk : k ≤ n
  · have hp : (n.choose k:ℝ) * x^k ≤ (x+1)^n := by
      rw [add_pow,mul_comm]
      have h := single_le_sum (f:=fun m => x^m * (1:ℝ)^(n-m)*n.choose m)
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
      simpa only [one_pow,mul_one] using h
    exact hp.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    positivity

theorem binomial_scale (hn : 0 < n) (hd : 0 < d) (hs : Scale d s)
    (hk : s*N n d ≤ k) : (n.choose k:ℝ) ≤ exp (k*s/2) := by
  have hp := hs.1
  have hd' : 0 < (d:ℝ) := by positivity
  have he := (scale_eq hd hp).mp hs
  unfold L at he
  refine le_trans (binomial_tilt n k (div_pos hp hd')) (exp_le_exp.mpr ?_)
  rw [Real.log_div hp.ne' hd'.ne']
  have h1 : (n:ℝ)*(s/d) ≤ k := by rw [show (n:ℝ)*(s/d) = s*N n d by unfold N; ring]; exact hk
  linarith [congrArg ((k:ℝ)*·) he]

theorem repel (hn : 0 < n) (he : Even (n*d)) (hk : k ≤ n) :
    (1 - (k:ℝ)^2/n^2)^(n*d/2) ≤ exp (-(k:ℝ)^2*d/(2*n)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hp : 0 ≤ 1 - (k:ℝ)^2/n^2 := sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr (pow_le_pow_left₀ (by positivity) hk' _))
  have heq : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num),Nat.cast_mul,Nat.cast_ofNat]
  have h := add_one_le_exp (-((k:ℝ)^2/n^2))
  rw [add_comm,← sub_eq_add_neg] at h
  refine le_trans (pow_le_pow_left₀ hp h (n*d/2)) ?_
  rw [← exp_nat_mul,heq]
  exact le_of_eq (congrArg Real.exp (by field_simp; ring))

def upperIndex (n d : ℕ) (s : ℝ) := ⌊(s + zeta d/(2*L d))*N n d⌋₊ + 1

theorem first_moment (hn : 0 < n) (hd : 0 < d) (hl : 0 < L d)
    (he : Even (n*d)) (hs : Scale d s) (hlo : L d ≤ s)
    (hk : k = upperIndex n d s) (hkn : k ≤ n) :
    (n.choose k:ℝ) * (1 - (k:ℝ)^2/n^2)^(n*d/2) ≤
      exp (-(zeta d/(4*d))*n) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hz : 0 < zeta d := by unfold zeta; positivity
  have hk' : (s+zeta d/(2*L d))*N n d ≤ k := by
    rw [hk,upperIndex,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hk₀ : s*N n d ≤ k := le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hN.le) hk'
  refine le_trans (mul_le_mul_of_nonneg_left (repel hn he hkn) (Nat.cast_nonneg _))
    (le_trans (mul_le_mul_of_nonneg_right (binomial_scale hn hd hs hk₀)
      (exp_nonneg _)) ?_)
  rw [← exp_add,exp_le_exp]
  have h1 : s+zeta d/(2*L d) ≤ (k:ℝ)*d/n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n)]
    unfold N at hk'
    rw [← mul_div_assoc] at hk'
    exact (div_le_iff₀ (by positivity : (0:ℝ)<d)).mp hk'
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) k)
  have h3 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hlo hN.le).trans hk₀)
    (by positivity : 0 ≤ zeta d/(2*L d))
  have h4 : L d*N n d*(zeta d/(2*L d)) = 2*(zeta d/(4*d))*n := by
    unfold N
    field_simp
    ring
  rw [h4] at h3
  rw [show -(k:ℝ)^2*d/(2*n) = -((k:ℝ)*((k:ℝ)*d/(n:ℝ)))/2 by ring]
  linarith only [h2,h3]

theorem poly_decay (d : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)*d+1)^4 * exp (-a*n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => ((d:ℝ)+1)^4 * ((n:ℝ)^4 * exp (-a*n))) atTop (nhds 0) := by
    have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast,mul_zero]
      using (tendsto_const_nhds (x:=((d:ℝ)+1)^4)).mul hx
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with n hh hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ hh.le
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (exp_nonneg _)
end
end Transition.Relaxed
