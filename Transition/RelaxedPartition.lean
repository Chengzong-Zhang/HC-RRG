import Transition.RelaxedThin
import Mathlib.Data.Nat.Choose.Sum
namespace Transition.Relaxed
open P8Hardcore Finset Real
noncomputable section
open Classical

/-- Tilt the binomial sum by 1/d. This handles the empty layer as well. -/
theorem truncated_binomial {n j : ℕ} (hj : j ≤ n) {d z : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z) :
    ∑ i ∈ range (j+1), (n.choose i:ℝ) * z^i ≤ d^j * (z/d+1)^n := by
  have hp : 0 < d := by linarith
  rw [add_pow,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hj)) (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  rw [one_pow,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hd (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity))
  rw [div_pow]
  exact le_of_eq (by field_simp; ring)

theorem truncated_exp {n j m : ℕ} (hj : j ≤ n) {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : 0 ≤ z) :
    (∑ i ∈ range (j+1), (n.choose i:ℝ) * z^i) * (1+z)^m ≤
      exp (j * L d + z*N n d + m*z) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by positivity
  have h1 : (z/(d:ℝ)+1)^n ≤ exp (z*N n d) := by
    rw [N,show z * ((n:ℝ)/d) = n*(z/d) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  have h2 : (1+z)^m ≤ exp (m*z) := by
    rw [exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  rw [exp_add,exp_add,L,exp_nat_mul,exp_log hp]
  exact mul_le_mul ((truncated_binomial hj hd' hz).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))) h2 (by positivity) (by positivity)

theorem basin_scale {n j m d : ℕ} (hd : 0 < d) (hL : 1 ≤ L d)
    {z : ℝ} (hz : 0 ≤ z) (hj : j ≤ n) (hj' : (j:ℝ) ≤ z*N n d)
    (hm : (m:ℝ) ≤ 2*L d*N n d) :
    (∑ i ∈ range (j+1), (n.choose i:ℝ) * z^i) * (1+z)^m ≤
      exp (4*z*(N n d*L d)) := by
  have hn : 0 ≤ N n d := by unfold N; positivity
  refine le_trans (truncated_exp hj hd hz) (exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_right hm hz,mul_le_mul_of_nonneg_right hj'
    (show 0 ≤ L d by linarith),mul_le_mul_of_nonneg_left hL (mul_nonneg hz hn)]

theorem scale_tail {c A r B : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r*A)
    (hc : Real.log 3 ≤ c*A) (hb : B ≤ exp (-(r+2*c)*A)) :
    exp (-2*c*A) + ⌈exp (r*A)⌉₊ * B ≤ exp (-c*A) := by
  have ht : (⌈exp (r*A)⌉₊:ℝ) ≤ 2*exp (r*A) := by
    linarith [Nat.ceil_lt_add_one (exp_pos (r*A)).le,one_le_exp_iff.mpr hr]
  have hh := mul_le_mul ht hb hB (by positivity : 0 ≤ 2*exp (r*A))
  rw [mul_assoc,← exp_add,show r*A + -(r+2*c)*A = -2*c*A by ring] at hh
  have h1 := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc) (exp_pos (-2*c*A)).le
  rw [exp_log (by norm_num : (0:ℝ)<3),← exp_add,show c*A + -2*c*A = -c*A by ring] at h1
  linarith

theorem max_start_scales {n m j d : ℕ} [NeZero n] (G : Graph n)
    (hd : 0 < d) (hL : 1 ≤ L d) {z r c : ℝ} (hz : 1 ≤ z) (hr : 0 ≤ r)
    (hc : Real.log 3 ≤ c*(N n d*L d))
    (hj : j ≤ n) (hj' : (j:ℝ) ≤ z*N n d) (hm : (m:ℝ) ≤ 2*L d*N n d)
    (hs : ∃ U : State G, m ≤ U.val.card) (hu : ∀ U : State G, U.val.card ≤ m+j)
    (hZ : exp ((4*z+2*c)*(N n d*L d)) ≤ partition G (fun _ => z))
    (hw : ∀ S : State G, S.val.card = m →
      W G S false j z ≤ exp (-(r+2*c)*(N n d*L d))) : MaxStart G d z r c := by
  have hz' : 0 ≤ z := by linarith
  have hn : 0 ≤ N n d := by unfold N; positivity
  have hL' : 0 ≤ L d := by linarith
  refine max_start G hz hs hu (j:=j) ?_
  intro S hS
  rw [mul_assoc r,mul_assoc (-c)]
  refine le_trans (add_le_add ?_ (le_refl _))
    (scale_tail (W_nonneg G S false j hz') (mul_nonneg hr (mul_nonneg hn hL')) hc (hw S hS))
  rw [div_le_iff₀ ((exp_pos _).trans_le hZ)]
  refine le_trans (basin_scale hd hL hz' hj hj' hm) (le_trans ?_
    (mul_le_mul_of_nonneg_left hZ (exp_nonneg _)))
  rw [← exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))
end
end Transition.Relaxed
