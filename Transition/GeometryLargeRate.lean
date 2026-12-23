import Transition.GeometryRate

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

def cutCenter (n d i j k : ℕ) : ℝ :=
  ((d : ℝ)^2 * ((i : ℝ) * j) - (d : ℝ) * k) / ((n : ℝ) * d - 1)

def cutMean (n d i j : ℕ) : ℝ := (d:ℝ)/n*((i:ℝ)*j)
def cutRadius (n d i j : ℕ) (t : ℝ) : ℝ :=
  t*cutMean n d i j+900*L d*((i:ℝ)+j)/t

theorem cut_center_error (hn : 1 < n*d) {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) :
    |cutCenter n d i j k-cutMean n d i j| ≤ 2 := by
  have hnd : (2:ℝ) ≤ (n:ℝ)*d := by exact_mod_cast (show 2 ≤ n*d from hn)
  have h : 0 < (n:ℝ)*d-1 := by linarith
  have hn' : 0 < n := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hn
  have hn'' : 0 < (n:ℝ) := by positivity
  have he : cutCenter n d i j k-cutMean n d i j =
      (cutMean n d i j - (d:ℝ)*k)/((n:ℝ)*d-1) := by
    unfold cutCenter cutMean
    field_simp
    ring
  have hm : cutMean n d i j ≤ (n:ℝ)*d := by
    unfold cutMean
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr hi) (Nat.cast_le.mpr hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity : 0 ≤ (d:ℝ)/n)).trans_eq ?_
    field_simp
    ring
  have hm' : 0 ≤ cutMean n d i j := by unfold cutMean; positivity
  have hk' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg (α:=ℝ) d)
  rw [he,abs_div,abs_of_pos h,div_le_iff₀ h,abs_le]
  constructor <;> linarith only [hnd,hm,hm',hk',mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg k)]

theorem cut_bernstein_rate {u a t : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (ht : 0 < t) (ht' : t ≤ 1) :
    let z := t*u+900*a/t
    7*a ≤ z^2/(128*(u+z)) := by
  intro z
  have hz : 0 < z := by unfold z; positivity
  have h₁ : t*u*(900*a/t) = 900*a*u := by field_simp; ring
  have h₂ : 900*a ≤ 900*a/t := le_div_self (by positivity) ht ht'
  have h₃ : z^2 = (t*u)^2 + t*u*(900*a/t) + z*(900*a/t) := by unfold z; ring
  apply (le_div_iff₀ (by positivity : 0 < 128*(u+z))).mpr
  rw [h₁] at h₃
  calc
    _ ≤ 900*a*(u+z) := by
      rw [show 7*a*(128*(u+z)) = 896*a*(u+z) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ha.le) (by positivity)
    _ = 900*a*u + z*(900*a) := by ring
    _ ≤ (t*u)^2 + 900*a*u + z*(900*a/t) :=
      add_le_add (le_add_of_nonneg_left (sq_nonneg _)) (mul_le_mul_of_nonneg_left h₂ hz.le)
    _ = _ := h₃.symm

theorem cut_binomial (hn : 0 < n) (hd : 0 < d) (i : ℕ) :
    (n.choose i:ℝ) ≤ exp (1.02*L d*i+N n d) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hp : power d (-0.02) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd : (1:ℝ) ≤ d) (by norm_num)
  refine (joint_binomial hn hd i).trans (exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonneg_left (joint_entropy hd
    (show 0 ≤ (i:ℝ)/N n d by positivity)) hN.le).trans ?_
  rw [mul_add,mul_left_comm (N n d) (1.02*L d),mul_div_cancel₀ _ hN.ne']
  exact add_le_add le_rfl (mul_le_of_le_one_right hN.le hp)

end
end Transition
#print axioms Transition.cut_bernstein_rate


