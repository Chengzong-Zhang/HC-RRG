import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GeomSum
import P8Hardcore.Model

namespace Transition.Empirical
open Classical Finset Real
noncomputable section
set_option maxHeartbeats 1800000

theorem choose_le_e_ratio {n k : ℕ} (hk : 0 < k) :
    (n.choose k:ℝ) ≤ (exp 1*n/k)^k := by
  by_cases hn : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn),Nat.cast_zero]
    positivity
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let x := (k:ℝ)/n
  have hx : 0 < x := div_pos hkp hnp
  have hp : (n.choose k:ℝ)*x^k ≤ exp (k:ℝ) := calc
    _ ≤ ∑ j ∈ range (n+1), x^j*1^(n-j)*n.choose j := by
      simpa only [one_pow,mul_one,mul_comm (n.choose k:ℝ)] using
        single_le_sum (f := fun j => x^j*(1:ℝ)^(n-j)*n.choose j)
          (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hx.le _) (by positivity)) (Nat.cast_nonneg _))
          (mem_range.mpr (Nat.lt_succ_of_le hn))
    _ = (x+1)^n := (add_pow x 1 n).symm
    _ ≤ (exp x)^n := pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _
    _ = exp k := by
      rw [← exp_nat_mul]
      have h : (n:ℝ)*x = k := by dsimp [x]; field_simp [hnp.ne']
      rw [h]
  refine ((le_div_iff₀ (pow_pos hx k)).mpr hp).trans_eq ?_
  rw [show exp (k:ℝ) = (exp 1)^k by rw [← exp_nat_mul,mul_one],← div_pow]
  dsimp [x]
  rw [div_div_eq_mul_div]

def supportPairBase (d : ℕ) := 2*exp 1*(d:ℝ)

theorem support_count_radius (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ d/(4*(2+η)) ∧ supportPairBase d*ρ ≤ 1 ∧
      (exp 1*supportPairBase d)*(supportPairBase d*ρ)^(η/2) ≤ 1/2 := by
  let C := supportPairBase d
  let A := exp 1*C
  have hC : 0 < C := by unfold C supportPairBase; positivity
  have hA : 0 < A := by unfold A; positivity
  let x := (1/(2*A))^(2/η)
  have hx : 0 < x := by unfold x; positivity
  let ρ := min (d/(4*(2+η))) (min (1/C) (x/C))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,min_le_left _ _,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC.le).trans_eq
      (by exact mul_div_cancel₀ 1 hC.ne')
  · have hbound : C*ρ ≤ x := (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')
    change A*(C*ρ)^(η/2) ≤ 1/2
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hbound (by positivity)) hA.le).trans_eq ?_
    dsimp [x]
    rw [← rpow_mul (by positivity : 0 ≤ 1/(2*A)),show (2/η)*(η/2) = 1 by field_simp [hη.ne'],rpow_one]
    field_simp [hA.ne'] <;> ring

theorem support_count_bound {n d h j m : ℕ} (hd : 0 < d) (hn : 0 < n) (hh : 0 < h)
    (hN : n*d = 2*m) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hsmall : (h:ℝ) ≤ ρ*n)
    (hρ₁ : supportPairBase d*ρ ≤ 1)
    (hρ₂ : (exp 1*supportPairBase d)*(supportPairBase d*ρ)^(η/2) ≤ 1/2)
    (hj : (1+η)*h ≤ (j:ℝ)) :
    (n.choose h:ℝ)*(((h*d)^2).choose j:ℝ)*(1/(m:ℝ))^j ≤
      (1/2:ℝ)^h * sqrt (supportPairBase d/n) * h := by
  let C := supportPairBase d
  let A := exp 1*C
  let x := C*((h:ℝ)/n)
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hhp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have hc : 0 < C := by unfold C supportPairBase; positivity
  have ha : 0 < A := by unfold A; positivity
  have hx : 0 < x := by unfold x; positivity
  have hxρ : x ≤ C*ρ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hnp).mpr hsmall) hc.le
  have hx1 : x ≤ 1 := hxρ.trans hρ₁
  have hmp : 0 < (m:ℝ) := by
    have he : (n:ℝ)*d = 2*m := by exact_mod_cast hN
    linarith only [he,mul_pos hnp hdp]
  have hhj : h ≤ j := by
    have he := mul_nonneg hη.le hhp.le
    exact_mod_cast (show (h:ℝ) ≤ j by nlinarith only [he,hj])
  have hjp : 0 < (j:ℝ) := Nat.cast_pos.mpr (hh.trans_le hhj)
  have h₁ := choose_le_e_ratio (n := n) hh
  have h₂ := choose_le_e_ratio (n := (h*d)^2) (hh.trans_le hhj)
  have hx' : exp 1 * (((h*d)^2:ℕ):ℝ) / j * (1/(m:ℝ)) ≤ x := by
    push_cast
    let y := exp 1*(h:ℝ)*(d:ℝ)^2/m
    have he : exp 1*((h:ℝ)*d)^2 / j * (1/(m:ℝ)) = y*((h:ℝ)/j) := by unfold y; ring
    have hy : y = x := by
      have h : (n:ℝ)*d = 2*m := by exact_mod_cast hN
      have hm : (m:ℝ) = n*d/2 := by linarith only [h]
      unfold y x C supportPairBase
      rw [hm]
      field_simp [hdp.ne',hnp.ne'] <;> ring
    rw [he,hy]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hjp).mpr (by exact_mod_cast hhj)) hx.le).trans_eq (mul_one _)
  have hprod : (n.choose h:ℝ)*(((h*d)^2).choose j:ℝ)*(1/(m:ℝ))^j ≤
      A^h*x^(j-h) := by
    have hh₂ : (((h*d)^2).choose j:ℝ)*(1/(m:ℝ))^j ≤ x^j := by
      refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hx' j
    refine (mul_assoc _ _ _).le.trans ((mul_le_mul h₁ hh₂ (by positivity) (by positivity)).trans_eq ?_)
    have hjpow : x^j = x^h*x^(j-h) := by
      rw [← pow_add, Nat.add_sub_of_le hhj]
    rw [hjpow,← mul_assoc,← mul_pow]
    congr 1
    unfold A x
    field_simp [hnp.ne',hhp.ne'] <;> ring
  have hj' : η*h ≤ ((j-h:ℕ):ℝ) := by rw [Nat.cast_sub hhj]; nlinarith only [hj]
  have hj₁ : (1:ℝ) ≤ ((j-h:ℕ):ℝ) := by
    have he : (h:ℝ) < j := by nlinarith only [hj,mul_pos hη hhp]
    have hlt : h < j := by exact_mod_cast he
    exact_mod_cast (show 1 ≤ j-h from by omega)
  have hp : x^(j-h) ≤ (x^(η/2))^h*sqrt x := by
    rw [← rpow_natCast x (j-h),← rpow_natCast (x^(η/2)) h,← rpow_mul hx.le,
      sqrt_eq_rpow,← rpow_add hx]
    exact rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hj',hj₁])
  have hf : A*(x^(η/2)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hxρ (by positivity)) ha.le).trans hρ₂
  have hsqrt : sqrt x ≤ sqrt (C/n)*h := by
    have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hh₂ : sqrt (h:ℝ) ≤ h := (sqrt_le_iff).mpr ⟨hhp.le,by nlinarith only [mul_nonneg hhp.le (sub_nonneg.mpr hh₁)]⟩
    rw [show x = (C/n)*h by unfold x; ring,sqrt_mul (by positivity : 0 ≤ C/n)]
    exact mul_le_mul_of_nonneg_left hh₂ (sqrt_nonneg _)
  refine hprod.trans ((mul_le_mul_of_nonneg_left hp (pow_nonneg ha.le _)).trans ?_)
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hf _) hsqrt (sqrt_nonneg _) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm

theorem small_support_geometric (n : ℕ) :
    (∑ h ∈ range n, (1/2:ℝ)^h*(h:ℝ)) ≤ 8 := by
  calc
    _ ≤ ∑ h ∈ range n, 2*(3/4:ℝ)^h := by
      apply sum_le_sum
      intro h _
      have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) h
      have hh : (h:ℝ) ≤ 2*(3/2:ℝ)^h := by
        rw [show (3/2:ℝ) = 1+1/2 by norm_num]
        linarith only [hb]
      refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
      rw [mul_left_comm,← mul_pow]
      norm_num
    _ ≤ 8 := by
      rw [← mul_sum,geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
      norm_num
      linarith only [pow_nonneg (show (0:ℝ) ≤ 3/4 by norm_num) n]

end
end Transition.Empirical

#print axioms Transition.Empirical.support_count_bound
