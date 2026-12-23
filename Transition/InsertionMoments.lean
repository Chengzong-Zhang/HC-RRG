import Transition.InsertionTail
import Transition.RootSpec

namespace Transition
noncomputable section
open Real

theorem insertion_mean_log_bounds {p θ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 0.001)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    -θ*p-2*p^2 ≤ Real.log (1-θ*p) ∧ Real.log (1-θ*p) ≤ -θ*p := by
  have hT : θ*p ≤ p := by nlinarith only [mul_le_mul_of_nonneg_right hθ' hp]
  have h₀ : 0 < 1-θ*p := by linarith
  have h₁ := Real.one_sub_inv_le_log_of_pos h₀
  have h₂ := Real.log_le_sub_one_of_pos h₀
  refine ⟨le_trans ?_ h₁,by linarith only [h₂]⟩
  rw [inv_eq_one_div,le_sub_iff_add_le]
  have hh : 1 / (1-θ*p) ≤ 1+θ*p+2*p^2 := by
    apply (div_le_iff₀ h₀).mpr
    have ht : (θ*p)^2 ≤ p^2 := pow_le_pow_left₀ (mul_nonneg hθ hp) hT 2
    have htp := mul_le_mul_of_nonneg_right (show θ*p ≤ 0.001 by linarith) (sq_nonneg p)
    nlinarith only [ht,htp,sq_nonneg p]
  linarith only [hh]

theorem insertion_second_ratio (d : ℕ) (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 0.001)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 21/41) (hdp : (d:ℝ)*p ≤ 2.01*L d) :
    ((1-(2*θ-θ^2)*p)/(1-θ*p)^2)^d ≤ Real.exp (0.53*L d) := by
  have hθ₁ : θ ≤ 1 := by linarith
  have hT := mul_le_mul_of_nonneg_right hθ₁ hp
  have hbase : 0.999 ≤ 1-θ*p := by linarith only [hT,hp']
  have hs : 0 < 1-θ*p := by linarith
  have he : (1-(2*θ-θ^2)*p)/(1-θ*p)^2 =
      1+θ^2*p*(1-p)/(1-θ*p)^2 := by field_simp; ring
  have hn : 0 ≤ θ^2*p*(1-p) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hp) (by linarith)
  have hb : θ^2*p*(1-p)/(1-θ*p)^2 ≤ 0.263*p := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    have h₁ := pow_le_pow_left₀ hθ hθ' 2
    have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.999 by norm_num) hbase 2
    have h₃ := mul_le_of_le_one_right (show 0 ≤ θ^2*p by positivity) (by linarith : 1-p ≤ 1)
    linarith only [h₃,mul_le_mul_of_nonneg_right h₁ hp,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 0.263*p by positivity),hp]
  rw [he]
  calc
    _ ≤ Real.exp (0.263*p)^d := by
      apply pow_le_pow_left₀ (by positivity)
      exact (add_le_add_left hb _).trans
        (by simpa only [add_comm] using Real.add_one_le_exp (0.263*p))
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hd₀ : 0 ≤ (d:ℝ)*p := by positivity
      have hL : 0 ≤ L d := by linarith only [hdp,hd₀]
      linarith only [hdp,hL]

/-- Preserve the leading coefficient in the exponent for the short layers. -/
theorem insertion_second_ratio_sharp (d : ℕ) {p θ : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 0.001) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ((1-(2*θ-θ^2)*p)/(1-θ*p)^2)^d ≤
      Real.exp (θ^2*((d:ℝ)*p)+4*d*p^2) := by
  have hθp : θ*p ≤ p := mul_le_of_le_one_left hp hθ'
  have h₀ : 0 < 1-p := by linarith
  have h₁ : 0 < 1-θ*p := by linarith
  have hs : (1-p)^2 ≤ (1-θ*p)^2 :=
    pow_le_pow_left₀ h₀.le (sub_le_sub_left hθp _) 2
  have hl : 1 ≤ (1+4*p)*(1-p)^2 := by
    have hpp := mul_le_mul_of_nonneg_left hp' hp
    have hppp : 0 ≤ p^3 := by positivity
    nlinarith only [hp,hpp,hppp]
  have hu : 1/(1-θ*p)^2 ≤ 1+4*p := by
    apply (div_le_iff₀ (sq_pos_of_pos h₁)).mpr
    exact hl.trans (mul_le_mul_of_nonneg_left hs (by linarith))
  have hθ₂ : θ^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hθ hθ' 2
  have ht : θ^2*p*(1-p)/(1-θ*p)^2 ≤ θ^2*p+4*p^2 := by
    calc
      _ = (θ^2*p)*(1-p)*(1/(1-θ*p)^2) := by ring
      _ ≤ (θ^2*p)*(1-p)*(1+4*p) := by
        exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (θ^2*p)*(1+4*p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (show 0 ≤ 1+4*p by linarith) (show 1-p ≤ 1 by linarith))
          (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hθ₂ (sq_nonneg p)]
  have he : (1-(2*θ-θ^2)*p)/(1-θ*p)^2 =
      1+θ^2*p*(1-p)/(1-θ*p)^2 := by field_simp; ring
  rw [he]
  calc
    _ ≤ Real.exp (θ^2*p+4*p^2)^d := by
      apply pow_le_pow_left₀ (by positivity)
      exact (add_le_add_left ht 1).trans (by linarith only [Real.add_one_le_exp (θ^2*p+4*p^2)])
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end
end Transition
