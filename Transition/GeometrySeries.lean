import Transition.GeometryLoss
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def correction (d : ℕ) := Real.log (L d) - 1 + Real.log 2

variable {d : ℕ} {s σ b a : ℝ}

theorem scale_series (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hlog : 10 ≤ Real.log (L d)) (hs : Scale d s) :
    let E := s/2 - L d + correction d
    0 ≤ E ∧ L d * E ≤ 2 * Real.log (L d) ∧
    |L d * (L d * E - correction d)| ≤ 4*(Real.log (L d))^2 := by
  let T := L d - s/2
  let E := s/2 - L d + correction d
  have hp : 0 < L d := by linarith
  have h1 := (scale_eq hd hs.1).mp hs
  have h2 : E = Real.log (L d / (s/2)) := by
    rw [Real.log_div hp.ne' (by linarith [hs.1] : s/2 ≠ 0),
      Real.log_div hs.1.ne' (by norm_num)]
    unfold E correction
    linarith
  obtain ⟨hlo,hhi,h3⟩ := scale_sandwich hd hl hs
  have ht : 0 ≤ T := by unfold T; linarith
  have ht' : T ≤ Real.log (L d) := by unfold T; linarith
  have h4 : 0 < s/2 := by linarith [hs.1]
  have h5 : T ≤ L d * E := by
    rw [h2]
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp h4)
    rw [inv_div] at h
    have he := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at he
    unfold T
    linarith
  have h6 : s/2 * E ≤ T := by
    rw [h2]
    have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp h4)) h4.le
    rw [mul_sub,mul_div_cancel₀ _ h4.ne'] at he
    unfold T
    linarith
  have he := nonneg_of_mul_nonneg_right (ht.trans h5) hp
  have he' : L d*E ≤ 2 * Real.log (L d) := by
    have hle : L d ≤ s := by linarith
    have he2 : (s/2)*E ≤ Real.log (L d) := h6.trans ht'
    calc
      L d * E ≤ s * E := mul_le_mul_of_nonneg_right hle he
      _ = 2 * (s/2 * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he2 (by norm_num)
  refine ⟨he,he',abs_le.mpr ⟨?_,?_⟩⟩
  · have h7 := mul_le_mul_of_nonneg_left h5 hp.le
    unfold T E at *
    nlinarith only [h7,he',hlog,sq_nonneg (Real.log (L d)-1)]
  · have h7 := mul_le_mul_of_nonneg_left h6 hp.le
    have h8 := mul_le_mul ht' he' (mul_nonneg hp.le he) (by linarith : 0 ≤ Real.log (L d))
    have h9 := mul_nonneg hp.le he
    unfold T E at *
    nlinarith only [h7,h8,h9,sq_nonneg (Real.log (L d))]

theorem logistic_cubic (x : ℝ) :
    |h x - 1/2 - x/4| ≤ |x|^3 := by
  obtain ⟨u,hu,he⟩ := quadratic_mvt h logisticD logisticDD 0 x
    (fun _ _ => logistic_hasDeriv _) (fun _ _ => logisticD_hasDeriv _)
  have h0 : h 0 = 1/2 := by norm_num [h]
  have hd : logisticD 0 = 1/4 := by norm_num [logisticD,h0]
  rw [zero_add,zero_add,h0,hd] at he
  have hh : |h (u*x) - h 0| ≤ |u*x| / 4 := by
    have hm : LipschitzWith (Real.nnabs (1/4)) h := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun t => (logistic_hasDeriv t).differentiableAt)
      intro t
      rw [(logistic_hasDeriv t).deriv,← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,
        abs_of_pos (logisticD_bounds _).1,Real.coe_nnabs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
      exact (logisticD_bounds t).2
    have ht := hm.dist_le_mul (u*x) 0
    rw [Real.dist_eq,Real.dist_eq,sub_zero,Real.coe_nnabs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at ht
    linarith
  rw [h0,abs_mul,abs_of_nonneg hu.1] at hh
  have ht : |1-2*h (u*x)| ≤ |x| := by
    rw [abs_le] at hh ⊢
    constructor <;> linarith [mul_le_of_le_one_left (abs_nonneg x) hu.2,hh.1,hh.2,abs_nonneg x]
  have e : h x - 1/2 - x/4 = logisticDD (u*x)*x^2/2 := by linarith
  rw [e,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),logisticDD,
    abs_mul,abs_of_pos (logisticD_bounds _).1]
  have ha := mul_le_mul (logisticD_bounds (u*x)).2 ht (abs_nonneg _) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg |x|),pow_nonneg (abs_nonneg x) 3]

end
end Transition



