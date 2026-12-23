import Transition.RateLowCut

namespace Transition
noncomputable section
open Real
variable {d : ℕ} {D M W Q V l : ℝ}

theorem rate_tangent_upper {q R x : ℝ} (hq : 0 ≤ q) (he : q*exp x ≤ l*R) (t : ℝ) :
    q*x+q*(1-t) ≤ l*R*exp (-t) := by
  have h := mul_le_mul_of_nonneg_right he (exp_nonneg (-t))
  rw [mul_assoc,← exp_add] at h
  linarith only [h,mul_le_mul_of_nonneg_left (add_one_le_exp (x+-t)) hq]

theorem rate_tangent_lower {q R x b : ℝ} (hR : 0 ≤ R) (hl : 1 ≤ l)
    (he : l*R ≤ q*exp (b*x+1)) (t : ℝ) :
    R*(1+t)-b*(R*x) ≤ q*exp (t+1) := by
  have h := mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left hR hl).trans he) (exp_nonneg (t-b*x))
  rw [mul_assoc,← exp_add,show b*x+1+(t-b*x) = t+1 by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (add_one_le_exp (t-b*x)) hR]

theorem rate_upper_budget (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : l ≤ L d)
    (hw : W ≤ 2*exp (L d-D)+L d^15) :
    l*W*exp (-(max (L d-D) 0+18*log (L d))) ≤ 1 := by
  have hp : 0 < L d := by linarith
  have h₁ : 1 ≤ L d := by linarith
  let a := max (L d-D) 0
  have he : exp (L d-D) ≤ exp a := exp_le_exp.mpr (le_max_left _ _)
  have ha : 1 ≤ exp a := one_le_exp_iff.mpr (le_max_right _ _)
  have h : W ≤ 3*L d^15*exp a := by
    linarith only [he,hw,ha,one_le_pow₀ (n:=15) h₁,
      mul_le_mul_of_nonneg_left ha (pow_nonneg hp.le 15),
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=15) h₁) (exp_nonneg a)]
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),exp_add,
    show (18:ℝ) = ↑(18:ℕ) by norm_num,exp_nat_mul,exp_log hp]
  change l*W ≤ exp a*L d^18
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ l)).trans ?_
  have h₂ : 3*l*L d^15 ≤ L d^18 := by
    linarith only [mul_le_mul_of_nonneg_right hl' (pow_nonneg hp.le 15),
      pow_le_pow_right₀ h₁ (by decide : 17 ≤ 18),
      mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le 16),pow_nonneg hp.le 16]
  linarith only [mul_le_mul_of_nonneg_right h₂ (exp_nonneg a)]

theorem rate_lower_budget (hL : 100 ≤ L d) (hm : M ≤ 2*L d)
    (hw : exp (L d-D)/2 ≤ W) (hD : D ≤ L d-18*log (L d)) :
    L d^18/2 ≤ W ∧ M*exp ((L d-D-18*log (L d))+1) ≤ W := by
  have hp : 0 < L d := by linarith
  have he : exp (18*log (L d)) = L d^18 := by
    rw [show (18:ℝ) = ↑(18:ℕ) by norm_num,exp_nat_mul,exp_log hp]
  constructor
  · rw [← he]
    exact le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by norm_num)) hw
  rw [exp_add,exp_sub,he]
  refine le_trans ?_ hw
  have hh : M*exp 1 ≤ L d^18/2 := by
    linarith only [mul_le_mul_of_nonneg_right hm (exp_nonneg 1),
      mul_le_mul_of_nonneg_left exp_one_lt_d9.le hp.le,
      pow_le_pow_right₀ (by linarith : 1 ≤ L d) (by decide : 2 ≤ 18),
      mul_le_mul_of_nonneg_left hL hp.le,hp]
  rw [show M*(exp (L d-D)/L d^18*exp 1) = M*exp 1*exp (L d-D)/L d^18 by ring,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (exp_nonneg (L d-D))]

theorem rate_band_scalar (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : l ≤ L d)
    (hm : 0 ≤ M) (hm' : M ≤ 2*L d)
    (hh : D ≤ (l/(1+l))*(2*L d+8*log (L d)/L d))
    (hw : W ≤ 2*exp (L d-D)+L d^15)
    (hw' : D ≤ L d-18*log (L d) → exp (L d-D)/2 ≤ W)
    (hq : M*M-(1/L d^4)*M*M-2000*L d^5*(1/L d^10)*M ≤ Q)
    (hv : V ≤ W*M+(1/L d^4)*W*M+1000*L d^5*((1/L d^10)*W+M))
    (hu : ∀ t, Q+M*(1-t) ≤ l*W*exp (-t))
    (hd : ∀ t, W*(1+t)-(1+2*(1/L d^10))*V ≤ M*exp (t+1)) :
    L d-22*log (L d) ≤ D+M ∧ D+M ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  have hp : 0 < L d := by linarith
  have h₁ : 1 ≤ log (L d) :=
    (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_d9])
  obtain ⟨h₂,h₃⟩ := rate_low_cut_error (W:=W) hL hm hm'
  constructor
  · by_cases hD : D ≤ L d-18*log (L d)
    · obtain ⟨hb,he⟩ := rate_lower_budget hL hm' (hw' hD) hD
      have hw₀ : 0 < W := lt_of_lt_of_le (by positivity) hb
      have h₄ := mul_le_mul_of_nonneg_left (hv.trans (h₃ hb))
        (show 0 ≤ 1+2*(1/L d^10) by positivity)
      have h₅ : 2*(1/L d^10)*(M+1) ≤ 1 := by
        rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
        linarith only [hm',pow_le_pow_right₀ (by linarith : 1 ≤ L d) (by decide : 2 ≤ 10),
          mul_le_mul_of_nonneg_right hL hp.le,hL]
      apply le_of_mul_le_mul_left _ hw₀
      linarith only [h₄,mul_le_mul_of_nonneg_right h₅ hw₀.le,
        (hd _).trans he,mul_le_mul_of_nonneg_left h₁ hw₀.le,hw₀]
    · linarith only [hD,h₁,hm]
  · have ht : M ≤ max (L d-D) 0+18*log (L d)+1 := by
      have h := (hu _).trans (rate_upper_budget hL hl hl' hw)
      rcases le_total M 1 with hm₁|hm₁
      · linarith only [hm₁,h₁,le_max_right (L d-D) 0]
      · apply le_of_mul_le_mul_left _ (by linarith : 0 < M)
        linarith only [h₂,hq,h,hm₁]
    have hθ : 1/2 ≤ l/(1+l) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hθ' : l/(1+l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hn : 0 ≤ log (L d) := by linarith
    have h₄ : l/(1+l)*(8*log (L d)/L d) ≤ 8*log (L d) :=
      (mul_le_of_le_one_left (by positivity) hθ').trans
        (div_le_self (by linarith) (by linarith))
    rcases max_choice (L d-D) 0 with h|h <;> rw [h] at ht
    · linarith only [ht,h₁,mul_le_mul_of_nonneg_right hθ hp.le]
    · linarith only [ht,h₁,hh,h₄]

end
end Transition
#print axioms Transition.rate_band_scalar
