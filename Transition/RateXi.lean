import Transition.RateLowLocal

namespace Transition.Field
noncomputable section
open Real Finset Classical Filter

/-- R2 4330–4340, with a constant independent of d. Fix an auxiliary
integer K once for the whole compact activity interval. -/
theorem rate_xi (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 100 ≤ L d → ∀ (l : ℝ), 1 ≤ l → l ≤ B → l ≤ L d →
    ∀ (s : ℝ), 0 < s → s ≤ 1/L d^10 →
    ∀ (p : Fin d → ℝ), (∀ j, 0 < p j ∧ 1/(1+l)^2 ≤ 1-s-p j) →
    z l s = ∑ j, phi s (p j) →
    ∀ (A : Fin d → Prop), (∀ j, ¬A j → p j ≤ 1/L d^10) →
      let U := ∏ j, (1-high A p j)
      let M := ∑ j, low A p j
      0 < U ∧ 0 ≤ log (l*U/s)-M ∧
        log (l*U/s)-M ≤ (C*log (L d)+2*M)/L d^10 := by
  obtain ⟨K,hK⟩ := (rate_high_ready ((1+B)^2)).exists
  have hK' : 0 < L K := by linarith [hK.hL]
  refine ⟨24*L K+2,by positivity,?_⟩
  intro d hL l hl hlB hl' s hs hs' p hp hz A ha U M
  have hl₀ : 0 < l := by linarith
  have hD := (rate_low_small hL).1
  have hp' : 0 < L d := by linarith
  have hsl : 0 < 1-s := by linarith
  have hsK : 1/(2*L K) ≤ 1/(1+l)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+l by positivity)
      (show 1+l ≤ 1+B by linarith) 2
    linarith only [hh,hK.hB,sq_nonneg (1+B)]
  obtain ⟨hu,hu₀,hu₁⟩ := rate_branch univ
    (fun i => ⟨(hp i).1,hsK.trans (hp i).2⟩) ha hs hD hK'
  rw [← hz] at hu₀ hu₁
  have hx : log (l*U/s)-M = z l s+log U-M-log (1-s) := by
    unfold z
    rw [log_div (mul_pos hl₀ hu).ne' hs.ne',log_mul hl₀.ne' hu.ne',
      log_div (mul_pos hl₀ hsl).ne' hs.ne',log_mul hl₀.ne' hsl.ne']
    ring
  obtain ⟨h₀,h₁⟩ := self_log_cost hs hs' hD
  change 0 ≤ z l s+log U-M at hu₀
  change z l s+log U-M ≤ 2*L K*s*z l s+2*(1/L d^10)*M at hu₁
  have he : 1 ≤ log (L d) := (le_log_iff_exp_le hp').mpr (by linarith [exp_one_lt_d9])
  have hh := div_le_div_of_nonneg_right he (pow_nonneg hp'.le 10)
  have hm := mul_le_mul_of_nonneg_left (rate_low_log_cost hs hs' hl₀ hl' hL)
    (show 0 ≤ 2*L K by positivity)
  refine ⟨hu,by linarith only [hx,hu₀,h₀],?_⟩
  simp only [div_eq_mul_inv] at hx hh hm hu₁ h₁ ⊢
  linarith only [hx,hu₁,h₁,hh,hm]

end
end Transition.Field
#print axioms Transition.Field.rate_xi
