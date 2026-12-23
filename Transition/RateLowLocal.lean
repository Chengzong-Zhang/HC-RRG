import Transition.RateLowPhi

namespace Transition.Field
noncomputable section
open Real Finset Classical Filter
variable {d : ℕ} {s t B l D : ℝ} {I : Type}

theorem rate_low_small (hL : 100 ≤ L d) :
    1/L d^10 ≤ 0.001 ∧ 1/L d^10 ≤ 1/(2*L d) := by
  have hl : 1 ≤ L d := by linarith
  have hp : 0 < L d := by linarith
  have h : 100*L d ≤ L d^10 := by
    linarith only [pow_le_pow_right₀ hl (by decide : 2 ≤ 10),mul_le_mul_of_nonneg_right hL hp.le]
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

theorem rate_low_separation (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : 2*l ≤ L d)
    (hs : s ≤ 1/L d^10) (ht : t ≤ l/(1+l)) :
    1/(2*L d) ≤ 1-s-t := by
  have hp : 0 < L d := by linarith
  have hm : 1/L d ≤ 1/(1+l) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have he : 1/(1+l)+l/(1+l) = 1 := by rw [← add_div,div_self (by linarith)]
  have hn : 1/L d = 2*(1/(2*L d)) := by ring
  linarith only [hs,ht,(rate_low_small hL).2,hm,he,hn]

theorem rate_low_self (hs : 0 < s) (hs' : s ≤ 1/L d^10)
    (hl : 0 < l) (hl' : l ≤ L d) (hL : 100 ≤ L d) :
    2*L d*s*z l s+2*(1/L d^10) ≤ 1 := by
  have hp : 0 < L d := by linarith
  have h := mul_le_mul_of_nonneg_left (rate_low_log_cost hs hs' hl hl' hL)
    (show 0 ≤ 2*L d by positivity)
  have he : 2*L d*(12*log (L d)/L d^10) ≤ 0.1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
    have hu := pow_le_pow_right₀ (by linarith : 1 ≤ L d) (by decide : 4 ≤ 10)
    linarith only [hm,hp,hu,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hL 2) (sq_nonneg (L d)),sq_nonneg (L d)]
  linarith only [h,he,(rate_low_small hL).1]

theorem rate_local_low (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : 2*l ≤ L d)
    (hp : ∀ i, 0 < p i ∧ p i ≤ l/(1+l)) (ha : ∀ i, ¬A i → p i ≤ 1/L d^10)
    (hs : 0 < s) (hs' : s ≤ 1/L d^10)
    (hz : z l s = ∑ j ∈ T, phi s (p j)) :
    let U := ∏ j ∈ T, (1-high A p j)
    let M := ∑ j ∈ T, low A p j
    0 < U ∧ 0 ≤ log (l*U/s)-M ∧
    log (l*U/s)-M ≤ 2*L d*(12*Real.log (L d)/L d^10)+
      2*(1/L d^10)+2*(1/L d^10)*M ∧
    s*exp M ≤ l*U ∧ l*U ≤ s*exp ((1+2*(1/L d^10))*M+1) := by
  intro U M
  have hD := (rate_low_small hL).1
  have hp' : 0 < L d := by linarith
  have hl₀ : 0 < l := by linarith
  have hsl : 0 < 1-s := by linarith
  obtain ⟨hu,hu₀,hu₁⟩ := rate_branch T
    (fun i => ⟨(hp i).1,rate_low_separation hL hl hl' hs' (hp i).2⟩) ha hs hD hp'
  rw [← hz] at hu₀ hu₁
  have hx : log (l*U/s)-M = z l s+log U-M-log (1-s) := by
    unfold z
    rw [log_div (mul_pos hl₀ hu).ne' hs.ne',log_mul hl₀.ne' hu.ne',
      log_div (mul_pos hl₀ hsl).ne' hs.ne',log_mul hl₀.ne' hsl.ne']
    ring
  obtain ⟨h₀,h₁⟩ := self_log_cost hs hs' hD
  change 0 ≤ z l s+log U-M at hu₀
  change z l s+log U-M ≤ 2*L d*s*z l s+2*(1/L d^10)*M at hu₁
  have ha₁ : M ≤ log (l*U/s) := by linarith only [hx,hu₀,h₀]
  have hpos : 0 < l*U/s := div_pos (mul_pos hl₀ hu) hs
  refine ⟨hu,sub_nonneg.mpr ha₁,?_,?_,?_⟩
  · linarith only [hx,hu₁,h₁,mul_le_mul_of_nonneg_left
      (rate_low_log_cost hs hs' hl₀ (by linarith) hL) (by positivity : 0 ≤ 2*L d)]
  · rw [mul_comm,← le_div_iff₀ hs,← le_log_iff_exp_le hpos]
    exact ha₁
  · rw [mul_comm s,← div_le_iff₀ hs,← log_le_iff_le_exp hpos]
    linarith only [hx,hu₁,h₁,rate_low_self hs hs' hl₀ (by linarith) hL]

theorem rate_local_high (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hl : 0 < l) (hs : 0 < s) (hs' : s < 1)
    (hp : ∀ i ∈ T, 0 ≤ p i ∧ s+p i < 1)
    (hz : z l s = ∑ j ∈ T, phi s (p j)) :
    exp (∑ j ∈ T, high A p j)*s ≤ l*(1-s) := by
  rw [← le_div_iff₀ hs,← le_log_iff_exp_le
    (div_pos (mul_pos hl (sub_pos.mpr hs')) hs)]
  refine le_trans ?_ hz.ge
  apply sum_le_sum
  intro i hi
  have h := phi_lower hs.le (hp i hi).1 (hp i hi).2
  unfold high
  split
  · exact h
  · exact (hp i hi).1.trans h

end
end Transition.Field
#print axioms Transition.Field.rate_local_high
#print axioms Transition.Field.rate_local_low
