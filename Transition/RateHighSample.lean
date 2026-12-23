import Transition.RateCut

namespace Transition
noncomputable section
open P8Hardcore Real Finset Filter Classical
variable {n d : ℕ} {B l : ℝ}

def highδ (d : ℕ) := 36*Real.log (L d)/L d

structure RateHighReady (d : ℕ) (B : ℝ) : Prop where
  hL : 1 ≤ L d
  hB : 2*B ≤ L d
  hδ : highδ d*B ≤ 1
  hδ' : highδ d*(11*Real.log (L d)) ≤ 1

theorem rate_high_ready (B : ℝ) :
    ∀ᶠ d in atTop, RateHighReady d B := by
  have h : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (max 1 (2*B))),
    (Real.tendsto_log_atTop.comp h).eventually (eventually_ge_atTop (max 1000 B))]
      with d hl hb
  obtain ⟨hl,hB⟩ := max_le_iff.mp hl
  obtain ⟨hk,hb⟩ := max_le_iff.mp (show max 1000 B ≤ Real.log (L d) from hb)
  have hp : 0 < L d := by linarith
  have he : 0 ≤ Real.log (L d) := by linarith
  have h4 := pow_le_pow_left₀ he
    (show Real.log (L d) ≤ 4*exp (Real.log (L d)/4) by
      linarith [add_one_le_exp (Real.log (L d)/4)]) 4
  rw [mul_pow,← exp_nat_mul,show (↑(4:ℕ):ℝ)*(Real.log (L d)/4) = Real.log (L d) by norm_num; ring,
    exp_log hp] at h4
  have h2 : 396*Real.log (L d)^2 ≤ L d := by
    linarith only [h4,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hk 2) (sq_nonneg (Real.log (L d))),hp]
  refine ⟨hl,hB,?_,?_⟩
  · rw [highδ,div_mul_eq_mul_div,div_le_one hp]
    linarith only [h2,mul_le_mul_of_nonneg_left hb he,sq_nonneg (Real.log (L d))]
  · rw [highδ,div_mul_eq_mul_div,div_le_one hp]
    linarith only [h2]

theorem rate_high_sample (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    {w x : ℝ} (hx : 0 ≤ x)
    (hw : w = 0 ∨ (1/(2*L d^10) ≤ w ∧ exp x*w ≤ l*(1-w))) :
    let t := w/(l/(1+l))+highδ d*(w*x)
    0 ≤ t ∧ t ≤ 1 ∧ t ≤ 3*w := by
  intro t
  rcases hw with hw|⟨hw,hxw⟩
  · simp [t,hw]
  have hL : 0 < L d := by linarith [r.hL]
  have hd : 0 ≤ highδ d := div_nonneg
    (mul_nonneg (by norm_num) (log_nonneg r.hL)) hL.le
  have hp : 0 < l := by linarith
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu : exp x ≤ L d^11 := by
    have ha := mul_le_mul_of_nonneg_left hw (exp_nonneg x)
    rw [← mul_div_assoc,mul_one] at ha
    have ha' := (div_le_iff₀ (by positivity : 0 < 2*L d^10)).mp
      (ha.trans (hxw.trans (show l*(1-w) ≤ l by linarith only [mul_nonneg hp.le hw'.le])))
    linarith only [ha',mul_le_mul_of_nonneg_right
      (show 2*l ≤ L d by linarith [r.hB]) (pow_nonneg hL.le 10)]
  have hq : x ≤ 11*Real.log (L d) := by
    have h := log_le_log (exp_pos _) hu
    rw [log_exp,log_pow] at h
    norm_num at h
    exact h
  have h₁ := (mul_le_mul_of_nonneg_left hlB hd).trans r.hδ
  have h₂ := (mul_le_mul_of_nonneg_left hq hd).trans r.hδ'
  have he : w/(l/(1+l)) = w*(1+l)/l := by rw [div_div_eq_mul_div]
  have ha : w/(l/(1+l)) ≤ 2*w := by
    rw [he,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hl hw'.le]
  unfold t
  refine ⟨by positivity,?_,?_⟩
  · rw [he,← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith only [hxw,mul_le_mul_of_nonneg_right (add_one_le_exp x) hw'.le,
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hw'.le hx)]
  · linarith only [ha,mul_le_mul_of_nonneg_right h₂ hw'.le]

end
end Transition
#print axioms Transition.rate_high_sample
