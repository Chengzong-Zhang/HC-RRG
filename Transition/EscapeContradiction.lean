import Transition.EscapeNear
import Transition.EscapeSeries

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {d : ℕ} {s β b F a R q : ℝ} {x : ℕ → ℝ}

theorem Near.series (z : Near d s β b a R q F x) (r : SharpDegree d) :
    R+(1-Transition.h b)*R*(exp F-1)+3*(a-F) ≤ s+13*L d*eps d := by
  obtain ⟨_,hc,hf⟩ := z.coarse_sharp r
  have hθ : 0 ≤ Transition.h b := by unfold Transition.h; positivity
  have hθ' : Transition.h b ≤ 1 := (div_le_one (by positivity : 0 < 1+exp b)).mpr (by linarith)
  have hl : 1 ≤ L d := by linarith [r.hL]
  have he : 0 ≤ eps d := exp_nonneg _
  have hc₀ := mul_nonneg (sub_nonneg.mpr hθ') z.nonneg
  have hc₁ := (mul_le_of_le_one_left z.nonneg
    (show 1-Transition.h b ≤ 1 by linarith)).trans (z.cap.trans z.size)
  have hh := series_weighted r x z.xzero hc₀ hc₁ z.pos.le hf z.step
  have ht := z.last hc
  unfold weightedExcess at ht
  linarith only [ht,hh,z.sharp,mul_le_mul_of_nonneg_right hf he,he,
    mul_le_mul_of_nonneg_right hl he]

theorem Near.slope_upper (z : Near d s β b a R q F x) (r : SharpDegree d) :
    slope d s F b ≤ 17*L d*eps d := by
  obtain ⟨hl,hu,he⟩ := z.star_coeff r
  have hz : 0 ≤ eps d := exp_nonneg _
  have hL : 1 ≤ L d := by linarith [r.hL]
  have hm : 0 ≤ a-F+2*eps d := by
    linarith only [z.mass,mul_le_mul_of_nonneg_right (z.coarse_sharp r).2.2 hz,hz]
  have hp := mul_le_mul_of_nonneg_left (z.series r)
    (show 0 ≤ Transition.h (b-F) by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hu hz
  have h₂ := mul_le_mul_of_nonneg_right hl hm
  have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg (zero_le_one.trans hL) hz)
  unfold slope
  linarith only [hp,he,h₁,h₂,h₃,z.identity,mul_le_mul_of_nonneg_right hL hz]

theorem no_near (r : SharpDegree d) (z : Near d s β b a R q F x) : False := by
  have hh := slope_lower r z.scale z.turn (z.coarse r).2.2 z.upper z.pos
    (z.coarse_sharp r).2.2
  have h₁ : 51*eps d < power d (-0.2) := by
    unfold eps power
    rw [neg_pow r.hd,← lt_div_iff₀ (exp_pos _),← exp_sub]
    linarith only [r.hL,add_one_le_exp (-0.2*L d- -0.202*L d)]
  linarith only [hh,z.slope_upper r,mul_lt_mul_of_pos_left h₁
    (show 0 < L d by linarith [r.hL])]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.no_near
