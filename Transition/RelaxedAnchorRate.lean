import Transition.RelaxedAnchorSmall
namespace Transition.Relaxed
open Real
noncomputable section
variable {d : ℕ} {p t v : ℝ}

theorem last_rate (h : RateScale d p) (hv : 3/4 ≤ v) (hv' : v ≤ 1) :
    rateCoeff d p*(p*v-p^2)^2 ≤ overlapCost p (p*v) := by
  have hp := h.pos
  have hp' : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have h1 := overlap_large hp hp' hv hv'
  dsimp only at h1
  have he : 0 ≤ power d (-0.35) := by unfold power; positivity
  have hv₂ : 1/2 ≤ v^2 := by nlinarith
  have hu : v^2 ≤ 1 := by nlinarith
  have hs : (p*v-p^2)^2 ≤ p^2*v^2 := by
    rw [← mul_pow]
    have hq : 0 ≤ p*v-p^2 := by nlinarith
    exact pow_le_pow_left₀ hq (sub_le_self _ (sq_nonneg _)) _
  obtain ⟨ha,hb,_⟩ := coeff_bounds h
  have h2 : (d/2 + 4*d*p + 1)*p*v^2 ≤
      v^2*(1-Real.log p) - 2*Real.exp (-3*(1-Real.log p)/8-1/2) - 2*p := by
    linarith only [mul_le_mul_of_nonneg_left h.gap (sq_nonneg v),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*(d:ℝ)*p^2+p by positivity),
      mul_le_mul_of_nonneg_left hv₂ he,h.budget,h.err,h.tiny,he]
  refine (mul_le_mul hb hs (sq_nonneg _) (by positivity)).trans (le_trans ?_ h1)
  linarith only [mul_le_mul_of_nonneg_left h2 hp.le]

theorem anchor_pair_rate (h : RateScale d p) (ht : 0 ≤ t) (ht' : t ≤ p) :
    anchorRate d p t ≤ -(t-p^2)^2 := by
  have hp := h.pos
  have hq : rateCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
    rcases le_total (d*t) (1/8) with h₁|h₁
    · exact tiny_rate h ht ht' h₁
    rcases le_total t (3*p/4) with h₂|h₂
    · exact middle_rate h h₁ h₂
    have hh := last_rate h ((le_div_iff₀ hp).mpr (by linarith) : 3/4 ≤ t/p)
      ((div_le_one hp).mpr ht')
    rwa [mul_div_cancel₀ _ hp.ne'] at hh
  unfold rateCoeff at hq
  rw [anchorRate,pairCorrection]
  rw [add_mul,one_mul,div_mul_eq_mul_div] at hq
  rw [← mul_div_assoc]
  linarith only [hq]

end
end Transition.Relaxed
