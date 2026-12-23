import Transition.RelaxedAnchorKL
import Transition.ScaleRoot
namespace Transition.Relaxed
open Real
noncomputable section
variable {d : ℕ} {s p t : ℝ}

structure RateScale (d : ℕ) (p : ℝ) : Prop where
  dmin : 100 ≤ (d:ℝ)
  lmin : 100000000 ≤ L d
  pos : 0 < p
  lp : Real.log p ≤ -0.99 * L d
  dp : d*p ≤ 2*L d
  budget : 1000*((d:ℝ)*p^2) ≤ power d (-0.35)
  err : 1000*Real.exp (-3*(1-Real.log p)/8-1/2) ≤ power d (-0.35)
  gap : (d:ℝ)*p/2 + power d (-0.35)/2 ≤ 1-Real.log p
  tiny : 1000*p ≤ power d (-0.35)
  size : power d (-0.35) ≤ 1

theorem rate_scale (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hp : 0 < p) (hb : d*p ≤ s-power d (-0.35)) : RateScale d p := by
  obtain ⟨u,hu,_,hub⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hub
  have he := (scale_eq hd hs.1).mp hs
  have hd' : 0 < (d:ℝ) := by positivity
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < power d (-0.35) := by unfold power; positivity
  have hdp : d*p ≤ s := by linarith
  have hL : 0 < L d := by linarith
  have hlog := Real.log_le_log (mul_pos hd' hp) hdp
  have hslog := Real.log_le_log hs.1 hub
  have hlg : Real.log d = L d := rfl
  rw [Real.log_mul hd'.ne' hp.ne',hlg] at hlog
  rw [Real.log_mul (by norm_num) hL.ne'] at hslog
  have hlp : Real.log p ≤ -0.99*L d := by
    linarith [log_large hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1000 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)
  refine ⟨?_,hl,hp,hlp,hdp.trans hub,?_,?_,by linarith,?_,?_⟩
  · linarith [Real.log_le_sub_one_of_pos hd']
  · rw [← Real.log_le_log_iff (by positivity) hδ,Real.log_mul (by norm_num)
      (by positivity),Real.log_mul hd'.ne' (by positivity),Real.log_pow,power,Real.log_rpow hd',hlg]
    norm_num
    linarith
  · rw [← Real.log_le_log_iff (by positivity) hδ,Real.log_mul (by norm_num)
      (by positivity),Real.log_exp,power,Real.log_rpow hd',hlg]
    linarith
  · rw [← Real.log_le_log_iff (by positivity) hδ,Real.log_mul (by norm_num)
      hp.ne',power,Real.log_rpow hd',hlg]
    linarith
  · exact Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)

def rateCoeff (d : ℕ) (p : ℝ) := (d:ℝ)/(2*(1-p)^4)+1

theorem coeff_bounds (h : RateScale d p) :
    0 ≤ rateCoeff d p ∧ rateCoeff d p ≤ d/2 + 4*d*p + 1 ∧ rateCoeff d p ≤ 0.6*d := by
  have hp : p ≤ 0.001 := by linarith only [h.tiny,h.size]
  have hp' := h.pos
  have hq : 0 < 1-p := by linarith
  have h1 : 1-4*p ≤ (1-p)^4 := by
    nlinarith only [sq_nonneg (p*(p-2)),sq_nonneg p]
  have h2 : 1 ≤ (1+8*p)*(1-p)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+8*p),
      mul_le_mul_of_nonneg_left hp hp'.le,hp']
  have h3 : rateCoeff d p ≤ d/2 + 4*d*p + 1 := by
    unfold rateCoeff
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) d)]
  refine ⟨by unfold rateCoeff; positivity,h3,h3.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) d),h.dmin]

end
end Transition.Relaxed
