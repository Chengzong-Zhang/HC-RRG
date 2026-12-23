import Transition.RelaxedAnchorSecond
import Transition.ScaleRoot
namespace Transition.Fine
open Relaxed
open Real
noncomputable section
variable {d : ℕ} {s p t : ℝ}

structure FineScale (d : ℕ) (p : ℝ) : Prop where
  dmin : 100 ≤ (d:ℝ)
  lmin : 100000000 ≤ L d
  pos : 0 < p
  lp : Real.log p ≤ -0.99 * L d
  dp : d*p ≤ 2*L d
  budget : 1000*((d:ℝ)*p^2) ≤ power d (-0.70)
  gap : (d:ℝ)*p/2 + power d (-0.70)/2 ≤ 1-Real.log p
  tiny : 1000*p ≤ power d (-0.70)
  size : power d (-0.70) ≤ 1

theorem fine_scale (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hp : 0 < p) (hb : d*p ≤ s-power d (-0.70)) : FineScale d p := by
  obtain ⟨u,hu,_,hub⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hub
  have he := (scale_eq hd hs.1).mp hs
  have hd' : 0 < (d:ℝ) := by positivity
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < power d (-0.70) := by unfold power; positivity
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
  refine ⟨?_,hl,hp,hlp,hdp.trans hub,?_,by linarith,?_,?_⟩
  · linarith [Real.log_le_sub_one_of_pos hd']
  · rw [← Real.log_le_log_iff (by positivity) hδ,Real.log_mul (by norm_num)
      (by positivity),Real.log_mul hd'.ne' (by positivity),Real.log_pow,power,Real.log_rpow hd',hlg]
    norm_num
    linarith
  · rw [← Real.log_le_log_iff (by positivity) hδ,Real.log_mul (by norm_num)
      hp.ne',power,Real.log_rpow hd',hlg]
    linarith
  · exact Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)

def fineCoeff (d : ℕ) (p : ℝ) := (d:ℝ)/(2*(1-p)^4)+1

theorem fine_coeff_bounds (h : FineScale d p) :
    0 ≤ fineCoeff d p ∧ fineCoeff d p ≤ d/2 + 4*d*p + 1 ∧ fineCoeff d p ≤ 0.6*d := by
  have hp : p ≤ 0.001 := by linarith only [h.tiny,h.size]
  have hp' := h.pos
  have hq : 0 < 1-p := by linarith
  have h1 : 1-4*p ≤ (1-p)^4 := by
    nlinarith only [sq_nonneg (p*(p-2)),sq_nonneg p]
  have h2 : 1 ≤ (1+8*p)*(1-p)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+8*p),
      mul_le_mul_of_nonneg_left hp hp'.le,hp']
  have h3 : fineCoeff d p ≤ d/2 + 4*d*p + 1 := by
    unfold fineCoeff
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) d)]
  refine ⟨by unfold fineCoeff; positivity,h3,h3.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) d),h.dmin]

theorem tiny_rate (h : FineScale d p) (ht : 0 ≤ t) (ht' : t ≤ p) (hb : d*t ≤ 1/8) :
    fineCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
  have hp : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have hh := overlap_hellinger h.pos hp ht ht'
  have he : (Real.sqrt t+p)^2 ≤ 2*t+2*p^2 := by
    nlinarith [sq_nonneg (Real.sqrt t-p),Real.sq_sqrt ht]
  obtain ⟨h0,_,h1⟩ := fine_coeff_bounds h
  have hc : fineCoeff d p*(Real.sqrt t+p)^2 ≤ 1 := by
    refine (mul_le_mul h1 he (sq_nonneg _) (by positivity)).trans ?_
    linarith only [hb,h.budget,h.size]
  rw [show t-p^2=(Real.sqrt t+p)*(Real.sqrt t-p) by
    nlinarith [Real.sq_sqrt ht],mul_pow,← mul_assoc]
  exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans hh

theorem middle_rate (h : FineScale d p) (ht : 1/8 ≤ d*t) (ht' : t ≤ 3*p/4) :
    fineCoeff d p*(t-p^2)^2 ≤ overlapCost p t := by
  have hp := h.pos
  have hdp : 0 < (d:ℝ) := by linarith only [h.dmin]
  have hp' : p ≤ 1/2 := by linarith only [h.tiny,h.size]
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith : (0:ℝ) < d*t) hdp.le
  have ht1 : p^2 ≤ t := by
    apply le_of_mul_le_mul_left _ hdp
    linarith only [h.budget,h.size,ht]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 8*(d*t) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hdp.ne' ht0.ne',
    show Real.log d = L d from rfl] at hlog
  have hlarge : 0.9*L d ≤ Real.log t - (2*Real.log p + 1) := by
    linarith only [hlog,h.lp,h.lmin,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  obtain ⟨h0,_,h1⟩ := fine_coeff_bounds h
  have hsq : (t-p^2)^2 ≤ t*(3*p/4) := by
    rw [sq]
    have he := sub_le_self t (sq_nonneg p)
    exact mul_le_mul he (he.trans ht') (sub_nonneg.mpr ht1) ht0.le
  refine (mul_le_mul h1 hsq (sq_nonneg _) (by positivity)).trans
    (le_trans ?_ (overlap_tangent hp hp' ht0.le (by linarith)))
  unfold xlog
  linarith only [mul_le_mul_of_nonneg_left hlarge ht0.le,
    mul_le_mul_of_nonneg_left h.dp ht0.le,sq_nonneg p]

end
end Transition.Fine
