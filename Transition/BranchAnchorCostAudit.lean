import Transition.RelaxedAnchorChoice
import Transition.RelaxedUpperCost
import Transition.LayerReference

namespace Transition.Relaxed
open Real Finset Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n d m : ℕ} {s : ℝ}

/-- The first moment cannot be exponentially small in the range where the
overlap estimate already supplies a polynomial probability of existence. -/
theorem log_anchor_lower (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (h : RateScale d ((m:ℝ)/n)) :
    -(Real.log (anchorConst d) + 15*Real.log n) ≤ Real.log (anchorMean n d m) := by
  have hm : m ≤ n := by have := density_half hn h; omega
  have hc : 0 < anchorConst d := by unfold anchorConst; positivity
  have hp : 0 < (n:ℝ) := by positivity
  have hz : 1 / (anchorConst d*n^15) ≤ anchorMean n d m := by
    refine (one_div_le_one_div_of_le (momentPoly_pos _ _ _) (momentPoly_bound hn hd hm)).trans
      ((anchor_existence hn hd he h).trans ?_)
    rw [pairingProb_as_mean]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun p _ => ?_
    change (if 0 < anchorCount m p then (1:ℝ) else 0) ≤ anchorCount m p
    have ha : anchorCount m p =
        (((powersetCard m univ).filter (fun S => noInternalPairs S p)).card:ℝ) := by
      rw [anchorCount,← sum_filter]
      simp
    rw [ha]
    split
    · exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp ‹_›)
    · positivity
  have hh := Real.log_le_log (by positivity) hz
  rw [one_div,Real.log_inv,Real.log_mul hc.ne' (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith only [hh]

theorem log_anchor_upper (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (hm : 2*m ≤ n) (hs : Scale d s) :
    Real.log (anchorMean n d m) ≤ 1 + N n d*((s-(m:ℝ)/N n d)*(1+(m:ℝ)/(2*N n d))) := by
  have h : anchorMean n d m ≤ (n.choose m:ℝ)*exp (1-(m:ℝ)^2*d/(2*n)) := by
    unfold anchorMean
    rw [sum_comm,sum_div]
    have hbound := sum_le_sum (s:=powersetCard m (univ : Finset (Fin n)))
      (f:=fun S => uniformFunctionPairingProb n d (noInternalPairs S))
      (g:=fun _ => exp (1-(m:ℝ)^2*d/(2*n))) (fun S hS => by
        simpa only [(mem_powersetCard.mp hS).2] using avoid_stubs S hn hd)
    simp only [pairingProb_as_mean,sum_const,card_powersetCard,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hbound
    exact hbound
  apply (Real.log_le_iff_le_exp (anchor_mean_pos he hm)).mpr
  refine h.trans ?_
  rw [show 1-(m:ℝ)^2*d/(2*n) = 1 + (-(m:ℝ)^2/(2*N n d)) by unfold N;field_simp;ring,
    exp_add,exp_add,mul_left_comm]
  rw [← mul_assoc (N n d)]
  exact mul_le_mul_of_nonneg_left (anchor_firstMoment m hn hd hs) (exp_nonneg _)

/-- Explicit two-sided version of eq:cost, including its bound on s.
For fixed large d the size assumptions hold for every sufficiently large n. -/
theorem equation_cost (hd : 0 < d) (hl : 100000000 ≤ L d) (hn : d < n)
    (he : Even (n*d)) (hs : Scale d s) (hne : 1 ≤ N n d * power d (-0.33)) :
    let m := coarseSize n d s;
    -(Real.log (anchorConst d) + 15*Real.log n) ≤ Real.log (anchorMean n d m) ∧
    Real.log (anchorMean n d m) ≤ 1 + N n d*(2*power d (-0.33)*(1+L d)) ∧
    0 ≤ 2*L d-s ∧ 2*L d-s ≤ 2*Real.log (L d) := by
  intro m
  obtain ⟨t,ht,ht₁,ht₂⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd ht hs] at ht₁ ht₂
  have hn' := hd.trans hn
  have hN : 0 < N n d := by unfold N; positivity
  have hL : 0 < L d := by linarith
  have hm : (0:ℝ) < m := (show 0 < 1.98*L d*N n d by positivity).trans_le (coarse_floor_lower hd hl hn hs)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : power d (-0.33) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd' (by norm_num)
  have hp : 0 < s-power d (-0.33) := by linarith
  have hr : RateScale d ((m:ℝ)/n) := by
    apply rate_scale hd hl hs (by positivity)
    have hu : power d (-0.35) ≤ power d (-0.33) :=
      Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
    refine le_trans ?_ (sub_le_sub_left hu s)
    rw [show (d:ℝ)*(m/n:ℝ) = (m:ℝ)/N n d by unfold N;field_simp;ring,div_le_iff₀ hN]
    exact Nat.floor_le (mul_nonneg hp.le hN.le)
  refine ⟨log_anchor_lower hn' hd he hr,
    (log_anchor_upper hn' hd he (density_half hn' hr).le hs).trans
      (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
        (anchor_rate hd hl hs hN (by unfold power; positivity) hne rfl) hN.le)),
      sub_nonneg.mpr ht₂,?_⟩
  have hu := Real.log_le_log hs.1 ht₂
  rw [Real.log_mul (by norm_num) hL.ne'] at hu
  linarith [(scale_eq hd hs.1).mp hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end Transition.Relaxed
#print axioms Transition.Relaxed.equation_cost
