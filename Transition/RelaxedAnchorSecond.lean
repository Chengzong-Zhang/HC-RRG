import Transition.RelaxedAnchorRate
namespace Transition.Relaxed
open Real Finset
noncomputable section
open Classical
variable {n d m : ℕ} {s : ℝ}

theorem density_half (hn : 0 < n) (h : RateScale d ((m:ℝ)/n)) : 2*m < n := by
  have h' : (m:ℝ)/n < 1/2 := by linarith only [h.tiny,h.size]
  have hh : 2*(m:ℝ) < n := by linarith [(div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp h']
  exact_mod_cast hh

theorem anchor_second (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (h : RateScale d ((m:ℝ)/n)) :
    (∑ p : Pairing n d, anchorCount m p ^ 2) / Fintype.card (Pairing n d) ≤
      momentPoly n d m * anchorMean n d m ^ 2 := by
  refine anchor_second_bound hn hd he (density_half hn h) fun k hk => ?_
  exact (anchor_pair_rate h (by positivity : 0 ≤ (k:ℝ)/n)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))).trans
      (neg_nonpos.mpr (sq_nonneg _))

theorem anchor_heavy (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (h : RateScale d ((m:ℝ)/n)) :
    (∑ p : Pairing n d, anchorPairs m (fun k => 2*((m:ℝ)/n)^2 ≤ (k:ℝ)/n) p) /
        Fintype.card (Pairing n d) ≤
      momentPoly n d m * exp ((n:ℝ)*(-((m:ℝ)/n)^4)) * anchorMean n d m ^ 2 := by
  refine anchor_pairs_bound hn hd he (density_half hn h) _ fun k hk ht => ?_
  refine (anchor_pair_rate h (by positivity : 0 ≤ (k:ℝ)/n)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))).trans ?_
  exact neg_le_neg ((show ((m:ℝ)/n)^4 = (((m:ℝ)/n)^2)^2 by ring).le.trans
    (pow_le_pow_left₀ (sq_nonneg _) (by linarith) _))

theorem anchor_mean_pos (he : Even (n*d)) (hm : 2*m ≤ n) :
    0 < anchorMean n d m := by
  have hc := Nat.choose_pos (show m ≤ n by omega)
  have hf (i : ℕ) : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [anchor_mean_eq he hm]
  exact mul_pos (Nat.cast_pos.mpr hc)
    (div_pos (mul_pos (mul_pos (hf _) (hf _)) (by positivity)) (mul_pos (hf _) (hf _)))

theorem momentPoly_pos (n d m : ℕ) : 0 < momentPoly n d m := by
  unfold momentPoly anchorPoly edgePoly
  positivity

theorem anchor_existence (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (h : RateScale d ((m:ℝ)/n)) :
    1 / momentPoly n d m ≤ uniformFunctionPairingProb n d (fun p => 0 < anchorCount m p) := by
  let D := momentPoly n d m
  let μ := anchorMean n d m
  let Y := fun p : Pairing n d => anchorCount m p
  let M := (Fintype.card (Pairing n d):ℝ)
  have hm : 0 < μ := anchor_mean_pos he (density_half hn h).le
  have hD : 0 < D := momentPoly_pos _ _ _
  have hy : (∑ p, Y p) / M = μ := rfl
  have hb : (∑ p, Y p ^ 2) / M ≤ D * μ ^ 2 := anchor_second hn hd he h
  have hw (p : Pairing n d) :
      2*D*μ*Y p ≤ Y p^2 + (D*μ)^2*(if 0 < Y p then (1:ℝ) else 0) := by
    split
    · nlinarith only [sq_nonneg (Y p - D*μ)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*D*μ)
        (le_of_not_gt ‹_›)).trans (by simp [sq_nonneg])
  have ha := div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) fun p _ => hw p) (show 0 ≤ M by unfold M; positivity)
  rw [← mul_sum,sum_add_distrib,← mul_sum,add_div,mul_div_assoc,hy,mul_div_assoc] at ha
  rw [pairingProb_as_mean]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hD hm))
  rw [show (D*μ)^2 * (1 / momentPoly n d m) = D * μ^2 by
    change (D*μ)^2 * (1/D) = _
    field_simp
    ring]
  change D * μ^2 ≤ (D*μ)^2 * ((∑ p, if 0 < Y p then (1:ℝ) else 0)/M)
  linarith only [ha,hb]
end
end Transition.Relaxed
