import Transition.FineRate
import Transition.RelaxedAnchorTest

namespace Transition.Fine
noncomputable section
open Real Finset Classical Relaxed
variable {n d m : ℕ}

def select (S : Finset (Fin n)) (p : Pairing n d) := ¬flaws S p

structure Range (n d m : ℕ) : Prop where
  scale : FineScale d ((m:ℝ)/n)
  low : 1.9*L d*n ≤ (m:ℝ)*d
  precise : Fine.precise n d

theorem Range.half (h : Range n d m) (hn : 0 < n) : 2*m < n := by
  have h' : (m:ℝ)/n < 1/2 := by linarith only [h.scale.tiny,h.scale.size]
  have hh : 2*(m:ℝ) < n := by linarith [(div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp h']
  exact_mod_cast hh

theorem Range.pass (h : Range n d m) (hn : 0 < n) (hd : 0 < d) :
    passRate (n:=n) (d:=d) select m (1/2) := by
  intro S he
  subst m
  have hh := regular_bound S hn hd h.scale.lmin h.low (h.half hn) h.precise
  change _ ≤ uniformFunctionPairingProb n d (regular S)
  linarith

def overlapOK (n d m k : ℕ) := outside d ((m:ℝ)/n) ((k:ℝ)/n)
theorem select_pairs (hn : 0 < n) (p : Pairing n d) :
    passCount select m p^2 ≤ anchorPairs m (overlapOK n d m) p := by
  unfold passCount anchorPairs
  rw [sq,sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU => ?_
  by_cases h : pass select S p ∧ pass select U p
  · have hs := (mem_powersetCard.mp hS).2
    have hu := (mem_powersetCard.mp hU).2
    have ho : overlapOK n d m (S ∩ U).card := by
      unfold overlapOK
      rw [← hs]
      exact regular_outside hn h.1 h.2.1 (hu.trans hs.symm)
    rw [if_pos h.1,if_pos h.2,if_pos ⟨ho,h.1.1,h.2.1⟩,one_mul]
  · by_cases hs : pass select S p
    · rw [if_neg (fun hu => h ⟨hs,hu⟩),mul_zero]
      split <;> norm_num
    · rw [if_neg hs,zero_mul]
      split <;> norm_num

theorem select_second (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (h : Range n d m) :
    pairAvg (fun p : Pairing n d => passCount select m p^2) ≤
      momentPoly n d m * anchorMean n d m^2 := by
  have hdp : 1 ≤ d*((m:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h.low,mul_le_mul_of_nonneg_right h.scale.lmin (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  have hb := anchor_pairs_bound hn hd he (h.half hn) (overlapOK n d m) (b:=0)
    (fun k hk ho => fine_rate h.scale hdp (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)) ho)
  rw [mul_zero,exp_zero,mul_one] at hb
  exact le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun p _ => select_pairs hn p))
    (by positivity)) hb

end
end Transition.Fine
