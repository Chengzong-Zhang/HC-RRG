import Transition.EscapeLast
import Transition.EscapeSeries

namespace Transition.EscapeMarks
open Classical Real Finset
noncomputable section
set_option maxHeartbeats 1600000

variable {d : ℕ} {b F R a q s : ℝ}

/-- Appendix A, the exponential estimate before replacing the anchor size
q by its upper bound. No turning-point or subcritical hypothesis is used. -/
theorem last_series (r : SharpDegree d) {x : Row d}
    (hD : displayed d (exp b) x.2.2.2.1 (column x)) (hT : last x (exp b))
    (hR : 0 ≤ column x 0) (hR' : column x 0 ≤ 2*L d)
    (hc : covered x ≤ 0.05*L d)
    (hdef : F = (d:ℝ)*exp b*exp (-x.2.2.2.1-Transition.h b*column x 0))
    (hF : F ≤ 0.06) :
    column x 0*(1+(1-Transition.h b)*(exp F-1)) + 3*(x.2.2.2.1-F) ≤
      x.2.2.1 + 10*L d*eps d := by
  have he : (d:ℝ)^(-0.202:ℝ) = eps d := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr r.hd),eps,L,mul_comm]
  have hp : 0 ≤ F := by rw [hdef]; positivity
  have hθ : 0 ≤ Transition.h b := by unfold Transition.h; positivity
  have hθ' : Transition.h b ≤ 1 := (div_le_one (by positivity : 0 < 1+exp b)).mpr (by linarith)
  have ht := hT hc
  simp only [displayed,← show Transition.h b = exp b/(1+exp b) by rfl,← hdef,he] at hD
  rw [← show Transition.h b = exp b/(1+exp b) by rfl,← hdef,he] at ht
  let c := (1-Transition.h b)*column x 0
  let y := fun i : ℕ => if i = 0 then c else column x i
  have he' : 0 ≤ eps d := exp_nonneg _
  have hs (i : ℕ) (hi : i < K d) :
      F*(y i-eps d) ≤ ((i:ℝ)+1)*y (i+1) + eps d := by
    apply le_add_of_le_of_nonneg _ he'
    by_cases h : i = 0
    · simpa [h,y,c] using hD.2.1
    · simpa [y,h] using hD.2.2 i (by omega) hi
  have hb := series_weighted r y (show y 0 = c from if_pos rfl)
    (mul_nonneg (sub_nonneg.mpr hθ') hR)
    ((mul_le_of_le_one_left hR (show 1-Transition.h b ≤ 1 by linarith)).trans hR') hp hF hs
  rw [← sum_range_add_sum_Ico _ r.ks.1,sum_range_one] at hb
  have hy : (∑ i ∈ Ico 1 (K d), y i/((i:ℝ)+1)) =
      ∑ i ∈ Ico 1 (K d), column x i/((i:ℝ)+1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [show y i = column x i from if_neg (Nat.ne_of_gt (mem_Ico.mp hi).1)]
  rw [hy,show y 0 = c from if_pos rfl,Nat.cast_zero,zero_add,div_one] at hb
  unfold c at hb
  unfold covered at ht
  linarith only [hb,ht,he',mul_le_mul_of_nonneg_right hF he',
    mul_le_mul_of_nonneg_right (show 1 ≤ L d by linarith [r.hL]) he']

/-- The factor three in the final test absorbs the signed error a-F. -/
theorem last_slope (r : SharpDegree d) (hb : -0.1 ≤ b) (hF : F ≤ 0.06)
    (hm : F*(1-eps d) ≤ a) (hq : q ≤ s+eps d)
    (hser : R*(1+(1-Transition.h b)*(exp F-1)) + 3*(a-F) ≤ q+10*L d*eps d)
    (hid : log F = L d+b-a-Transition.h b*R) :
    1/3 < Transition.h (b-F) ∧
    Transition.h (b-F) = Transition.h b/(1+(1-Transition.h b)*(exp F-1)) ∧
    L d+b-a-log F = Transition.h b*R ∧
    Transition.h b*R ≤ s*Transition.h (b-F)-(a-F)+12*L d*eps d ∧
    slope d s F b ≤ 12*L d*eps d := by
  have he : 0 ≤ eps d := exp_nonneg _
  have hL : 1 ≤ L d := by linarith [r.hL]
  have h₁ : 1/3 < Transition.h (b-F) := by
    unfold Transition.h
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hb,hF,add_one_le_exp (b-F)]
  have h₂ : Transition.h (b-F) ≤ 1 := (div_le_one (by positivity : 0 < 1+exp (b-F))).mpr
    (by linarith)
  have h₃ : Transition.h (b-F)*(1+(1-Transition.h b)*(exp F-1)) = Transition.h b := by
    unfold Transition.h
    rw [exp_sub]
    field_simp
    ring
  have hd : 1+(1-Transition.h b)*(exp F-1) ≠ 0 := by
    intro h
    rw [h,mul_zero] at h₃
    exact (show 0 < Transition.h b by unfold Transition.h; positivity).ne h₃
  have herr : 0 ≤ a-F+0.06*eps d := by linarith only [hm,mul_le_mul_of_nonneg_right hF he]
  have hle : Transition.h b*R ≤ s*Transition.h (b-F)-(a-F)+12*L d*eps d := by
    have hu := mul_le_mul_of_nonneg_left (hser.trans (add_le_add hq le_rfl))
      (show 0 ≤ Transition.h (b-F) by linarith)
    linarith only [hu,congrArg (fun u => u*R) h₃,mul_le_mul_of_nonneg_right h₁.le herr,
      mul_le_mul_of_nonneg_right h₂ he,mul_le_mul_of_nonneg_right h₂
        (mul_nonneg (zero_le_one.trans hL) he),mul_le_mul_of_nonneg_right hL he,he]
  refine ⟨h₁,(eq_div_iff hd).mpr h₃,by linarith only [hid],hle,?_⟩
  unfold slope
  linarith only [hle,hid]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.last_series
#print axioms Transition.EscapeMarks.last_slope

