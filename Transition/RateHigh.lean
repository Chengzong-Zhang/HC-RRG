import Transition.RateHighWeighted
import Transition.RateHighSample

namespace Transition
noncomputable section
open P8Hardcore Real Finset Filter Classical
variable {n d : ℕ} {G : Graph n} {B l : ℝ}

/-- A sufficient finite form of the high-site test. A zero coordinate
represents a low site. At a high site only the upper odds bound is used. -/
def RateHigh (d : ℕ) (B : ℝ) (n : ℕ) (G : Graph n) :=
  ∀ l : ℝ, 1 ≤ l → l ≤ B → ∀ w : Fin n → ℝ,
    (∀ i, w i = 0 ∨
      (1/(2*L d^10) ≤ w i ∧ exp (rateAdj G w i)*w i ≤ l*(1-w i))) →
    d*rateAvg w ≤ (l/(1+l))*(2*L d+8*Real.log (L d)/L d)

def rateTrial (d : ℕ) (l w x : ℝ) := w/(l/(1+l))+highδ d*(w*x)

def ratePenalty (d : ℕ) (l w x : ℝ) :=
  max 0 (rateTrial d l w x - min 1 (3*w))

theorem rate_penalty_zero (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    {w x : ℝ} (hx : 0 ≤ x)
    (hw : w = 0 ∨ (1/(2*L d^10) ≤ w ∧ exp x*w ≤ l*(1-w))) :
    ratePenalty d l w x = 0 := by
  obtain ⟨_,hu,hv⟩ := rate_high_sample r hl hlB hx hw
  exact max_eq_left (sub_nonpos.mpr (le_min hu hv))

theorem rate_adj_nonneg (G : Graph n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    0 ≤ rateAdj G w i := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by unfold adjacencyEntry; split <;> simp) (hw _)

theorem rate_high_robust (ht : RateThinWeighted d n G) (hL : 1 ≤ L d)
    (hl : 1 ≤ l) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    d*rateAvg w ≤ (l/(1+l))*(2*L d+8*Real.log (L d)/L d+
      d*rateAvg (fun i => ratePenalty d l (w i) (rateAdj G w i))) := by
  let r := fun i => min (rateTrial d l (w i) (rateAdj G w i)) (min 1 (3*w i))
  have hp : 0 < l := by linarith
  have hd : 0 ≤ highδ d := div_nonneg (mul_nonneg (by norm_num) (log_nonneg hL))
    (zero_le_one.trans hL)
  apply rate_h_error ht hL (r:=r) (by positivity)
  · intro i
    have hx := rate_adj_nonneg G w hw i
    have hi := hw i
    have hh : 0 ≤ rateTrial d l (w i) (rateAdj G w i) := by unfold rateTrial; positivity
    exact ⟨le_min hh (le_min zero_le_one (by positivity)),
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  · intro i
    change rateTrial d l (w i) (rateAdj G w i) ≤ _
    unfold r ratePenalty
    rcases le_total (rateTrial d l (w i) (rateAdj G w i)) (min 1 (3*w i)) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      linarith

theorem rate_high_of_weighted (r : RateHighReady d B) (ht : RateThinWeighted d n G) :
    RateHigh d B n G := by
  intro l hl hB w hw
  have hL : 0 < L d := by linarith [r.hL]
  have hw' (i : Fin n) : 0 ≤ w i := by
    rcases hw i with h|h
    · exact h.ge
    · exact le_trans (by positivity) h.1
  have he (i : Fin n) := rate_penalty_zero r hl hB (rate_adj_nonneg G w hw' i) (hw i)
  simpa only [he,rateAvg,sum_const_zero,zero_div,mul_zero,add_zero] using
    rate_high_robust ht r.hL hl w hw'

theorem rate_high_whp (B : ℝ) : ∀ᶠ d in atTop,
    WithHighProbabilityDegree d (RateHigh d B) := by
  filter_upwards [rate_high_ready B,rate_thin_weighted_whp] with d r h
  exact whp_pair h h (fun _ _ _ hh _ => rate_high_of_weighted r hh)

end
end Transition
#print axioms Transition.rate_high_robust
#print axioms Transition.rate_high_whp
