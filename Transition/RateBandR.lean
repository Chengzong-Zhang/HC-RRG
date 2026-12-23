import Transition.RateR
import Transition.RateLowCut

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical
variable {n d : ℕ} {τ : ℝ} {G : Graph n}

theorem band_size (hd : 0 < d) (hn : 0 < n) (hL : 100 ≤ L d)
    (H : Finset (Fin n)) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i ∈ H, 1/(2*L d^10) ≤ w i) (hm : rateMass d w ≤ 2.5*L d) :
    (H.card:ℝ) ≤ 5*N n d*L d^11 := by
  have hp : 0 < L d := by linarith
  have h₁ := (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ H) (fun i _ _ => hw i))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h₁
  unfold rateMass rateAvg at hm
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hm
  unfold N
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  rw [show (d:ℝ)*(5*((n:ℝ)/d)*L d^11) = 5*n*L d^11 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le 10),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d)]

theorem finite_R (hd : 0 < d) (hn : 0 < n) (hL : 100 ≤ L d) (hr : RateR d n G)
    (H : Finset (Fin n)) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : ∀ i ∉ H, w i = 0) (ht : ∀ i ∈ H, 1/(2*L d^10) ≤ w i)
    (hm : rateMass d w ≤ 2.5*L d) :
    let D := rateMass d w
    let W := rateMass d (Vacancy.raw G H w)
    W ≤ 2*exp (L d-D)+L d^15 ∧
      (D ≤ L d-17*log (L d) → exp (L d-D)/2 ≤ W) := by
  intro D W
  have hp : 0 < (d:ℝ) := by positivity
  have he : exp (L d-D) = d*exp (-D) := by
    rw [sub_eq_add_neg,exp_add,show exp (L d) = d from exp_log hp]
  have h := hr H (band_size hd hn hL H w (fun i => (hw i).1) ht hm) w hw hs
    (show D ≤ 3*L d by unfold D; linarith)
  rw [he]
  unfold D W rateMass
  constructor
  · refine (mul_le_mul_of_nonneg_left h.1 hp.le).trans_eq ?_
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    ring
  · intro hD
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.2 hD) hp.le)
    ring

theorem finite_mass_range (d : ℕ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ rateMass d v ∧ rateMass d v ≤ d := by
  have hs := sum_le_sum (s:=univ) (fun i _ => (hv i).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  unfold rateMass rateAvg
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sum_nonneg (fun i _ => (hv i).1))
    (Nat.cast_nonneg _)),mul_le_of_le_one_right (Nat.cast_nonneg _) (div_le_one_of_le₀ hs
      (Nat.cast_nonneg _))⟩

end
end Transition.Band
#print axioms Transition.Band.finite_R
