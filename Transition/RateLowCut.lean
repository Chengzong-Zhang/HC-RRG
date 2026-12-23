import Transition.RateCut

namespace Transition
noncomputable section
open P8Hardcore Real Finset Filter Classical
variable {n d : ℕ} {G : Graph n}

def rateMass (d : ℕ) (q : Fin n → ℝ) := d*rateAvg q

theorem rate_low_cuts (hc : RateCut d n G) (hL : 100 ≤ L d)
    (q R : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/L d^10)
    (hR : ∀ i, 0 ≤ R i ∧ R i ≤ 1) :
    let M := rateMass d q
    let W := rateMass d R
    M*M-(1/L d^4)*M*M-2000*L d^5*(1/L d^10)*M ≤
      rateMass d (fun i => q i*rateAdj G q i) ∧
    rateMass d (fun i => R i*rateAdj G q i) ≤
      W*M+(1/L d^4)*W*M+1000*L d^5*((1/L d^10)*W+M) := by
  intro M W
  have hp : 0 < L d := by linarith
  have hq' := (abs_le.mp (hc (1/L d^10) (by positivity) q q hq hq)).1
  have hr (i : Fin n) : 0 ≤ 1/L d^10*R i ∧ 1/L d^10*R i ≤ 1/L d^10 :=
    ⟨mul_nonneg (by positivity) (hR i).1,mul_le_of_le_one_right (by positivity) (hR i).2⟩
  have hR' := (abs_le.mp (hc (1/L d^10) (by positivity) (fun i => 1/L d^10*R i) q hr hq)).2
  have ha (x : Fin n → ℝ) : rateAvg (fun i => 1/L d^10*x i) = 1/L d^10*rateAvg x := by
    unfold rateAvg
    rw [← mul_sum,mul_div_assoc]
  rw [show (fun i => 1/L d^10*R i*rateAdj G q i) = (fun i => 1/L d^10*(R i*rateAdj G q i)) by
    funext i; ring,ha,ha] at hR'
  have hf : L d/(1/L d^4) = L d^5 := by rw [one_div,div_inv_eq_mul]; ring
  rw [hf] at hR' hq'
  unfold M W rateMass
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) d)]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/L d^10)
    linarith only [mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg (α:=ℝ) d)]

theorem rate_low_cut_error {M W : ℝ} (hL : 100 ≤ L d) (hm : 0 ≤ M) (hm' : M ≤ 2*L d) :
    M*(M-1) ≤ M*M-(1/L d^4)*M*M-2000*L d^5*(1/L d^10)*M ∧
    (L d^18/2 ≤ W → W*M+(1/L d^4)*W*M+1000*L d^5*((1/L d^10)*W+M) ≤ W*(M+1)) := by
  have hp : 0 < L d := by linarith
  have h1 : 1 ≤ L d := by linarith
  have h4 : 1/L d^4*M ≤ 0.25 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [hm',pow_le_pow_right₀ h1 (by decide : 2 ≤ 4),
      mul_le_mul_of_nonneg_left hL hp.le,hp]
  have h5 : 2000*L d^5*(1/L d^10) ≤ 0.25 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ h1 (by decide : 7 ≤ 10),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2)
        (pow_nonneg hp.le 5),pow_nonneg hp.le 5]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h4 hm,mul_le_mul_of_nonneg_right h5 hm,hm]
  intro hw
  have hw' : 0 ≤ W := le_trans (by positivity) hw
  have he : 1000*L d^5*M ≤ 0.5*W := by
    linarith only [mul_le_mul_of_nonneg_left hm' (pow_nonneg hp.le 5),hw,
      pow_le_pow_right₀ h1 (by decide : 8 ≤ 18),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2)
        (pow_nonneg hp.le 6),pow_nonneg hp.le 6]
  linarith only [he,hw',mul_le_mul_of_nonneg_right h4 hw',mul_le_mul_of_nonneg_right h5 hw']

end
end Transition
#print axioms Transition.rate_low_cuts
#print axioms Transition.rate_low_cut_error
