import Transition.RelaxedAnchorTest
namespace Transition.Relaxed
open Real Finset
noncomputable section
open Classical
variable {n d m : ℕ} {α D μ : ℝ}
variable (T : Finset (Fin n) → Pairing n d → Prop)

theorem mean_pass_quadratic (hn : 0 < n) (hD : 0 ≤ D) (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    (hne : 0 < (Fintype.card (Pairing n d):ℝ)) (m : ℕ) :
    (4*α*D*μ) * pairAvg (passCount T m) ≤
      α^2 * pairAvg (fun p : Pairing n d => anchorCount m p^2) +
      (2*D*μ)^2*uniformFunctionPairingProb n d (coexist T m) +
      4*D*pairAvg (heavyPairs (d:=d) (n:=n) m) + α^2*D*μ^2 := by
  have ha := div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) (fun p _ => pass_quadratic T (m:=m) hn p hD hμ hα)) hne.le
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hne.ne',mul_div_assoc] at ha
  simp only [pairAvg,pairingProb_as_mean]
  simpa only [mul_div_assoc] using ha

theorem coexist_prob (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (h : RateScale d ((m:ℝ)/n))
    (ht : passRate T m α) (hα : 0 < α)
    (hsmall : 4*momentPoly n d m * exp ((n:ℝ)*(-((m:ℝ)/n)^4)) ≤ α^2) :
    α^2/(4*momentPoly n d m) ≤ uniformFunctionPairingProb n d (coexist T m) := by
  let D := momentPoly n d m
  let μ := anchorMean n d m
  have hμ : 0 < μ := anchor_mean_pos he (density_half hn h).le
  have hD : 0 < D := momentPoly_pos _ _ _
  have hne : 0 < (Fintype.card (Pairing n d):ℝ) := by
    by_contra! hh
    have hz := le_antisymm hh (Nat.cast_nonneg _)
    unfold μ anchorMean at hμ
    simp [hz] at hμ
  have hb := mean_pass_quadratic T hn hD.le hμ.le hα.le hne m
  have h1 : pairAvg (fun p : Pairing n d => anchorCount m p^2) ≤ D*μ^2 :=
    anchor_second hn hd he h
  have h2 : pairAvg (heavyPairs (n:=n) (d:=d) m) ≤ D*exp ((n:ℝ)*(-((m:ℝ)/n)^4))*μ^2 :=
    anchor_heavy hn hd he h
  have h3 : α * μ ≤ pairAvg (passCount T m) := pass_mean T ht
  change 4*D * _ ≤ _ at hsmall
  change α^2/(4*D) ≤ _
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < D*μ^2)
  linarith only [hb,mul_le_mul_of_nonneg_left h1 (sq_nonneg α),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*D),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4*α*D*μ),
    mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ D*μ^2)]
end
end Transition.Relaxed
