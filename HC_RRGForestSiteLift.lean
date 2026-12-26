import HC_RRGForestSiteEnergy
import Transition.TreeFieldLift

namespace Transition.TreeField
open Classical Finset P8Hardcore
noncomputable section
set_option maxHeartbeats 2400000

private theorem site_covariance_mass_comparison (p b : ℝ) (hp : 0 < p) (hp' : p < 1) :
    b ^ 2 / p ≤ b ^ 2 / (p * (1 - p)) :=
  div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp (sub_pos.mpr hp'))
    (mul_le_of_le_one_right hp.le (by linarith only [hp.le]))

theorem siteMaskLoss_le_of_covariance {V : Type} [Fintype V] (G : SimpleGraph V) (z : V → ℝ) {C : ℝ} (hz : ∀ i, 0 < z i)
    (X : State G) (f : State G → ℝ) (t : ℝ)
    (hC : OccupancyCovarianceBound G (siteMaskField G X (fun i => Real.exp (-t) * z i)) C) :
    let b := hardCore G z
    (∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
      (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2) ≤
      C * maskWeight G b X t * variance (maskPosterior G b X t) f := by
  let b := hardCore G z
  let ν := maskPosterior G b X t
  let μ := hardCore G (siteMaskField G X (fun i => Real.exp (-t) * z i))
  let g := completeObservable G X f
  have hb : ∀ X, 0 < b X := hardCore_pos G z hz
  have hv : variance ν f = variance μ g := siteMaskPosterior_pinVariance G z hz X f t
  let p (i : V) := mean μ (maskOccupied G i)
  let q (i : V) := mean ν (maskOccupied G i)
  let bν (i : V) := mean ν (fun Y => f Y * maskOccupied G i Y) - mean ν f * q i
  let bμ (i : V) := mean μ (fun R => g R * maskOccupied G i R) - mean μ g * p i
  let term (i : V) := if Available G X i then (bν i)^2 / q i else 0
  have hu (j : V) : 0 ≤ siteMaskField G X (fun k => Real.exp (-t) * z k) j := by
    unfold siteMaskField
    split
    · exact mul_nonneg (Real.exp_pos _).le (hz j).le
    · exact le_rfl
  have hμ₀ (Y : State G) : 0 ≤ μ Y :=
    div_nonneg (prod_nonneg fun j _ => hu j) (partition_pos G _ hu).le
  have hμ₁ : (∑ Y, μ Y) = 1 := hardCore_sum G _ hu
  have hbit₀ (i : V) (Y : State G) : 0 ≤ maskOccupied G i Y := by
    unfold maskOccupied
    split <;> norm_num
  have hbit₁ (i : V) (Y : State G) : maskOccupied G i Y ≤ 1 := by
    unfold maskOccupied
    split <;> norm_num
  have hpos (i : V) : 0 ≤ p i := sum_nonneg fun Y _ => mul_nonneg (hμ₀ Y) (hbit₀ i Y)
  have hle (i : V) : p i ≤ 1 := by
    unfold p mean
    rw [← hμ₁]
    exact sum_le_sum fun Y _ => mul_le_of_le_one_right (hμ₀ Y) (hbit₁ i Y)
  have hP (i : V) (hi : Available G X i) : q i = p i := siteMaskPosterior_pinOccupiedMass G z hz X i hi t
  have hB (i : V) (hi : Available G X i) : bν i = bμ i := by
    have hm : mean ν f = mean μ g := siteMaskPosterior_pinMoment G z hz X f t
    have hfm : mean ν (fun Y => f Y * maskOccupied G i Y) =
        mean μ (fun R => g R * maskOccupied G i R) := siteMaskPosterior_pinOccupiedMoment G z hz X f i hi t
    unfold bν bμ
    rw [hm, hfm, hP i hi]
  have hterm (i : V) : term i ≤ (bμ i)^2 / (p i * (1 - p i)) := by
    by_cases hi : Available G X i
    · have hp₀ : 0 < p i :=
        (div_pos (mul_pos (Real.exp_pos _) (maskWeight_pos G b hb (insertState G X i hi) t))
          (maskWeight_pos G b hb X t)).trans_eq
          ((maskPosterior_occupied_mass G b hb X i hi t).symm.trans (hP i hi))
      have hq₁ : q i < 1 := maskPosterior_occupied_lt_one G b hb X i hi t
      have hp₁ : p i < 1 := (hP i hi) ▸ hq₁
      change (if Available G X i then (bν i)^2 / q i else 0) ≤ _
      rw [if_pos hi, hP i hi, hB i hi]
      exact site_covariance_mass_comparison _ _ hp₀ hp₁
    · simp only [term, if_neg hi]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (hpos i) (sub_nonneg.mpr (hle i)))
  have hsum : (∑ i, term i) ≤ C * variance μ g := by
    have hcov := hC g
    change (∑ i, (bμ i)^2 / (p i * (1 - p i))) ≤ C * variance μ g at hcov
    exact (sum_le_sum fun i _ => hterm i).trans hcov
  change (∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
      (mean (maskPosterior G b Y t) f - mean ν f)^2) ≤ C * maskWeight G b X t * variance ν f
  calc
    _ = maskWeight G b X t * ∑ i, term i := maskLoss_eq_covariance G b f hb X t
    _ ≤ maskWeight G b X t * (C * variance μ g) :=
      mul_le_mul_of_nonneg_left hsum (maskWeight_pos G b hb X t).le
    _ = _ := by rw [← hv, ← mul_assoc, mul_comm (maskWeight G b X t) C]

/-- Anneal to the subunit activity interval, apply the pinned Poincaré
bound, and transport the birth energy back to the original law. -/
theorem siteAnnealed_birth_poincare {V : Type} [Fintype V] (G : SimpleGraph V)
    (z : V → ℝ) {C K : ℝ} (hz : ∀ i, 0 < z i) (hzcap : ∀ i, z i ≤ (19 / 20) * Real.exp 2) (hK : 0 < K)
    (hcov : ∀ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ (19 / 20) * Real.exp 2) →
      OccupancyCovarianceBound G u C)
    (hKvar : ∀ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ (19 / 20 : ℝ)) → ∀ f : State G → ℝ,
      variance (hardCore G u) f ≤ K * birthEnergy G u f) (f : State G → ℝ) :
    variance (hardCore G z) f ≤ (Real.exp (C * 2) * K) * birthEnergy G z f := by
  let cap := (19 / 20 : ℝ) * Real.exp 2
  have hcap : 0 < cap := by unfold cap; positivity
  have hb : ∀ X, 0 < hardCore G z X := hardCore_pos G _ hz
  have hprob := hardCore_sum G z (fun i => (hz i).le)
  let b := hardCore G z
  have hMaskField (t : ℝ) (ht : 0 ≤ t) (X : State G) (i : V) :
      0 ≤ siteMaskField G X (fun j => Real.exp (-t) * z j) i ∧ siteMaskField G X (fun j => Real.exp (-t) * z j) i ≤ cap := by
    unfold siteMaskField
    split
    · refine ⟨mul_nonneg (Real.exp_pos _).le (hz i).le, ?_⟩
      exact (mul_le_of_le_one_left (hz i).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans (hzcap i)
    · exact ⟨le_rfl, hcap.le⟩
  have hCov (t : ℝ) (ht : 0 ≤ t) (X : State G) :
      OccupancyCovarianceBound G (siteMaskField G X (fun i => Real.exp (-t) * z i)) C :=
    hcov _ (hMaskField t ht X)
  have hLoss (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 2) (X : State G) :
      (∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
        (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2) ≤
      C * maskWeight G b X t * variance (maskPosterior G b X t) f :=
    siteMaskLoss_le_of_covariance G z hz X f t (hCov t ht.1 X)
  have hent : Real.exp (-(C * 2)) * variance b f ≤ expectedMaskVariance G b f 2 :=
    expectedMaskVariance_retention G b f hb hprob (C := C) (T := 2) (by norm_num) hLoss
  have hsmall (i : V) : Real.exp (-2) * z i ≤ (19 / 20 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hzcap i)
  let summand (X : State G) := maskReveal G X 2 * maskWeight G b X 2 *
    birthEnergy G (siteMaskField G X (fun i => Real.exp (-2) * z i)) (completeObservable G X f)
  have hpin (X : State G) :
      maskReveal G X 2 * maskWeight G b X 2 * variance (maskPosterior G b X 2) f ≤
        K * summand X := by
    have hup (i : V) : 0 ≤ siteMaskField G X (fun j => Real.exp (-2) * z j) i ∧
        siteMaskField G X (fun j => Real.exp (-2) * z j) i ≤ (19 / 20 : ℝ) := by
      unfold siteMaskField
      split
      · exact ⟨mul_nonneg (Real.exp_pos _).le (hz i).le, hsmall i⟩
      · constructor <;> norm_num
    have hv := siteMaskPosterior_pinVariance G z hz X f 2
    change variance (maskPosterior G b X 2) f =
      variance (hardCore G (siteMaskField G X (fun i => Real.exp (-2) * z i))) (completeObservable G X f) at hv
    rw [hv]
    have hpos : 0 ≤ maskReveal G X 2 * maskWeight G b X 2 := by
      apply mul_nonneg _ (maskWeight_pos G b hb X 2).le
      unfold maskReveal
      exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) _
    exact (mul_le_mul_of_nonneg_left (hKvar _ hup _) hpos).trans_eq (by
      unfold summand
      rw [mul_left_comm])
  have hV : expectedMaskVariance G b f 2 ≤
      K * (Real.exp (-2) * birthEnergy G z f) := by
    calc
      _ ≤ ∑ X, K * summand X := sum_le_sum fun X _ => hpin X
      _ = K * ∑ X, summand X := (mul_sum _ _ _).symm
      _ = _ := congrArg (K * ·) (siteAverage_pinBirthEnergy G z hz f 2)
  have hnon := birthEnergy_nonneg G z hz f
  have htrans : Real.exp (-(C * 2)) * variance b f ≤ K * birthEnergy G z f :=
    (hent.trans hV).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnon
      (Real.exp_le_one_iff.mpr (by norm_num))) hK.le)
  rw [Real.exp_neg, ← div_eq_inv_mul] at htrans
  exact ((div_le_iff₀ (Real.exp_pos _)).mp htrans).trans_eq (by ring)


end
end Transition.TreeField


