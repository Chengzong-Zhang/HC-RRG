import Transition.TreeFieldCovariance
import Transition.TreeOccupancyCovarianceSpec
import Transition.TreeCorrelationScale

namespace Transition.TreeField

open Classical Finset P8Hardcore

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Centered unit-variance occupied spin at nondegenerate sites. At pinned
sites the normalization vanishes by real division by zero. -/
def normalizedSpin (μ : State G → ℝ) (i : V) (X : State G) : ℝ :=
  let p := mean μ (maskOccupied G i)
  (maskOccupied G i X - p) / Real.sqrt (p * (1 - p))

theorem occupancy_mean_mem_Icc (μ : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hprob : (∑ X, μ X) = 1) (i : V) : mean μ (maskOccupied G i) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo (X : State G) : 0 ≤ maskOccupied G i X := by unfold maskOccupied; split <;> norm_num
  have hhi (X : State G) : maskOccupied G i X ≤ 1 := by unfold maskOccupied; split <;> norm_num
  refine ⟨sum_nonneg fun X _ => mul_nonneg (hμ X) (hlo X), ?_⟩
  unfold mean
  rw [← hprob]
  exact sum_le_sum fun X _ => mul_le_of_le_one_right (hμ X) (hhi X)

theorem maskOccupied_zero_of_mean_zero (μ : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (i : V) (hp : mean μ (maskOccupied G i) = 0) {X : State G} (hX : 0 < μ X) :
    maskOccupied G i X = 0 := by
  by_cases hi : i ∈ X.val
  · have h := Finset.single_le_sum (f := fun Y : State G => μ Y * maskOccupied G i Y)
      (fun Y _ => mul_nonneg (hμ Y) (by unfold maskOccupied; split <;> norm_num)) (mem_univ X)
    change μ X * maskOccupied G i X ≤ mean μ (maskOccupied G i) at h
    rw [hp, maskOccupied, if_pos hi, mul_one] at h
    exact (not_le_of_gt hX h).elim
  · exact if_neg hi

theorem hardCore_occupancy_mean_lt_one (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (i : V) :
    mean (hardCore G u) (maskOccupied G i) < 1 := by
  let μ := hardCore G u
  have he : 0 < μ (emptyState G) := by
    simpa [μ, hardCore, weight, emptyState] using inv_pos.mpr (partition_pos G u hu)
  have hmass := hardCore_sum G u hu
  have h := Finset.single_le_sum (f := fun Y : State G => μ Y * (1 - maskOccupied G i Y))
    (fun Y _ => mul_nonneg
      (div_nonneg (prod_nonneg fun j _ => hu j) (partition_pos G u hu).le)
      (by unfold maskOccupied; split <;> norm_num)) (mem_univ (emptyState G))
  have hsum : (∑ Y, μ Y * (1 - maskOccupied G i Y)) = 1 - mean μ (maskOccupied G i) := by
    simp only [mean, mul_sub, mul_one, sum_sub_distrib, show (∑ Y, μ Y) = 1 from hmass]
  rw [hsum] at h
  have hz : maskOccupied G i (emptyState G) = 0 := by simp [maskOccupied, emptyState]
  simp only [hz, sub_zero, mul_one] at h
  exact sub_pos.mp (he.trans_le h)

theorem normalizedSpin_mean_zero (μ : State G → ℝ) (hprob : (∑ X, μ X) = 1) (i : V) :
    mean μ (normalizedSpin G μ i) = 0 := by
  let p := mean μ (maskOccupied G i)
  let d := Real.sqrt (p * (1 - p))
  change (∑ X, μ X * ((maskOccupied G i X - p) / d)) = 0
  simp only [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul, hprob, one_mul]
  change (p - p) / d = 0
  simp

theorem normalizedSpin_secondMoment_le_one (μ : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hprob : (∑ X, μ X) = 1) (i : V) :
    moment μ (normalizedSpin G μ i) (normalizedSpin G μ i) ≤ 1 := by
  let p := mean μ (maskOccupied G i)
  let d := Real.sqrt (p * (1 - p))
  have hp := occupancy_mean_mem_Icc G μ hμ hprob i
  have hD : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have he (X : State G) : μ X * ((maskOccupied G i X - p) / d) * ((maskOccupied G i X - p) / d) =
      (μ X * maskOccupied G i X - 2*p*(μ X*maskOccupied G i X) + p^2*μ X) / d^2 := by
    by_cases h : i ∈ X.val <;> simp only [maskOccupied, h, if_true, if_false] <;> ring
  change (∑ X, μ X * ((maskOccupied G i X - p) / d) * ((maskOccupied G i X - p) / d)) ≤ 1
  simp only [he, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, hprob, mul_one]
  change (p - 2*p*p + p^2) / d^2 ≤ 1
  rw [show p - 2*p*p + p^2 = p*(1-p) by ring, show d^2 = p*(1-p) from Real.sq_sqrt hD]
  by_cases h : p * (1 - p) = 0 <;> simp [h]

theorem normalizedSpin_unscale_on_support (μ : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hprob : (∑ X, μ X) = 1) (i : V) {X : State G} (hX : 0 < μ X)
    (hpi : mean μ (maskOccupied G i) < 1) :
    let p := mean μ (maskOccupied G i)
    Real.sqrt (p * (1-p)) * normalizedSpin G μ i X = maskOccupied G i X - p := by
  let p := mean μ (maskOccupied G i)
  have hp₀ : 0 ≤ p := (occupancy_mean_mem_Icc G μ hμ hprob i).1
  have hp₁ : p < 1 := hpi
  by_cases hp : p = 0
  · have hbit := maskOccupied_zero_of_mean_zero G μ hμ i hp hX
    change Real.sqrt (p * (1-p)) * ((maskOccupied G i X - p) / Real.sqrt (p * (1-p))) =
      maskOccupied G i X - p
    simp [hp, hbit]
  · have hp' : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
    have hs : Real.sqrt (p * (1-p)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp' (sub_pos.mpr hp₁))).ne'
    change Real.sqrt (p * (1-p)) * ((maskOccupied G i X - p) / Real.sqrt (p * (1-p))) =
      maskOccupied G i X - p
    exact mul_div_cancel₀ _ hs

/-- Transport the raw binary leaf innovation to the normalized cavity basis.
Only positive-mass configurations are needed, so zero-activity sites cause
no division issue at either endpoint. -/
theorem normalized_leafInnovation_on_support (μ : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hprob : (∑ X, μ X) = 1) (i j : V) {qᵢ qⱼ m₀ : ℝ} (hqᵢ : 0 ≤ qᵢ) (hqⱼ : 0 ≤ qⱼ)
    (hm₀ : m₀ < 1) (hmᵢ : mean μ (maskOccupied G i) < 1) (hmⱼ : mean μ (maskOccupied G j) < 1)
    (eⱼ : mean μ (maskOccupied G j) = qⱼ * (1 - m₀))
    (eᵢ : mean μ (maskOccupied G i) = qᵢ * (1 - mean μ (maskOccupied G j)))
    {X : State G} (hX : 0 < μ X) :
    let mᵢ := mean μ (maskOccupied G i)
    let mⱼ := mean μ (maskOccupied G j)
    let sᵢ := (1 - mⱼ) * (1 - mᵢ)
    let sⱼ := (1 - m₀) * (1 - mⱼ)
    (maskOccupied G i X - qᵢ * (1 - maskOccupied G j X)) / Real.sqrt (mᵢ * (1 - mᵢ)) =
      normalizedSpin G μ i X -
        (-Real.sqrt (qⱼ * qᵢ) * Real.sqrt sⱼ / Real.sqrt sᵢ) * normalizedSpin G μ j X := by
  let mᵢ := mean μ (maskOccupied G i)
  let mⱼ := mean μ (maskOccupied G j)
  let σᵢ := Real.sqrt (mᵢ * (1 - mᵢ))
  let σⱼ := Real.sqrt (mⱼ * (1 - mⱼ))
  let sᵢ := (1 - mⱼ) * (1 - mᵢ)
  let sⱼ := (1 - m₀) * (1 - mⱼ)
  change _ / σᵢ = _ - (-Real.sqrt (qⱼ * qᵢ) * Real.sqrt sⱼ / Real.sqrt sᵢ) * _
  have he := TreeCavity.child_regression_amplitude hqⱼ hqᵢ hm₀ hmⱼ hmᵢ eⱼ eᵢ
  change qᵢ * σⱼ / σᵢ = Real.sqrt (qⱼ * qᵢ) * Real.sqrt sⱼ / Real.sqrt sᵢ at he
  have he' : -Real.sqrt (qⱼ * qᵢ) * Real.sqrt sⱼ / Real.sqrt sᵢ = -(qᵢ * σⱼ / σᵢ) := by
    rw [he, neg_mul, neg_div]
  rw [he', neg_mul, sub_neg_eq_add]
  have hs : σⱼ * normalizedSpin G μ j X = maskOccupied G j X - mⱼ :=
    normalizedSpin_unscale_on_support G μ hμ hprob j hX hmⱼ
  calc
    _ = ((maskOccupied G i X - mᵢ) + qᵢ * (maskOccupied G j X - mⱼ)) / σᵢ := by
      have hm : mᵢ = qᵢ * (1 - mⱼ) := eᵢ
      rw [hm]
      ring
    _ = (maskOccupied G i X - mᵢ) / σᵢ + (qᵢ * σⱼ / σᵢ) * normalizedSpin G μ j X := by
      rw [← hs]
      ring

theorem normalizedSpin_moment_square (μ f : State G → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (hprob : (∑ X, μ X) = 1) (i : V) :
    let p := mean μ (maskOccupied G i)
    let c := mean μ (fun X => f X * maskOccupied G i X) - mean μ f * p
    (moment μ (normalizedSpin G μ i) (fun X => f X - mean μ f)) ^ 2 = c^2 / (p * (1 - p)) := by
  let p := mean μ (maskOccupied G i)
  let m := mean μ f
  let Δ := Real.sqrt (p * (1 - p))
  let c := mean μ (fun X => f X * maskOccupied G i X) - m * p
  change (moment μ (normalizedSpin G μ i) (fun X => f X - m))^2 = c^2 / (p * (1 - p))
  have hlin : moment μ (normalizedSpin G μ i) (fun X => f X - m) = c / Δ := by
    unfold moment normalizedSpin c
    change (∑ X, μ X * ((maskOccupied G i X - p) / Δ) * (f X - m)) = _
    have he (X : State G) : μ X * ((maskOccupied G i X - p) / Δ) * (f X - m) =
        (μ X * (f X * maskOccupied G i X) - p * (μ X * f X) -
          m * (μ X * maskOccupied G i X) + (p * m) * μ X) / Δ := by ring
    simp only [he, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, hprob, mul_one]
    change ((mean μ _ - p * m - m * p + p * m) / Δ) = _
    ring
  rw [hlin, div_pow, Real.sq_sqrt]
  exact mul_nonneg (occupancy_mean_mem_Icc G μ hμ hprob i).1
    (sub_nonneg.mpr (occupancy_mean_mem_Icc G μ hμ hprob i).2)

theorem occupancyCovariance_of_normalized_moment_bound (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (D : ℝ)
    (h : ∀ f : State G → ℝ, (∑ i, (moment (hardCore G u) (normalizedSpin G (hardCore G u) i)
      (fun X => f X - mean (hardCore G u) f))^2) ≤ D * variance (hardCore G u) f) :
    OccupancyCovarianceBound G u D := by
  intro f
  let μ := hardCore G u
  have hμ (X : State G) : 0 ≤ μ X :=
    div_nonneg (prod_nonneg fun i _ => hu i) (partition_pos G u hu).le
  have hprob := hardCore_sum G u hu
  let Q : ℝ := ∑ i, let p := mean μ (maskOccupied G i)
    let y := mean μ (fun X => f X * maskOccupied G i X) - mean μ f * p
    y^2 / (p * (1 - p))
  have hsum : (∑ i, (moment μ (normalizedSpin G μ i) (fun X => f X - mean μ f))^2) = Q :=
    sum_congr rfl fun i _ => normalizedSpin_moment_square G μ f hμ hprob i
  change Q ≤ D * variance μ f
  exact hsum.symm.trans_le (h f)

theorem scale_parent_bound {c A B : ℝ} (hc : 0 < c) (h : (c / 40000) * A ≤ B) :
    A ≤ (40000 / c) * B := by
  have hd : 0 < c / 40000 := by positivity
  have h' := (le_div_iff₀ hd).mpr (by rwa [mul_comm] : A * (c / 40000) ≤ B)
  rwa [div_div_eq_mul_div, mul_comm B 40000, ← div_mul_eq_mul_div] at h'

set_option maxHeartbeats 1000000 in
theorem occupancyCovariance_of_parent_innovations
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (parent : V → Option V) (w s : V → ℝ) {c : ℝ}
    (hc : 0 < c) (hs : ∀ i, c ≤ s i ∧ s i ≤ 1)
    (hrow : ∀ j, (∑ i, if parent i = some j then (w i)^2 else 0) ≤ 99 / 100)
    (I : V → State G → ℝ)
    (hI : ∀ i X, I i X = normalizedSpin G (hardCore G u) i X - match parent i with
      | none => 0
      | some j => (w i * Real.sqrt (s j) / Real.sqrt (s i)) * normalizedSpin G (hardCore G u) j X)
    (horth : ∀ i j, i ≠ j → moment (hardCore G u) (I i) (I j) = 0)
    (hvar : ∀ i, moment (hardCore G u) (I i) (I i) ≤ 1) :
    OccupancyCovarianceBound G u (40000 / c) := by
  apply occupancyCovariance_of_normalized_moment_bound G u hu
  intro f
  let μ := hardCore G u
  have hμ (X : State G) : 0 ≤ μ X :=
    div_nonneg (prod_nonneg fun i _ => hu i) (partition_pos G u hu).le
  let g (X : State G) := f X - mean μ f
  have he : moment μ g g = variance μ f := by
    unfold g
    simp only [moment, variance, mean, pow_two, mul_assoc]
  have h := moment_parent_innovations μ g (normalizedSpin G μ) parent w s hc hs hμ hrow I hI horth hvar
  exact scale_parent_bound hc (h.trans_eq he)

/-- The pointwise innovation representation is needed only on the support
of the hard-core law. This handles configurations given zero mass by pins. -/
theorem occupancyCovariance_of_parent_innovations_on_support
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (parent : V → Option V) (w s : V → ℝ) {c : ℝ}
    (hc : 0 < c) (hs : ∀ i, c ≤ s i ∧ s i ≤ 1)
    (hrow : ∀ j, (∑ i, if parent i = some j then (w i)^2 else 0) ≤ 99 / 100)
    (I : V → State G → ℝ)
    (hI : ∀ i X, 0 < hardCore G u X → I i X = normalizedSpin G (hardCore G u) i X - match parent i with
      | none => 0
      | some j => (w i * Real.sqrt (s j) / Real.sqrt (s i)) * normalizedSpin G (hardCore G u) j X)
    (horth : ∀ i j, i ≠ j → moment (hardCore G u) (I i) (I j) = 0)
    (hvar : ∀ i, moment (hardCore G u) (I i) (I i) ≤ 1) :
    OccupancyCovarianceBound G u (40000 / c) := by
  let μ := hardCore G u
  let J (i : V) (X : State G) := normalizedSpin G μ i X - match parent i with
    | none => 0
    | some j => (w i * Real.sqrt (s j) / Real.sqrt (s i)) * normalizedSpin G μ j X
  have he (i j : V) : moment μ (J i) (J j) = moment μ (I i) (I j) := by
    unfold moment
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : μ X = 0
    · simp [hX]
    · have hpos : 0 < μ X := lt_of_le_of_ne
        (div_nonneg (prod_nonneg fun k _ => hu k) (partition_pos G u hu).le) (Ne.symm hX)
      rw [hI i X hpos, hI j X hpos]
  exact occupancyCovariance_of_parent_innovations G u hu parent w s hc hs hrow J
    (fun _ _ => rfl) (fun i j hij => (he i j).trans (horth i j hij))
    (fun i => (he i i).trans_le (hvar i))

end

end Transition.TreeField

#print axioms Transition.TreeField.normalizedSpin_secondMoment_le_one
#print axioms Transition.TreeField.normalized_leafInnovation_on_support
#print axioms Transition.TreeField.occupancyCovariance_of_normalized_moment_bound
#print axioms Transition.TreeField.occupancyCovariance_of_parent_innovations_on_support
