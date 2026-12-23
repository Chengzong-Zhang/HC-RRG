import Transition.TreeFieldMask
import Transition.TreeFieldVarianceFlow

namespace Transition.TreeField

open Classical Finset P8Hardcore

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Posterior distribution conditioned on exactly the occupied mask `X`
being revealed by time `t`. -/
def maskPosterior (b : State G → ℝ) (X : State G) (t : ℝ) (Y : State G) : ℝ :=
  if X.val ⊆ Y.val then b Y * Real.exp (-((Y.val.card - X.val.card : ℕ) : ℝ) * t) /
    maskWeight G b X t else 0

theorem maskPosterior_mean (b f : State G → ℝ) (X : State G) (t : ℝ) :
    mean (maskPosterior G b X t) f = maskWeight G (fun Y => b Y * f Y) X t / maskWeight G b X t := by
  unfold mean maskPosterior maskWeight
  rw [Finset.sum_div]
  refine sum_congr rfl fun Y _ => ?_
  split <;> simp_all
  all_goals ring

theorem maskPosterior_prob (b : State G → ℝ) (hb : ∀ X, 0 < b X) (X : State G) (t : ℝ) :
    (∀ Y, 0 ≤ maskPosterior G b X t Y) ∧ (∑ Y, maskPosterior G b X t Y) = 1 := by
  have hW := maskWeight_pos G b hb X t
  constructor
  · intro Y
    unfold maskPosterior
    split
    · exact div_nonneg (mul_nonneg (hb Y).le (Real.exp_pos _).le) hW.le
    · exact le_rfl
  · simpa only [mean, mul_one, div_self hW.ne'] using maskPosterior_mean G b (fun _ => 1) X t

/-- Revealing one occupied site updates the posterior by conditioning on
that site's occupation. The reveal factor is the corresponding marginal. -/
theorem maskPosterior_mean_occupied (b f : State G → ℝ) (hb : ∀ X, 0 < b X)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    let Y := insertState G X i hi
    let p := Real.exp (-t) * maskWeight G b Y t / maskWeight G b X t
    mean (maskPosterior G b X t) (fun U => f U * maskOccupied G i U) =
      p * mean (maskPosterior G b Y t) f := by
  dsimp only
  rw [maskPosterior_mean, maskPosterior_mean]
  simp only [← mul_assoc]
  rw [maskWeight_occupied G (fun U => b U * f U) X i hi t]
  have hx := (maskWeight_pos G b hb X t).ne'
  have hy := (maskWeight_pos G b hb (insertState G X i hi) t).ne'
  field_simp [hx, hy]
  ring

theorem maskPosterior_occupied_mass (b : State G → ℝ) (hb : ∀ X, 0 < b X)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G b X t) (maskOccupied G i) =
      Real.exp (-t) * maskWeight G b (insertState G X i hi) t / maskWeight G b X t := by
  have h := maskPosterior_mean_occupied G b (fun _ => 1) hb X i hi t
  simpa only [mean, one_mul, mul_one, (maskPosterior_prob G b hb (insertState G X i hi) t).2] using h

theorem maskPosterior_occupied_lt_one (b : State G → ℝ) (hb : ∀ X, 0 < b X)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G b X t) (maskOccupied G i) < 1 := by
  let ν := maskPosterior G b X t
  have hpos : 0 < ν X := by
    unfold ν maskPosterior
    simpa only [Subset.rfl, if_pos, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
      mul_one] using div_pos (hb X) (maskWeight_pos G b hb X t)
  have hle := single_le_sum (f := fun Y : State G => ν Y * (1 - maskOccupied G i Y))
    (fun Y _ => mul_nonneg ((maskPosterior_prob G b hb X t).1 Y)
      (by unfold maskOccupied; split <;> norm_num)) (mem_univ X)
  have hsum : (∑ Y, ν Y * (1 - maskOccupied G i Y)) = 1 - mean ν (maskOccupied G i) := by
    simp only [mean, mul_sub, mul_one, sum_sub_distrib, show (∑ Y, ν Y) = 1 from
      (maskPosterior_prob G b hb X t).2]
  rw [hsum] at hle
  have hzero : maskOccupied G i X = 0 := if_neg hi.1
  simp only [hzero, sub_zero, mul_one] at hle
  exact sub_pos.mp (hpos.trans_le hle)

/-- The quadratic contribution of a reveal is the squared occupied-spin
covariance divided by the occupied-spin marginal. -/
theorem maskPosterior_revealCov (b f : State G → ℝ) (hb : ∀ X, 0 < b X)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    let Y := insertState G X i hi
    let ν := maskPosterior G b X t
    let p := mean ν (maskOccupied G i)
    let m := mean ν f
    let cov := mean ν (fun U => f U * maskOccupied G i U) - m * p
    p * (mean (maskPosterior G b Y t) f - m)^2 = cov^2 / p := by
  dsimp only
  have hpos : 0 < mean (maskPosterior G b X t) (maskOccupied G i) := by
    rw [maskPosterior_occupied_mass G b hb X i hi t]
    exact div_pos (mul_pos (Real.exp_pos _) (maskWeight_pos G b hb _ _)) (maskWeight_pos G b hb _ _)
  rw [maskPosterior_mean_occupied G b f hb X i hi t,
    ← maskPosterior_occupied_mass G b hb X i hi t]
  field_simp [hpos.ne']
  ring

omit [Fintype V] in
private theorem maskReveal_empty_time (X : State G) :
    maskReveal G X 0 = if X = emptyState G then 1 else 0 := by
  by_cases h : X = emptyState G
  · simp [h, maskReveal, emptyState]
  · have hc : X.val.card ≠ 0 := fun hcard => h (Subtype.ext (card_eq_zero.mp hcard))
    simp [h, hc, maskReveal]

private theorem maskWeight_empty_time (b : State G → ℝ) :
    maskWeight G b (emptyState G) 0 = ∑ Y, b Y := by
  simp [maskWeight, emptyState]

theorem maskMass_conserved (b : State G → ℝ) (t : ℝ) :
    (∑ X, maskReveal G X t * maskWeight G b X t) = ∑ Y, b Y := by
  let M (s : ℝ) := ∑ X, maskReveal G X s * maskWeight G b X s
  have hM (s : ℝ) : HasDerivAt M 0 s := by
    have h := HasDerivAt.sum (fun X (_ : X ∈ (univ : Finset (State G))) =>
      (maskReveal_hasDerivAt G X s).mul (maskWeight_hasDerivAt G b X s))
    convert h using 1
    symm
    rw [sum_add_distrib, add_eq_zero_iff_eq_neg]
    simp only [mul_sum, sum_mul, mul_neg, neg_mul, sum_neg_distrib, neg_neg]
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by ring
  have he := is_const_of_deriv_eq_zero (fun s => (hM s).differentiableAt)
    (fun s => (hM s).deriv) t 0
  change M t = _
  rw [he]
  unfold M
  simp only [maskReveal_empty_time, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  exact maskWeight_empty_time G b

theorem expectedMaskMean_conserved (b f : State G → ℝ) (hb : ∀ X, 0 < b X) (t : ℝ) :
    (∑ X, maskReveal G X t * maskWeight G b X t * mean (maskPosterior G b X t) f) = mean b f := by
  have he (X : State G) : maskReveal G X t * maskWeight G b X t * mean (maskPosterior G b X t) f =
      maskReveal G X t * maskWeight G (fun Y => b Y * f Y) X t := by
    rw [maskPosterior_mean]
    field_simp [(maskWeight_pos G b hb X t).ne']
    ring
  simp only [he, maskMass_conserved]
  rfl

private theorem sum_maskCovers (X : State G) (F : State G → ℝ) :
    (∑ Y, maskEdge G X Y * F Y) = ∑ i, if hi : Available G X i then F (insertState G X i hi) else 0 := by
  calc
    _ = ∑ Y ∈ univ.filter (maskCover G X), F Y := by
      rw [sum_filter]
      refine sum_congr rfl fun Y _ => ?_
      by_cases h : maskCover G X Y <;> simp [h, maskEdge]
    _ = ∑ i ∈ univ.filter (Available G X), if hi : Available G X i then F (insertState G X i hi) else 0 := by
      symm
      have ha (i : V) (hi : i ∈ univ.filter (Available G X)) := (mem_filter.mp hi).2
      refine sum_bij (fun i hi => insertState G X i (ha i hi)) ?_ ?_ ?_ ?_
      · exact fun i hi => mem_filter.mpr ⟨mem_univ _, maskCover_insert G X i (ha i hi)⟩
      · intro i hi j hj he
        have hv := congrArg Subtype.val he
        change insert i X.val = insert j X.val at hv
        have hmem : i ∈ insert j X.val := hv ▸ mem_insert_self _ _
        exact (mem_insert.mp hmem).resolve_right (ha i hi).1
      · intro Y hY
        obtain ⟨i, hi, he⟩ := maskCover_eq_insert G (mem_filter.mp hY).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, he.symm⟩
      · exact fun i hi => dif_pos (ha i hi)
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : Available G X i <;> simp [hi]

/-- The total reveal loss agrees with the sum of covariance losses over
the available coordinates in the current posterior. -/
theorem maskLoss_eq_covariance (b f : State G → ℝ) (hb : ∀ X, 0 < b X)
    (X : State G) (t : ℝ) :
    let ν := maskPosterior G b X t
    (∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
      (mean (maskPosterior G b Y t) f - mean ν f)^2) =
      maskWeight G b X t * ∑ i, if Available G X i then
        (mean ν (fun U => f U * maskOccupied G i U) - mean ν f * mean ν (maskOccupied G i))^2 /
          mean ν (maskOccupied G i) else 0 := by
  dsimp only
  have he (Y : State G) : Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
      (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2 =
      maskEdge G X Y * (Real.exp (-t) * maskWeight G b Y t *
        (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2) := by ring
  simp only [he, sum_maskCovers, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Available G X i
  · rw [dif_pos hi, if_pos hi, ← maskPosterior_revealCov G b f hb X i hi t,
      maskPosterior_occupied_mass G b hb X i hi t]
    field_simp [(maskWeight_pos G b hb X t).ne']
  · simp [hi]

/-- Exact derivative of the expected posterior variance under the occupied-site
reveal process, after substituting its finite mask transitions. -/
theorem maskVariance_hasDerivAt (b f : State G → ℝ) (hb : ∀ X, 0 < b X) (t : ℝ) :
    HasDerivAt (fun s => (∑ Y, b Y * (f Y)^2) -
      ∑ X, maskReveal G X s * maskWeight G b X s * (mean (maskPosterior G b X s) f)^2)
      (-(∑ X, ∑ Y, Real.exp (-t) * maskEdge G X Y * maskReveal G X t * maskWeight G b Y t *
        (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2)) t := by
  simp only [maskPosterior_mean]
  exact (explainedSecondMoment_hasDerivAt (maskEdge G) (maskReveal G) (maskWeight G b)
    (maskWeight G (fun Y => b Y * f Y)) (fun X => (maskWeight_pos G b hb X t).ne')
    (fun X => maskReveal_hasDerivAt G X t) (fun X => maskWeight_hasDerivAt G b X t)
    (fun X => maskWeight_hasDerivAt G (fun Y => b Y * f Y) X t)).const_sub _

def expectedMaskVariance (b f : State G → ℝ) (t : ℝ) : ℝ :=
  ∑ X, maskReveal G X t * maskWeight G b X t * variance (maskPosterior G b X t) f

private theorem variance_second_moment {S : Type*} [Fintype S] (p f : S → ℝ)
    (hp : (∑ x, p x) = 1) :
    variance p f = mean p (fun x => (f x)^2) - (mean p f)^2 := by
  let m := mean p f
  change (∑ x, p x * (f x - m)^2) = _
  have he (x : S) : p x * (f x - m)^2 = p x * (f x)^2 - 2*m*(p x*f x) + m^2*p x := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, mul_one]
  unfold m mean
  ring

theorem expectedMaskVariance_eq (b f : State G → ℝ) (hb : ∀ X, 0 < b X) (t : ℝ) :
    expectedMaskVariance G b f t = (∑ Y, b Y * (f Y)^2) -
      ∑ X, maskReveal G X t * maskWeight G b X t * (mean (maskPosterior G b X t) f)^2 := by
  unfold expectedMaskVariance
  have he (X : State G) : variance (maskPosterior G b X t) f =
      mean (maskPosterior G b X t) (fun Y => (f Y)^2) - (mean (maskPosterior G b X t) f)^2 :=
    variance_second_moment _ _ (maskPosterior_prob G b hb X t).2
  simp only [he, mul_sub, sum_sub_distrib]
  congr 1
  calc
    _ = ∑ X, maskReveal G X t * maskWeight G (fun Y => b Y * (f Y)^2) X t := by
      refine sum_congr rfl fun X _ => ?_
      rw [maskPosterior_mean]
      field_simp [(maskWeight_pos G b hb X t).ne']
      ring
    _ = _ := maskMass_conserved G _ t

theorem expectedMaskVariance_zero (b f : State G → ℝ)
    (hprob : (∑ X, b X) = 1) : expectedMaskVariance G b f 0 = variance b f := by
  unfold expectedMaskVariance
  simp only [maskReveal_empty_time, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    maskWeight_empty_time, hprob]
  have he : maskPosterior G b (emptyState G) 0 = b := by
    funext Y
    have hsub : (emptyState G).val ⊆ Y.val := empty_subset _
    rw [maskPosterior, if_pos hsub, maskWeight_empty_time G b, hprob]
    simp
  rw [he]

/-- Finite occupied-site attenuation transfers a uniform bound on the
posterior reveal loss into a relative lower bound for posterior variance. -/
theorem expectedMaskVariance_retention (b f : State G → ℝ) (hb : ∀ X, 0 < b X)
    (hprob : (∑ X, b X) = 1) {C T : ℝ} (hT : 0 ≤ T)
    (hLoss : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ X : State G,
      (∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
        (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2) ≤
      C * maskWeight G b X t * variance (maskPosterior G b X t) f) :
    Real.exp (-(C * T)) * variance b f ≤ expectedMaskVariance G b f T := by
  let D (t : ℝ) := -(∑ X, ∑ Y, Real.exp (-t) * maskEdge G X Y * maskReveal G X t * maskWeight G b Y t *
    (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2)
  have hD (t : ℝ) : HasDerivAt (expectedMaskVariance G b f) (D t) t := by
    have he := funext (expectedMaskVariance_eq G b f hb)
    rw [he]
    exact maskVariance_hasDerivAt G b f hb t
  rw [← expectedMaskVariance_zero G b f hprob]
  refine variance_retention (expectedMaskVariance G b f) D hT (fun t _ => hD t) ?_
  intro t ht
  unfold D expectedMaskVariance
  rw [neg_mul, neg_le_neg_iff, mul_sum]
  refine sum_le_sum fun X _ => ?_
  have hA : 0 ≤ maskReveal G X t := by
    unfold maskReveal
    exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))) _
  have he : (∑ Y, Real.exp (-t) * maskEdge G X Y * maskReveal G X t * maskWeight G b Y t *
      (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2) =
      maskReveal G X t * ∑ Y, Real.exp (-t) * maskEdge G X Y * maskWeight G b Y t *
        (mean (maskPosterior G b Y t) f - mean (maskPosterior G b X t) f)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun Y _ => by ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hLoss t ht X) hA).trans_eq (by ring)

end

end Transition.TreeField

#print axioms Transition.TreeField.maskMass_conserved
#print axioms Transition.TreeField.maskVariance_hasDerivAt
#print axioms Transition.TreeField.maskPosterior_revealCov
#print axioms Transition.TreeField.expectedMaskMean_conserved
#print axioms Transition.TreeField.maskLoss_eq_covariance
#print axioms Transition.TreeField.expectedMaskVariance_retention
