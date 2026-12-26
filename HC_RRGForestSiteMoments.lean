import HC_RRGForestSiteMask

namespace Transition.TreeField
open Classical Finset P8Hardcore
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The unnormalized posterior is a constant times the residual-field moment. -/
theorem siteMaskWeight_pinMoment (z : V → ℝ) (X : State G)
    (f : State G → ℝ) (t : ℝ) :
    maskWeight G (fun Y => hardCore G z Y * f Y) X t =
      (weight G z X / partition G z) *
        ∑ R, weight G (siteMaskField G X (fun i => Real.exp (-t) * z i)) R *
          completeObservable G X f R := by
  unfold maskWeight
  rw [← sum_filter]
  have hr (R : State G) : weight G (siteMaskField G X (fun i => Real.exp (-t) * z i)) R *
      completeObservable G X f R = if maskResidual G X R then
        (Real.exp (-t)) ^ R.val.card * weight G z R * completeObservable G X f R else 0 := by
    rw [siteMaskField_weight]
    split
    · simp only [weight, prod_mul_distrib, prod_const]
    · simp
  simp only [hr, ← sum_filter, mul_sum]
  refine sum_bij (fun Y _ => residualState G X Y) ?_ ?_ ?_ ?_
  · intro Y hY
    exact mem_filter.mpr ⟨mem_univ _, residualState_allowed G (mem_filter.mp hY).2⟩
  · intro Y hY Z hZ he
    have hXY := (mem_filter.mp hY).2
    have hXZ := (mem_filter.mp hZ).2
    have hvY := congrArg Subtype.val (maskComplete_residual G hXY)
    have hvZ := congrArg Subtype.val (maskComplete_residual G hXZ)
    change X.val ∪ (residualState G X Y).val = Y.val at hvY
    change X.val ∪ (residualState G X Z).val = Z.val at hvZ
    exact Subtype.ext (hvY.symm.trans ((congrArg (fun R : State G => X.val ∪ R.val) he).trans hvZ))
  · intro R hR
    have ha := (mem_filter.mp hR).2
    exact ⟨maskComplete G X R ha, mem_filter.mpr ⟨mem_univ _, maskComplete_supset G X R ha⟩,
      residual_maskComplete G X R ha⟩
  · intro Y hY
    have hXY := (mem_filter.mp hY).2
    have hR := residualState_allowed G hXY
    have hc : (residualState G X Y).val.card = Y.val.card - X.val.card := card_sdiff hXY
    have hd : Disjoint X.val (residualState G X Y).val := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (mem_sdiff.mp hj).2 hi
    have he : X.val ∪ (residualState G X Y).val = Y.val := by
      exact congrArg Subtype.val (maskComplete_residual G hXY)
    have hw : weight G z Y = weight G z X * weight G z (residualState G X Y) := by
      unfold weight
      rw [← prod_union hd, he]
    simp only [hardCore, completeObservable, dif_pos hR, maskComplete_residual G hXY, hc]
    rw [hw, ← Real.exp_nat_mul]
    have hex : ((Y.val.card - X.val.card : ℕ) : ℝ) * -t =
        -((Y.val.card - X.val.card : ℕ) : ℝ) * t := by ring
    rw [hex]
    ring

/-- Posterior under arbitrary positive site activities is the hard-core law
on compatible residual sites with every activity multiplied by exp(-t). -/
theorem siteMaskPosterior_pinMoment (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (X : State G) (f : State G → ℝ) (t : ℝ) :
    mean (maskPosterior G (hardCore G z) X t) f =
      mean (hardCore G (siteMaskField G X (fun i => Real.exp (-t) * z i)))
        (completeObservable G X f) := by
  let u := siteMaskField G X (fun i => Real.exp (-t) * z i)
  have hpart : (∑ R, weight G u R * completeObservable G X (fun _ => 1) R) = partition G u := by
    unfold partition
    refine sum_congr rfl fun R _ => ?_
    by_cases hR : maskResidual G X R
    · simp [completeObservable, hR]
    · simp [u, completeObservable, hR, siteMaskField_weight]
  have hW := siteMaskWeight_pinMoment G z X (fun _ => 1) t
  simp only [mul_one] at hW
  rw [hpart] at hW
  rw [maskPosterior_mean, siteMaskWeight_pinMoment, hW]
  change ((weight G z X / partition G z) *
      ∑ R, weight G u R * completeObservable G X f R) /
        ((weight G z X / partition G z) * partition G u) = _
  have hp := partition_pos G z (fun i => (hz i).le)
  have hc : weight G z X / partition G z ≠ 0 :=
    (div_pos (prod_pos fun i _ => hz i) hp).ne'
  rw [mul_div_mul_left _ _ hc]
  unfold mean hardCore
  rw [sum_div]
  exact sum_congr rfl fun R _ => by ring

/-- The same posterior identification transports variance. -/
theorem siteMaskPosterior_pinVariance (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (X : State G) (f : State G → ℝ) (t : ℝ) :
    variance (maskPosterior G (hardCore G z) X t) f =
      variance (hardCore G (siteMaskField G X (fun i => Real.exp (-t) * z i)))
        (completeObservable G X f) := by
  let u := siteMaskField G X (fun i => Real.exp (-t) * z i)
  have hg := siteMaskPosterior_pinMoment G z hz X f t
  unfold variance
  rw [hg, siteMaskPosterior_pinMoment G z hz]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · simp [completeObservable, hR]
  · simp [u, hardCore, siteMaskField_weight, hR]

/-- Occupied-spin moments at sites still available after pinning. -/
theorem siteMaskPosterior_pinOccupiedMoment (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (X : State G) (f : State G → ℝ) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G (hardCore G z) X t) (fun Y => f Y * maskOccupied G i Y) =
      mean (hardCore G (siteMaskField G X (fun j => Real.exp (-t) * z j)))
        (fun R => completeObservable G X f R * maskOccupied G i R) := by
  rw [siteMaskPosterior_pinMoment G z hz]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · have he : i ∈ (maskComplete G X R hR).val ↔ i ∈ R.val := by
      change (i ∈ X.val ∪ R.val ↔ _)
      simp [hi.1]
    simp [completeObservable, hR, maskOccupied, he]
  · simp [hardCore, siteMaskField_weight, hR]

theorem siteMaskPosterior_pinOccupiedMass (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G (hardCore G z) X t) (maskOccupied G i) =
      mean (hardCore G (siteMaskField G X (fun j => Real.exp (-t) * z j)))
        (maskOccupied G i) := by
  have h := siteMaskPosterior_pinOccupiedMoment G z hz X (fun _ => 1) i hi t
  simp only [one_mul] at h
  rw [h]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · simp [completeObservable, hR]
  · simp [hardCore, siteMaskField_weight, hR]
end
end Transition.TreeField

