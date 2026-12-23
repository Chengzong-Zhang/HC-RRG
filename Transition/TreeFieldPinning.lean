import Transition.TreeFieldPosterior

namespace Transition.TreeField

open Classical Finset P8Hardcore

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- A residual independent set occupies only the sites that remain free after
the occupied vertices of the mask have been pinned. -/
def maskResidual (X R : State G) : Prop := ∀ i ∈ R.val, Available G X i

def residualState (X Y : State G) : State G :=
  ⟨Y.val \ X.val, Y.property.mono (fun _ hi => mem_sdiff.mp hi |>.1)⟩

theorem residualState_allowed {X Y : State G} (h : X.val ⊆ Y.val) :
    maskResidual G X (residualState G X Y) := by
  intro i hi
  obtain ⟨hiY, hiX⟩ := mem_sdiff.mp hi
  exact ⟨hiX, Y.property.mono (insert_subset hiY h)⟩

def maskComplete (X R : State G) (hR : maskResidual G X R) : State G := by
  refine ⟨X.val ∪ R.val, ?_⟩
  rw [SimpleGraph.isIndepSet_iff]
  intro a ha b hb hab
  obtain ha | ha := mem_union.mp ha <;> obtain hb | hb := mem_union.mp hb
  · exact ((SimpleGraph.isIndepSet_iff G).mp X.property) ha hb hab
  · exact ((SimpleGraph.isIndepSet_iff G).mp (hR b hb).2) (mem_insert_of_mem ha) (mem_insert_self _ _) hab
  · exact ((SimpleGraph.isIndepSet_iff G).mp (hR a ha).2) (mem_insert_self _ _) (mem_insert_of_mem hb) hab
  · exact ((SimpleGraph.isIndepSet_iff G).mp R.property) ha hb hab

theorem maskComplete_supset (X R : State G) (hR : maskResidual G X R) :
    X.val ⊆ (maskComplete G X R hR).val := subset_union_left

theorem maskComplete_residual {X Y : State G} (h : X.val ⊆ Y.val) :
    maskComplete G X (residualState G X Y) (residualState_allowed G h) = Y := by
  apply Subtype.ext
  change X.val ∪ (Y.val \ X.val) = Y.val
  ext i
  simp only [mem_union, mem_sdiff]
  by_cases hi : i ∈ X.val
  · simp [hi, h hi]
  · simp [hi]

theorem residual_maskComplete (X R : State G) (hR : maskResidual G X R) :
    residualState G X (maskComplete G X R hR) = R := by
  apply Subtype.ext
  change (X.val ∪ R.val) \ X.val = R.val
  ext i
  simp only [mem_union, mem_sdiff]
  by_cases hi : i ∈ R.val
  · simp [hi, (hR i hi).1]
  · simp [hi]

def maskField (X : State G) (z : ℝ) (i : V) : ℝ := if Available G X i then z else 0

def completeObservable (X : State G) (f : State G → ℝ) (R : State G) : ℝ :=
  if hR : maskResidual G X R then f (maskComplete G X R hR) else 0

theorem maskField_weight (X R : State G) (z : ℝ) :
    weight G (maskField G X z) R = if maskResidual G X R then z ^ R.val.card else 0 := by
  by_cases h : maskResidual G X R
  · simp only [h, if_true, weight]
    rw [← prod_const]
    exact prod_congr rfl fun i hi => if_pos (h i hi)
  · rw [if_neg h]
    unfold maskResidual at h
    push_neg at h
    obtain ⟨i, hi, hni⟩ := h
    unfold weight
    exact prod_eq_zero hi (if_neg hni)

variable [Fintype V]

/-- Equality of the raw posterior sum with the partition-function moment
on the graph with unavailable residual sites assigned zero activity. -/
theorem maskWeight_pinMoment (z : ℝ) (X : State G) (f : State G → ℝ) (t : ℝ) :
    maskWeight G (fun Y => hardCore G (fun _ => z) Y * f Y) X t =
      (z ^ X.val.card / partition G (fun _ => z)) *
        ∑ R, weight G (maskField G X (Real.exp (-t) * z)) R * completeObservable G X f R := by
  unfold maskWeight
  rw [← sum_filter]
  have hr (R : State G) : weight G (maskField G X (Real.exp (-t) * z)) R *
      completeObservable G X f R = if maskResidual G X R then
        (Real.exp (-t) * z) ^ R.val.card * completeObservable G X f R else 0 := by
    rw [maskField_weight]
    split <;> simp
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
    simp only [hardCore, weight, prod_const, completeObservable, dif_pos hR,
      maskComplete_residual G hXY, hc, mul_pow]
    rw [← Real.exp_nat_mul, show ((Y.val.card - X.val.card : ℕ) : ℝ) * -t =
      -((Y.val.card - X.val.card : ℕ) : ℝ) * t by ring]
    have hsum : X.val.card + (Y.val.card - X.val.card) = Y.val.card :=
      Nat.add_sub_of_le (card_le_card hXY)
    have hz : z ^ Y.val.card = z ^ X.val.card * z ^ (Y.val.card - X.val.card) := by
      rw [← pow_add, hsum]
    rw [hz]
    ring

theorem maskPosterior_pinMoment {z : ℝ} (hz : 0 < z)
    (X : State G) (f : State G → ℝ) (t : ℝ) :
    mean (maskPosterior G (hardCore G (fun _ => z)) X t) f =
      mean (hardCore G (maskField G X (Real.exp (-t) * z))) (completeObservable G X f) := by
  let u := maskField G X (Real.exp (-t) * z)
  have hpart : (∑ R, weight G u R * completeObservable G X (fun _ => 1) R) = partition G u := by
    unfold partition
    refine sum_congr rfl fun R _ => ?_
    by_cases hR : maskResidual G X R
    · simp [completeObservable, hR]
    · simp [u, completeObservable, hR, maskField_weight]
  have hW := maskWeight_pinMoment G z X (fun _ => 1) t
  simp only [mul_one] at hW
  rw [hpart] at hW
  rw [maskPosterior_mean, maskWeight_pinMoment, hW]
  change ((z ^ X.val.card / partition G (fun _ => z)) *
      ∑ R, weight G u R * completeObservable G X f R) /
        ((z ^ X.val.card / partition G (fun _ => z)) * partition G u) = _
  have hp := partition_pos G (fun _ => z) (fun _ => hz.le)
  have hc : z ^ X.val.card / partition G (fun _ => z) ≠ 0 := (div_pos (pow_pos hz _) hp).ne'
  rw [mul_div_mul_left _ _ hc]
  unfold mean hardCore
  rw [sum_div]
  exact sum_congr rfl fun R _ => by ring

omit [Fintype V] in
private theorem residual_allowed_insert {X R : State G} (hR : maskResidual G X R)
    {i : V} (hiX : Available G X i) (hiR : Available G R i) :
    maskResidual G X (insertState G R i hiR) := by
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact hiX
  · exact hR j hj

omit [Fintype V] in
private theorem available_mono_rev {X Y : State G} (h : X.val ⊆ Y.val) {i : V}
    (hi : Available G Y i) : Available G X i := by
  refine ⟨fun hiX => hi.1 (h hiX), hi.2.mono ?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (h hj)

omit [Fintype V] in
theorem maskComplete_available {X R : State G} (hR : maskResidual G X R) {i : V} :
    Available G (maskComplete G X R hR) i ↔ Available G X i ∧ Available G R i := by
  constructor
  · intro hi
    exact ⟨available_mono_rev G subset_union_left hi, available_mono_rev G subset_union_right hi⟩
  · rintro ⟨hiX, hiR⟩
    have hnew := (maskComplete G X (insertState G R i hiR) (residual_allowed_insert G hR hiX hiR)).property
    refine ⟨?_, ?_⟩
    · intro hi
      exact (mem_union.mp hi).elim hiX.1 hiR.1
    · change G.IsIndepSet (↑(X.val ∪ insert i R.val) : Set V) at hnew
      change G.IsIndepSet (↑(insert i (X.val ∪ R.val)) : Set V)
      rw [← union_insert]
      exact hnew

omit [Fintype V] in
theorem maskComplete_insert {X R : State G} (hR : maskResidual G X R) {i : V}
    (hiX : Available G X i) (hiR : Available G R i) :
    maskComplete G X (insertState G R i hiR) (residual_allowed_insert G hR hiX hiR) =
      insertState G (maskComplete G X R hR) i ((maskComplete_available G hR).mpr ⟨hiX, hiR⟩) := by
  apply Subtype.ext
  exact union_insert _ _ _

theorem maskPosterior_pinVariance {z : ℝ} (hz : 0 < z)
    (X : State G) (f : State G → ℝ) (t : ℝ) :
    variance (maskPosterior G (hardCore G (fun _ => z)) X t) f =
      variance (hardCore G (maskField G X (Real.exp (-t) * z))) (completeObservable G X f) := by
  let u := maskField G X (Real.exp (-t) * z)
  have hg := maskPosterior_pinMoment G hz X f t
  unfold variance
  rw [hg, maskPosterior_pinMoment G hz]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · simp [completeObservable, hR]
  · simp [u, hardCore, maskField_weight, hR]

theorem maskPosterior_pinOccupiedMoment {z : ℝ} (hz : 0 < z)
    (X : State G) (f : State G → ℝ) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G (hardCore G (fun _ => z)) X t) (fun Y => f Y * maskOccupied G i Y) =
      mean (hardCore G (maskField G X (Real.exp (-t) * z)))
        (fun R => completeObservable G X f R * maskOccupied G i R) := by
  rw [maskPosterior_pinMoment G hz]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · have he : i ∈ (maskComplete G X R hR).val ↔ i ∈ R.val := by
      change (i ∈ X.val ∪ R.val ↔ _)
      simp [hi.1]
    simp [completeObservable, hR, maskOccupied, he]
  · simp [hardCore, maskField_weight, hR]

theorem maskPosterior_pinOccupiedMass {z : ℝ} (hz : 0 < z)
    (X : State G) (i : V) (hi : Available G X i) (t : ℝ) :
    mean (maskPosterior G (hardCore G (fun _ => z)) X t) (maskOccupied G i) =
      mean (hardCore G (maskField G X (Real.exp (-t) * z))) (maskOccupied G i) := by
  have h := maskPosterior_pinOccupiedMoment G hz X (fun _ => 1) i hi t
  simp only [one_mul] at h
  rw [h]
  unfold mean
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · simp [completeObservable, hR]
  · simp [hardCore, maskField_weight, hR]

/-- Birth-energy density with the graph and base activity fixed. -/
def birthDensity (z : ℝ) (f : State G → ℝ) (Y : State G) : ℝ :=
  ∑ i, if hi : Available G Y i then z * (f (insertState G Y i hi) - f Y)^2 else 0

private theorem maskBirth_density {z : ℝ} (X R : State G) (hR : maskResidual G X R)
    (f : State G → ℝ) (t : ℝ) :
    (∑ i, if hi : Available G R i then maskField G X (Real.exp (-t) * z) i *
      (completeObservable G X f (insertState G R i hi) - completeObservable G X f R)^2 else 0) =
      Real.exp (-t) * birthDensity G z f (maskComplete G X R hR) := by
  rw [birthDensity, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hiX : Available G X i <;> by_cases hiR : Available G R i
  · have hFull := (maskComplete_available G hR).mpr ⟨hiX, hiR⟩
    rw [dif_pos hiR, dif_pos hFull]
    simp only [maskField, if_pos hiX, completeObservable, dif_pos hR,
      dif_pos (residual_allowed_insert G hR hiX hiR), maskComplete_insert G hR hiX hiR]
    ring
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiR ((maskComplete_available G hR).mp hi).2
    simp [hiR, hFull]
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiX ((maskComplete_available G hR).mp hi).1
    simp [hiR, hFull, hiX, maskField]
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiX ((maskComplete_available G hR).mp hi).1
    simp [hiR, hFull]

theorem maskPosterior_pinBirthEnergy {z : ℝ} (hz : 0 < z) (X : State G)
    (f : State G → ℝ) (t : ℝ) :
    birthEnergy G (maskField G X (Real.exp (-t) * z)) (completeObservable G X f) =
      Real.exp (-t) * mean (maskPosterior G (hardCore G (fun _ => z)) X t) (birthDensity G z f) := by
  rw [maskPosterior_pinMoment G hz, mean, mul_sum, birthEnergy]
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · rw [maskBirth_density G X R hR f t]
    simp only [completeObservable, dif_pos hR]
    ring
  · simp [hardCore, maskField_weight, hR]

/-- Averaging the pinned and attenuated posterior Dirichlet form recovers
the original birth energy multiplied by the attenuation. -/
theorem average_pinBirthEnergy {z : ℝ} (hz : 0 < z) (f : State G → ℝ) (t : ℝ) :
    (∑ X, maskReveal G X t * maskWeight G (hardCore G (fun _ => z)) X t *
      birthEnergy G (maskField G X (Real.exp (-t) * z)) (completeObservable G X f)) =
      Real.exp (-t) * birthEnergy G (fun _ => z) f := by
  have he (X : State G) : maskReveal G X t * maskWeight G (hardCore G (fun _ => z)) X t *
      birthEnergy G (maskField G X (Real.exp (-t) * z)) (completeObservable G X f) =
      Real.exp (-t) * (maskReveal G X t * maskWeight G (hardCore G (fun _ => z)) X t *
        mean (maskPosterior G (hardCore G (fun _ => z)) X t) (birthDensity G z f)) := by
    rw [maskPosterior_pinBirthEnergy G hz]
    ring
  simp only [he, ← mul_sum, expectedMaskMean_conserved G _ _ (hardCore_pos G _ (fun _ => hz))]
  rfl

end

end Transition.TreeField

#print axioms Transition.TreeField.maskWeight_pinMoment
#print axioms Transition.TreeField.maskPosterior_pinMoment
#print axioms Transition.TreeField.maskComplete_available
#print axioms Transition.TreeField.maskPosterior_pinVariance
#print axioms Transition.TreeField.maskPosterior_pinOccupiedMoment
#print axioms Transition.TreeField.average_pinBirthEnergy
