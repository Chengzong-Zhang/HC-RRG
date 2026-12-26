import HC_RRGForestSiteMoments

namespace Transition.TreeField
open Classical Finset P8Hardcore
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def siteBirthDensity (z : V → ℝ) (f : State G → ℝ) (Y : State G) : ℝ :=
  ∑ i, if hi : Available G Y i then z i * (f (insertState G Y i hi) - f Y)^2 else 0

theorem siteMaskBirth_density (z : V → ℝ) (X R : State G) (hR : maskResidual G X R)
    (f : State G → ℝ) (t : ℝ) :
    (∑ i, if hi : Available G R i then siteMaskField G X (fun j => Real.exp (-t) * z j) i *
      (completeObservable G X f (insertState G R i hi) - completeObservable G X f R)^2 else 0) =
      Real.exp (-t) * siteBirthDensity G z f (maskComplete G X R hR) := by
  rw [siteBirthDensity, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hiX : Available G X i <;> by_cases hiR : Available G R i
  · have hFull := (maskComplete_available G hR).mpr ⟨hiX, hiR⟩
    have hnew : maskResidual G X (insertState G R i hiR) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hiX
      · exact hR j hj
    have he : maskComplete G X (insertState G R i hiR) hnew =
        insertState G (maskComplete G X R hR) i hFull := by
      apply Subtype.ext
      exact union_insert _ _ _
    rw [dif_pos hiR, dif_pos hFull]
    simp only [siteMaskField, if_pos hiX, completeObservable, dif_pos hR, dif_pos hnew, he]
    ring
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiR ((maskComplete_available G hR).mp hi).2
    simp [hiR, hFull]
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiX ((maskComplete_available G hR).mp hi).1
    simp [hiR, hFull, hiX, siteMaskField]
  · have hFull : ¬ Available G (maskComplete G X R hR) i := fun hi =>
      hiX ((maskComplete_available G hR).mp hi).1
    simp [hiR, hFull]

theorem siteMaskPosterior_pinBirthEnergy (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (X : State G) (f : State G → ℝ) (t : ℝ) :
    birthEnergy G (siteMaskField G X (fun i => Real.exp (-t) * z i)) (completeObservable G X f) =
      Real.exp (-t) * mean (maskPosterior G (hardCore G z) X t) (siteBirthDensity G z f) := by
  rw [siteMaskPosterior_pinMoment G z hz, mean, mul_sum, birthEnergy]
  refine sum_congr rfl fun R _ => ?_
  by_cases hR : maskResidual G X R
  · rw [siteMaskBirth_density G z X R hR f t]
    simp only [completeObservable, dif_pos hR]
    ring
  · simp [hardCore, siteMaskField_weight, hR]

theorem siteAverage_pinBirthEnergy (z : V → ℝ) (hz : ∀ i, 0 < z i)
    (f : State G → ℝ) (t : ℝ) :
    (∑ X, maskReveal G X t * maskWeight G (hardCore G z) X t *
      birthEnergy G (siteMaskField G X (fun i => Real.exp (-t) * z i)) (completeObservable G X f)) =
      Real.exp (-t) * birthEnergy G z f := by
  have he (X : State G) : maskReveal G X t * maskWeight G (hardCore G z) X t *
      birthEnergy G (siteMaskField G X (fun i => Real.exp (-t) * z i)) (completeObservable G X f) =
      Real.exp (-t) * (maskReveal G X t * maskWeight G (hardCore G z) X t *
        mean (maskPosterior G (hardCore G z) X t) (siteBirthDensity G z f)) := by
    rw [siteMaskPosterior_pinBirthEnergy G z hz]
    ring
  simp only [he, ← mul_sum, expectedMaskMean_conserved G _ _ (hardCore_pos G _ hz)]
  rfl

end
end Transition.TreeField
