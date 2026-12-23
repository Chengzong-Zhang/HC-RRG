import Transition.SmallActivityMarginal
import Transition.SmallActivityVariance

namespace Transition.Local
open Classical P8Hardcore Finset
noncomputable section
set_option maxHeartbeats 850000

variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
    (i j : V) {S : Finset V}

def leafAverage (f : State G → ℝ) (X : State G) : ℝ :=
  if h : Available G X i then (f X+u i*f (insertState G X i h))/(1+u i) else f X

def siteVariance (f : State G → ℝ) (X : State G) : ℝ :=
  if h : Available G X i then u i/(1+u i)*(f (insertState G X i h)-f X)^2 else 0

private def leafResidual (f : State G → ℝ) (X : State G) : ℝ :=
  siteVariance G u i f X/(1+u i)

theorem leaf_expected_value (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f : State G → ℝ) :
    mean (hardCore G u) f = mean (hardCore G (prune u i j)) (leafAverage G u i f) := by
  apply leaf_mean G u i j hl hu hs
  · intro X _ h
    rw [leafAverage,dif_pos h,mul_div_cancel₀ _ (by linarith [hu i] : 1+u i ≠ 0)]
  · intro X hx hi hj
    rw [leafAverage,dif_neg (mt (leaf_available G i j hl X hi hx).mp (not_not.mpr hj))]

private theorem leafResidual_mean (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f : State G → ℝ) :
    mean (hardCore G u) (siteVariance G u i f) =
      mean (hardCore G (prune u i j)) (leafResidual G u i f) := by
  have hd : (1+u i) ≠ 0 := by linarith [hu i]
  apply leaf_mean G u i j hl hu hs
  · intro X _ h
    have hna : ¬ Available G (insertState G X i h) i := fun ha => ha.1 (mem_insert_self _ _)
    simp only [leafResidual,mul_div_cancel₀ _ hd,siteVariance,dif_neg hna,mul_zero,add_zero]
  · intro X hx hi hj
    have hna := mt (leaf_available G i j hl X hi hx).mp (not_not.mpr hj)
    simp only [leafResidual,siteVariance,dif_neg hna,zero_div]

/-- True leaf decomposition of the variance of an arbitrary function.
The residual is the conditional variance of the removed coordinate. -/
theorem leaf_variance_decomposition (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f : State G → ℝ) :
    variance (hardCore G u) f =
      variance (hardCore G (prune u i j)) (leafAverage G u i f) +
        mean (hardCore G u) (siteVariance G u i f) := by
  let g := leafAverage G u i f
  let c := mean (hardCore G (prune u i j)) g
  let v := prune u i j
  have hmean : mean (hardCore G u) f = c := leaf_expected_value G u i j hl hu hs f
  have hd : (1+u i) ≠ 0 := by linarith [hu i]
  have hcv : mean (hardCore G u) (fun X => (f X-c)^2) =
      mean (hardCore G v) (fun X => (g X-c)^2+leafResidual G u i f X) := by
    apply leaf_mean G u i j hl hu hs
    · intro X _ h
      simp only [g,leafAverage,dif_pos h,leafResidual,siteVariance]
      field_simp [hd] <;> ring
    · intro X hx hi hj
      have hna := mt (leaf_available G i j hl X hi hx).mp (not_not.mpr hj)
      simp only [g,leafAverage,dif_neg hna,leafResidual,siteVariance,zero_div,add_zero]
  change variance (hardCore G u) f = variance (hardCore G v) g + _
  unfold variance
  rw [hmean,hcv,leafResidual_mean G u i j hl hu hs]
  exact (sum_congr rfl fun X _ => mul_add _ _ _).trans sum_add_distrib

end
end Transition.Local

#print axioms Transition.Local.leaf_variance_decomposition
