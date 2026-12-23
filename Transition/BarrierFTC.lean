import Transition.BarrierDerivative
import Transition.Envelope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology NNReal

theorem shifted_integral_derivative {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, f (x+t)) (f b - f a) 0 := by
  let G := fun x => ∫ y in (0:ℝ)..x, f y
  have he : (fun t => ∫ x in a..b, f (x+t)) = fun t => G (b+t) - G (a+t) := by
    funext t
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hd (x : ℝ) : HasDerivAt (fun t => G (x+t)) (f x) 0 := by
    have hh : HasDerivAt G (f x) (x+0) := by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa only [mul_one,Function.comp_def] using hh.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  rw [he]
  exact (hd b).sub (hd a)

/-- Fundamental theorem for Lipschitz functions via differentiation of
the translated integral, allowing a null set of exceptional parameters. -/
theorem lipschitz_ftc {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) {a b : ℝ}
    (hab : a ≤ b) : IntervalIntegrable (deriv f) volume a b ∧
    (∫ x in a..b, deriv f x) = f b - f a := by
  let μ := volume.restrict (Ioc a b)
  let F := fun t x : ℝ => f (x+t)
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hi : Integrable (F 0) μ := by
    have h : F 0 = f := by ext; simp [F]
    rw [h]
    exact (hf.continuous.intervalIntegrable _ _).1
  have hl (x : ℝ) : LipschitzWith (Real.nnabs (K:ℝ)) (fun t => F t x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [Real.coe_nnabs,abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold F
    simpa only [dist_add_left] using hf.dist_le_mul (x+y) (x+z)
  have hc : Integrable (fun _ => (K:ℝ)) μ :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hd : ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (deriv f x) 0 := by
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt_real] with x hx
    have hh : HasDerivAt f (deriv f x) (x+0) := by rw [add_zero]; exact hx.hasDerivAt
    simpa only [mul_one,Function.comp_def] using hh.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  have ht := hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall hm) hi (measurable_deriv f).aestronglyMeasurable
    (Eventually.of_forall fun x => (hl x).lipschitzOnWith) hc hd
  have hs := shifted_integral_derivative hf.continuous a b
  simp_rw [intervalIntegral.integral_of_le hab] at hs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,intervalIntegral.integral_of_le hab]
  exact ⟨ht.1,ht.2.unique hs⟩

end
end Transition
