import Transition.RootSpec
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Transition
open Real MeasureTheory
noncomputable section

/-- The coefficient in §19 from integrating the width. -/
theorem width_integral (d : ℕ) (v a : ℝ) :
    (∫ x in (0:ℝ)..v, a * Real.sqrt (L d) * x ^ (0.5:ℝ)) =
      (a * 2/3) * height d v := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (show (-1:ℝ) < 0.5 by norm_num))]
  rw [show (0.5:ℝ)+1 = 1.5 by norm_num, Real.zero_rpow (by norm_num : (1.5:ℝ) ≠ 0)]
  unfold height
  ring

/-- Uniform finite-error transfer. The width estimates and identification of
the integral with the actual barrier are separate geometric obligations. -/
theorem width_transfer (d : ℕ) {v η : ℝ} (hv : 0 ≤ v) (W : ℝ → ℝ)
    (hw : IntervalIntegrable W volume 0 v)
    (h : ∀ x ∈ Set.Icc 0 v, (2-η) * Real.sqrt (L d) * x ^ (0.5:ℝ) ≤ W x ∧
      W x ≤ (2+η) * Real.sqrt (L d) * x ^ (0.5:ℝ)) :
    |(∫ x in (0:ℝ)..v, W x) - (4/3) * height d v| ≤ (η*2/3)*height d v := by
  have hi (a : ℝ) : IntervalIntegrable
      (fun x : ℝ => a * Real.sqrt (L d) * x ^ (0.5:ℝ)) volume 0 v := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num))
  have hlo := intervalIntegral.integral_mono_on hv (hi (2-η)) hw (fun x hx => (h x hx).1)
  have hhi := intervalIntegral.integral_mono_on hv hw (hi (2+η)) (fun x hx => (h x hx).2)
  rw [width_integral] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

end
end Transition
