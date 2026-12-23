import Transition.Threshold
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

def logisticD (x : ℝ) := h x * (1 - h x)
def logisticDD (x : ℝ) := logisticD x * (1 - 2*h x)

theorem h_bounds (x : ℝ) : 0 < h x ∧ h x < 1 := by
  unfold h
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem logisticD_bounds (x : ℝ) : 0 < logisticD x ∧ logisticD x ≤ 1/4 := by
  obtain ⟨hx,hx'⟩ := h_bounds x
  unfold logisticD
  exact ⟨mul_pos hx (by linarith),by nlinarith [sq_nonneg (h x - 1/2)]⟩

theorem logisticDD_bound (x : ℝ) : |logisticDD x| ≤ 1/4 := by
  have h₁ := h_bounds x
  have h₂ := logisticD_bounds x
  rw [logisticDD,abs_mul,abs_of_pos h₂.1]
  exact (mul_le_of_le_one_right h₂.1.le (abs_le.mpr ⟨by linarith,by linarith⟩)).trans h₂.2

theorem logistic_hasDeriv (x : ℝ) : HasDerivAt h (logisticD x) x := by
  unfold logisticD h
  have hd := Real.hasDerivAt_exp x
  convert hd.div (hd.const_add 1) (by positivity : 1+exp x ≠ 0) using 1
  field_simp
  <;> ring

theorem logisticD_hasDeriv (x : ℝ) : HasDerivAt logisticD (logisticDD x) x := by
  have hd := logistic_hasDeriv x
  unfold logisticD
  convert hd.mul (hd.const_sub 1) using 1
  unfold logisticDD
  ring

def slopeX (s x b : ℝ) := -x⁻¹ - 1 + s * logisticD (b-x)
def slopeB (s x b : ℝ) := 1 - s * logisticD (b-x)

theorem slope_x_deriv (d : ℕ) (s b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => slope d s y b) (slopeX s x b) x := by
  have hi := hasDerivAt_id' x
  have h₁ := (((Real.hasDerivAt_log hx.ne').const_sub (L d)).add_const b).sub hi
  have h₂ := ((logistic_hasDeriv (b-x)).comp x (hi.const_sub b)).const_mul s
  convert h₁.sub h₂ using 1
  unfold slopeX
  ring

theorem slope_b_deriv (d : ℕ) (s x b : ℝ) :
    HasDerivAt (fun c => slope d s x c) (slopeB s x b) b := by
  have hi := hasDerivAt_id' b
  have h₁ := ((hi.const_add (L d - Real.log x)).sub_const x)
  have h₂ := ((logistic_hasDeriv (b-x)).comp b (hi.sub_const x)).const_mul s
  convert h₁.sub h₂ using 1
  unfold slopeB
  ring

theorem slope_xx_deriv (s b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => slopeX s y b) (1/x^2 - s*logisticDD (b-x)) x := by
  have hi := hasDerivAt_id' x
  have h₁ := ((hi.inv hx.ne').neg.sub_const 1)
  have h₂ := ((logisticD_hasDeriv (b-x)).comp x (hi.const_sub b)).const_mul s
  convert h₁.add h₂ using 1
  ring

theorem slope_bb_deriv (s x b : ℝ) :
    HasDerivAt (fun c => slopeB s x c) (-s*logisticDD (b-x)) b := by
  have h₁ := ((logisticD_hasDeriv (b-x)).comp b ((hasDerivAt_id' b).sub_const x)).const_mul s
  convert h₁.const_sub 1 using 1
  ring

end
end Transition
