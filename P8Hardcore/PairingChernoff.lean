import P8Hardcore.PairingPrescription
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace P8Hardcore

noncomputable section
open Classical

/-- Integrating the MGF differential inequality on the positive
half-line, using its integrating factor. -/
theorem mgf_le_exp_of_derivative (F F' : ℝ → ℝ) (v s : ℝ) (hs : 0 ≤ s) (h0 : F 0 = 1)
    (hF : ∀ a, HasDerivAt F (F' a) a)
    (hbound : ∀ a ∈ Set.Icc 0 s, F' a ≤ 2 * v * a * F a) :
    F s ≤ Real.exp (v * s^2) := by
  let E (a : ℝ) := Real.exp (-(v * a^2))
  let Z (a : ℝ) := E a * F a
  have hZ (a : ℝ) : HasDerivAt Z (E a * (F' a - 2 * v * a * F a)) a := by
    have hE := ((((hasDerivAt_id a).pow 2).const_mul v).neg).exp
    convert hE.mul (hF a) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hD : Differentiable ℝ Z := fun a => (hZ a).differentiableAt
  have hA : AntitoneOn Z (Set.Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hD.continuous.continuousOn hD.differentiableOn
    intro a ha
    rw [(hZ a).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr
      (hbound a (interior_subset ha)))
  have h := hA (Set.mem_Icc.mpr ⟨le_rfl, hs⟩) (Set.mem_Icc.mpr ⟨hs, le_rfl⟩) hs
  have hZ0 : Z 0 = 1 := by simp [Z, E, h0]
  rw [hZ0] at h
  have hp := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (v * s^2))
  simpa only [Z, E, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] using hp

section FiniteLaw

variable {A : Type*} [Fintype A]

def finiteMGF (μ Y : A → ℝ) (a : ℝ) : ℝ := ∑ x, μ x * Real.exp (a * Y x)

theorem finiteMGF_derivative (μ Y : A → ℝ) (a : ℝ) :
    HasDerivAt (finiteMGF μ Y) (∑ x, μ x * (Y x * Real.exp (a * Y x))) a := by
  apply HasDerivAt.sum
  intro x _
  have h := (((hasDerivAt_id a).mul_const (Y x)).exp).const_mul (μ x)
  convert h using 1
  simp only [id_eq]
  ring

/-- Exponential Markov inequality for the upper tail of a finite law. -/
theorem finiteMGF_tail (μ Y : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (a z : ℝ) (ha : 0 ≤ a) :
    (∑ x, if z < Y x then μ x else 0) ≤ Real.exp (-(a * z)) * finiteMGF μ Y a := by
  rw [finiteMGF, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hx
  · rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (hμ x) (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hx.le ha]))
  · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hμ x) (Real.exp_nonneg _))

/-- A cutoff on the allowable tilt still yields a Bernstein denominator.
The same statement applies to the lower tail after replacing Y by -Y. -/
theorem finite_bernstein_from_mgf (μ Y : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (b v z : ℝ) (hb : 0 < b) (hv : 0 ≤ v) (hz : 0 < z)
    (hmgf : ∀ a ∈ Set.Icc 0 (1 / b), finiteMGF μ Y a ≤ Real.exp (v * a^2)) :
    (∑ x, if z < Y x then μ x else 0) ≤ Real.exp (-(z^2 / (4 * (v + b * z)))) := by
  let D := v + b * z
  let a := z / (2 * D)
  have hD : 0 < D := add_pos_of_nonneg_of_pos hv (mul_pos hb hz)
  have ha : 0 ≤ a := div_nonneg hz.le (by positivity)
  have ha₁ : a ≤ 1 / b := by
    apply (div_le_div_iff₀ (show 0 < 2 * D by positivity) hb).mpr
    dsimp only [D]
    linarith only [hv, mul_pos hb hz]
  refine (finiteMGF_tail μ Y hμ a z ha).trans
    ((mul_le_mul_of_nonneg_left (hmgf a ⟨ha, ha₁⟩) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : v * a ≤ z / 2 := by
    unfold a
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity : 0 < 2 * D) (by norm_num : (0 : ℝ) < 2)).mpr
      (by dsimp only [D]; nlinarith only [mul_nonneg (mul_nonneg hb.le hz.le) hz.le])
  have he : -(a * z) + v * a^2 ≤ -(a * z) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hs ha]
  refine he.trans_eq ?_
  unfold a
  field_simp [hD.ne']
  ring

end FiniteLaw

end
end P8Hardcore
