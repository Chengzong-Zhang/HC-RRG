import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Transition.TreeField

open scoped BigOperators

noncomputable section

/-- Derivative of the explained second moment in an occupied-site revealing
process. `A` is the reveal weight, `W` the posterior normalization and `B`
the posterior first moment before normalization. The incoming equation is for
the reveal weight. The two outgoing equations encode the unrevealed field. -/
theorem explainedSecondMoment_hasDerivAt {M : Type*} [Fintype M]
    (edge : M → M → ℝ) (A W B : M → ℝ → ℝ) {t rate : ℝ}
    (hW₀ : ∀ i, W i t ≠ 0)
    (hA : ∀ i, HasDerivAt (A i) (rate * ∑ j, edge j i * A j t) t)
    (hW : ∀ i, HasDerivAt (W i) (-rate * ∑ j, edge i j * W j t) t)
    (hB : ∀ i, HasDerivAt (B i) (-rate * ∑ j, edge i j * B j t) t) :
    HasDerivAt (fun s => ∑ i, A i s * W i s * (B i s / W i s)^2)
      (∑ i, ∑ j, rate * edge i j * A i t * W j t *
        (B j t / W j t - B i t / W i t)^2) t := by
  let g (i : M) := B i t / W i t
  let dA (i : M) := rate * ∑ j, edge j i * A j t
  let dW (i : M) := -rate * ∑ j, edge i j * W j t
  let dB (i : M) := -rate * ∑ j, edge i j * B j t
  have hg (i : M) : B i t = W i t * g i := by
    unfold g
    field_simp [hW₀ i]
  have hdiff (i : M) : HasDerivAt (fun s => A i s * W i s * (B i s / W i s)^2)
      (dA i * W i t * (g i)^2 + A i t * (2 * g i * dB i - dW i * (g i)^2)) t := by
    have hq := (hB i).div (hW i) (hW₀ i)
    have hh := ((hA i).mul (hW i)).mul (hq.pow 2)
    convert hh using 1
    change dA i * W i t * (g i)^2 + A i t * (2 * g i * dB i - dW i * (g i)^2) =
      (dA i * W i t + A i t * dW i) * (g i)^2 + A i t * W i t *
        (2 * (g i)^1 * ((dB i * W i t - B i t * dW i) / (W i t)^2))
    unfold g
    field_simp [hW₀ i]
    ring
  have hin : (∑ i, dA i * W i t * (g i)^2) =
      ∑ i, ∑ j, rate * edge i j * A i t * W j t * (g j)^2 := by
    simp only [dA, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hout : (∑ i, A i t * (2 * g i * dB i - dW i * (g i)^2)) =
      ∑ i, ∑ j, rate * edge i j * A i t * W j t * ((g i)^2 - 2 * g i * g j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dB, dW, mul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg j]
    ring
  have hd : HasDerivAt (fun s => ∑ i, A i s * W i s * (B i s / W i s)^2)
      (∑ i, (dA i * W i t * (g i)^2 + A i t * (2 * g i * dB i - dW i * (g i)^2))) t :=
    HasDerivAt.sum fun i _ => hdiff i
  rw [Finset.sum_add_distrib, hin, hout, ← Finset.sum_add_distrib] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change rate * edge i j * A i t * W j t * (g j - g i)^2 = _
  ring

/-- Integrating the relative variance-loss bound up to the attenuation time. -/
theorem variance_retention (R D : ℝ → ℝ) {C T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt R (D t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, -C * R t ≤ D t) :
    Real.exp (-(C * T)) * R 0 ≤ R T := by
  let Z (t : ℝ) := Real.exp (C * t) * R t
  have hZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt Z (Real.exp (C * t) * (C * R t + D t)) t := by
    have h := (((hasDerivAt_id t).const_mul C).exp).mul (hd t ht)
    convert h using 1
    simp only [id_eq, mul_one]
    ring
  have hm : MonotoneOn Z (Set.Icc (0 : ℝ) T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hZ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hZ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hZ t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith only [hbound t ht'])
  have h := hm ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  unfold Z at h
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)

end

end Transition.TreeField

#print axioms Transition.TreeField.explainedSecondMoment_hasDerivAt
#print axioms Transition.TreeField.variance_retention
