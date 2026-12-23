import Transition.SmallActivityBands
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

theorem band_kinetic (hu : ∀ i, 0 < u i) (i j : Fin n) (X : State G) :
    (∑ k ∈ active G u g W, u i * u j * (birthGradient G (band G u g W k i) j X)^2) ≤
      (1+penalty W) * (u i * u j * (birthGradient G (g i) j X)^2) := by
  by_cases hj : Available G X j
  · let Y := insertState G X j hj
    have h := mul_le_mul_of_nonneg_left (kinetic_bound (active_contains G u g W i Y)
      (active_contains G u g W i X)) (hu j).le
    simp only [← band_weighted] at h
    simp only [weightedField,← mul_sub,mul_pow,sq_sqrt (hu i).le,← mul_sum] at h
    simp only [birthGradient,dif_pos hj,← mul_sum]
    convert h using 1 <;> unfold Y <;> ring
  simp [birthGradient,hj]

theorem band_polar (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (i j : Fin n) (X : State G) :
    (∑ k ∈ active G u g W, polar G u (band G u g W k) (band G u g W k) X i j) ≤
      polar G u g g X i j + penalty W * diffTerm G u g i j X +
        (1.05 * penalty W) * (if G.Adj i j then u i * (g i X)^2 + u j * (g j X)^2 else 0) := by
  by_cases he : i = j
  · subst j
    simp only [polar,if_pos rfl,if_true,diffTerm,ne_eq,not_true_eq_false,false_and,if_false,
      SimpleGraph.irrefl,← sq,← mul_sum,band_sq,mul_zero,add_zero,le_refl]
  by_cases ha : G.Adj i j
  · simp only [polar,if_neg he,if_pos ha,diffTerm,ha,not_true_eq_false,and_false,if_false,
      mul_zero,add_zero]
    exact band_adj G u g W hu hu' i j X
  simp only [polar,if_neg he,if_neg ha,diffTerm,if_pos (show i ≠ j ∧ ¬ G.Adj i j from ⟨he,ha⟩),
    mul_zero,add_zero,← sq]
  exact (band_kinetic G u g W hu i j X).trans_eq (by ring)
end
end Transition.Amp
#print axioms Transition.Amp.band_polar
