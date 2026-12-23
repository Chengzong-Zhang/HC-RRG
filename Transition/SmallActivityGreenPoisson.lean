import Transition.SmallActivityLemma91
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

-- Reuse the finite Poisson argument in p8_hardcore/P8Hardcore/OneEdgePoincare.lean.
private theorem negativeGenerator_has_mean_zero (u : V → ℝ) (hu : ∀ i, 0 < u i)
    (g : State G → ℝ) : mean (hardCore G u) (negativeGenerator G u g) = 0 := by
  have h := generator_integration_by_parts G u hu (fun _ => 1) g
  simpa [birthBilinear, mean] using h

/-- Adding the value at the empty set as a constant kills the nullspace.
Solving the resulting linear system gives the finite Poisson equation. -/
theorem generator_poisson (u : V → ℝ) (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    ∃ g : State G → ℝ, ∀ X, negativeGenerator G u g X = f X - g (emptyState G) := by
  let L : (State G → ℝ) →ₗ[ℝ] (State G → ℝ) := {
    toFun := fun g X => negativeGenerator G u g X + g (emptyState G)
    map_add' := by
      intro g h
      funext X
      simp only [Pi.add_apply, negativeGenerator_rates G u hu]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    map_smul' := by
      intro a g
      funext X
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, negativeGenerator_rates G u hu]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring }
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    have he (X) : negativeGenerator G u g X = -g (emptyState G) :=
      eq_neg_of_add_eq_zero_left (congrFun hg X)
    have hz := negativeGenerator_has_mean_zero G u hu g
    rw [funext he] at hz
    simp only [mean, ← Finset.sum_mul, hardCore_sum G u (fun i => (hu i).le), one_mul, neg_eq_zero] at hz
    have hL : negativeGenerator G u g = 0 := by ext X; simp [he, hz]
    rw [negativeGenerator_kernel_constant G u hu g hL, hz]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective hi f
  exact ⟨g, fun X => eq_sub_of_add_eq (congrFun hg X)⟩


def solution (hu : ∀ i, 0 < u i) (f : State G → ℝ) :=
  Classical.choose (generator_poisson G u hu f)

theorem solution_eq (hu : ∀ i, 0 < u i) (f : State G → ℝ) (X : State G) :
    negativeGenerator G u (solution G u hu f) X = f X - mean (hardCore G u) f := by
  let h := solution G u hu f
  have hs : ∀ Y, negativeGenerator G u h Y = f Y - h (emptyState G) :=
    Classical.choose_spec (generator_poisson G u hu f)
  have he := negativeGenerator_has_mean_zero G u hu h
  simp only [mean,hs,mul_sub,sum_sub_distrib,← sum_mul,hardCore_sum G u (fun i => (hu i).le),
    one_mul,sub_eq_zero] at he
  rw [show mean (hardCore G u) f = h (emptyState G) from he]
  exact hs X
end
end Transition.Green
#print axioms Transition.Green.solution_eq