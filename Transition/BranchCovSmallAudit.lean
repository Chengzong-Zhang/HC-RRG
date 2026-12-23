import Transition.SmallActivityGreenTensor
namespace Transition.Green
open P8Hardcore Finset Real Local Classical
noncomputable section
set_option maxHeartbeats 900000

/-- Equation et:covsmall. The test sets may be arbitrary finite sets.
A distance is at least k if every joining walk has length at least k,
so disconnected pairs belong to every tail. -/
def EqCovSmall : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
  ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Pseudoforest G → DegreeLE G d →
  ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
  ∀ (W : Type) (A : SimpleGraph W) (e : V → W),
    (∀ i j, G.Adj i j → A.Adj (e i) (e j)) →
    ∃ M : V → V → ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ i j, M i j = M j i) ∧
      (∀ (S T : Finset V) (f g : State G → ℝ), Observable G S f → Observable G T g →
        |mean (hardCore G u) (fun X => f X*g X) -
          mean (hardCore G u) f * mean (hardCore G u) g| ≤ C * ∑ i ∈ S, ∑ j ∈ T, M i j) ∧
      (∀ k : ℕ, ∀ x : V → ℝ,
        (∑ i, (∑ j, (if ∀ p : A.Walk (e i) (e j), k ≤ p.length then M i j else 0)*x j)^2)
          ≤ (C*θ^k)^2 * ∑ i, x i^2)

theorem eq_covsmall_proved : EqCovSmall := by
  intro d hd a ha ha'
  obtain ⟨K,θ,hK,hθ,hθ',h⟩ := uniform_pseudo hd ha ha'
  refine ⟨max 4 K,θ,lt_of_lt_of_le hK (le_max_right _ _),hθ,hθ',?_⟩
  intro V _ G hp hdeg u hu W A e he
  obtain ⟨M,⟨hM,hs,ht⟩,hb⟩ := h V G hp hdeg u hu W A e he
  refine ⟨M,hM,hs,?_,?_⟩
  · intro S T f g hf hg
    exact (obs_cov G u hf hg hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => hM i j))
  intro k x
  have ht' := ht k x
  unfold tail Far at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right 4 K)
      (pow_nonneg hθ.le k)) 2) (sum_nonneg fun i _ => sq_nonneg _))

end
end Transition.Green
#print axioms Transition.Green.eq_covsmall_proved
