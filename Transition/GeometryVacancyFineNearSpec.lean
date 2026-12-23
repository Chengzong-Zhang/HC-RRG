import Transition.GeometryVacancyFieldSpecs

namespace Transition
noncomputable section
open Real Finset Classical Filter MeasureTheory Band
open scoped Topology

/-- R2 Theorem 7.1. The witness M in both conclusions is literally the same
real number. The scale and turning point are determined on the same range
of degrees as the graph event and do not depend on the empirical sequence. -/
def Theorem71Semantic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ d ≥ D, 0 < d ∧
  (∃! s, Scale d s) ∧ (∀ s, Scale d s → ∃! b₁, Turn d s b₁) ∧
  ∃ E : ∀ n, SimpleGraph (Fin n) → Prop,
  (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
    let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧ 1-ε ≤ ((univ.filter (fun H : Ω => E m H.val)).card:ℝ)/Fintype.card Ω) ∧
  ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
    (∀ᶠ k in atTop, E (n k) (G k)) →
    ∀ (σ : ∀ k, Fin (n k) → Bool) (c : ∀ k, GraphCover T o (G k) (σ k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    (∀ f : (V → Bool) → ℝ, Continuous f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
      Tendsto (fun k => ∫ w, f (σ k ∘ (c k).image w) ∂(c k).law)
        atTop (𝓝 (∫ ω, f ω ∂ν))) →
    ∀ b s b₁ : ℝ, 1/(2*(d:ℝ)) ≤ exp b → exp b ≤ exp (5*log (log d)/log d) →
    TreeGibbs T ν (exp b) → Scale d s → Turn d s b₁ →
    (¬TreeMarkovLaw T d ν (exp b) →
      ∃ M : ℝ, 0 < M ∧ M ≤ 0.04 ∧
        log d-log M+b-M-s*(exp (b-M)/(1+exp (b-M))) ≤ C*(d:ℝ)^(-0.241:ℝ) ∧
        |d*(ν {ω | ω o = true}).toReal-(log d+b-log M)| ≤ C*(d:ℝ)^(-0.242:ℝ)) ∧
    (b ≤ b₁-(d:ℝ)^(-0.24:ℝ) → TreeMarkovLaw T d ν (exp b))

end
end Transition
#print axioms Transition.Theorem71Semantic
