import Transition.GeometryVacancyFieldTailGlobal

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset

/-- Independent formulation of display `cr:low` on the occupation-tail
probability field of a Gibbs law on an ordinary regular tree. -/
def TailLowSemantic : Prop :=
  ∀ (V : Type) (T : SimpleGraph V) (o : V) (d : ℕ),
    T.IsTree → (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    ∀ (activity β : ℝ), 0 < d → 0 < activity → activity ≤ 1.05 → Vacancy.Ready d β → TreeGibbs T ν activity →
    ∃ (ports : V → Fin d → V) (p : V → (V → Bool) → ℝ), TreePorts T ports ∧
      (∀ i, TailPosterior ports ν i (p i)) ∧
      ∀ᵐ ω ∂ν, ∀ i, ∀ τ ≤ (d:ℝ)^(-β), p i ω ≤ τ →
        let exterior := ∏ j, (1 - if τ < p (ports i j) ω then p (ports i j) ω else 0)
        let mass := ∑ j, if τ < p (ports i j) ω then 0 else p (ports i j) ω
        let ξ := Real.log (activity * exterior / p i ω) - mass
        0 < exterior ∧ 0 ≤ ξ ∧ ξ ≤ 8 * (d:ℝ)^(-β) * (Real.log d + mass)

theorem tail_low_semantic_proved : TailLowSemantic := by
  intro V T o d hT hreg ν hν l β hd hl hl' hr hG
  simpa only [upper,lower,power,L] using tree_posterior_low o hT hreg hG hr hd hl hl'

end
end Transition.Band
#print axioms Transition.Band.tail_low_semantic_proved
