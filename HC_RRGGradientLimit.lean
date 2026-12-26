import Transition.Lemma191Support

namespace HC_RRG

open Classical Filter Finset MeasureTheory Real P8Hardcore Transition
open Transition.Band Transition.Empirical Transition.Empirical.Address
open scoped Topology Transition.Empirical

noncomputable section
attribute [local instance high] Transition.Small.stateFintype

/-- Hexagon Lemma H.2. Both distributions use a uniform host root and
independent permutations at the tree addresses. The graph event precedes
the graph sequence, converging activities, and choice of gap eigenfunctions. -/
theorem gradientLimitExclusion :
    ∀ᶠ q : ℕ in atTop, ∃ event, Native11.graphEvent (q + 1) event ∧
      ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (bSeq : ℕ → ℝ) (b : ℝ)
        (f : ∀ k, State (G k) → ℝ), ∀ hSize : ∀ k, 0 < n k,
        Tendsto n atTop atTop →
        (∀ k i, ((G k).neighborSet i).ncard = q + 1) →
        (∀ᶠ k in atTop, event (n k) (G k)) →
        Tendsto bSeq atTop (𝓝 b) → (∀ k, 0 ≤ bSeq k ∧ bSeq k ≤ Real.log 1.05) →
        (∀ k, Native191.eigen (G k) (bSeq k) (f k)) →
        Tendsto (fun k => Native191.gamma (G k) (bSeq k)) atTop (𝓝 0) →
        ∀ cover : ∀ k, Fin (n k) → Address q → Fin (n k),
          (∀ k j, Covers neighbor (G k) (cover k j)) → (∀ k j, cover k j root = j) →
          ∃ R S : ℕ → ProbabilityMeasure (Native191.Point q),
            (∀ k, (R k : Measure _) = Native191.distribution (G k) (hSize k) (cover k)
              (Native191.rho (G k) (bSeq k) (f k))) ∧
            (∀ k, (S k : Measure _) = Native191.distribution (G k) (hSize k) (cover k)
              (Native191.sigma (G k) (bSeq k) (f k))) ∧
            (∀ μ, Tendsto R atTop (𝓝 μ) →
              ∀ᵐ ξ ∂(μ : Measure (Native191.Point q)),
                Native191.realized (G := G) hSize cover ξ ∧
                  TreeGibbs (tree q) (ξ : Measure _) (Real.exp b)) ∧
            (∀ μ, Tendsto S atTop (𝓝 μ) →
              (∀ᵐ ξ ∂(μ : Measure (Native191.Point q)),
                Native191.realized (G := G) hSize cover ξ ∧
                  TreeGibbs (tree q) (ξ : Measure _) (Real.exp b)) ∧
              ∀ ξ : Native191.Point q, Native6.homogeneous (tree q) (q + 1) (ξ : Measure _)
                (Real.exp b) → (μ : Measure (Native191.Point q)) {ξ} = 0) := by
  filter_upwards [lemma191_realized_proved] with q hq
  obtain ⟨event, hEvent, h⟩ := hq
  refine ⟨event, hEvent, ?_⟩
  intro n G bSeq b f hSize hn hreg hgood hb hwin hEig hGap cover hCover hRoot
  obtain ⟨R, S, hR, hS, hRLimit, hSLimit⟩ :=
    h n G bSeq b f hSize hn hreg hgood hb hwin hEig hGap cover hCover hRoot
  exact ⟨R, S, hR, hS, hRLimit, fun μ hμ => ⟨(hSLimit μ hμ).1, (hSLimit μ hμ).2.2⟩⟩

end
end HC_RRG

#print axioms HC_RRG.gradientLimitExclusion
