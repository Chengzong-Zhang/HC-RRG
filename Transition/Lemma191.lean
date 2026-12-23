import Transition.EmpiricalRandomTilt

namespace Transition

open Classical Filter P8Hardcore MeasureTheory Band Empirical Address Field.Fine.Refined
open scoped Topology Transition.Empirical
noncomputable section
set_option maxHeartbeats 1100000
attribute [local instance high] Small.stateFintype

/-- Lemma 19.1 on the regular host sequences used in the barrier argument.
The empirical law uses a uniformly random root and fresh permutations
at every tree address. Each conclusion quantifies over any convergent
sequence of laws obtained with the corresponding square tilt. -/
def Lemma191 : Prop :=
  ∀ᶠ q : ℕ in atTop, ∃ P, WithHighProbabilityDegree (q + 1) P ∧
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z : ℕ → ℝ) (b : ℝ)
      (f : ∀ i, State (G i) → ℝ), ∀ hn : ∀ i, 0 < n i,
      Tendsto n atTop atTop →
      (∀ i j, ((G i).neighborSet j).ncard = q + 1) →
      (∀ᶠ i in atTop, P (n i) (G i)) → RandomMark.Hosts n G →
      (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
      Tendsto z atTop (𝓝 b) →
      (∀ i, 0 ≤ z i ∧ z i ≤ Real.log 1.05) →
      (∀ i, mean (law (G i) (Real.exp (z i))) (f i) = 0) →
      ∀ hf : ∀ i, normSq (law (G i) (Real.exp (z i))) (f i) = 1,
      (∀ i X, step (heatBath (G i) (Real.exp (z i))) (f i) X =
        (1 - gap (G i) (Real.exp (z i))) * f i X) →
      Tendsto (fun i => clockScale (V := Fin (n i)) (z i) *
        gap (G i) (Real.exp (z i))) atTop (𝓝 0) →
      ∀ (ρ : ∀ i, Fin (n i) → Address q → Fin (n i))
        (hρ : ∀ i j, Covers neighbor (G i) (ρ i j)) (ho : ∀ i j, ρ i j root = j),
        let c i (X : State (G i)) :=
          fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
        let g i := gradientEnvelope (G i) (z i) (f i)
        ∃ hg : ∀ i, normSq (law (G i) (Real.exp (z i))) (g i) = 1,
          (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (f i) (hf i) (c i)) atTop (𝓝 μ) →
            Filter.Eventually (fun π : ProbabilityMeasure (Address q → Bool) =>
              TreeGibbs (tree q) (π : Measure _) (Real.exp b))
              (ae (μ : Measure (ProbabilityMeasure (Address q → Bool))))) ∧
          (∀ μ, Tendsto (fun i => empiricalTilt (G i) (z i) (g i) (hg i) (c i)) atTop (𝓝 μ) →
            Filter.Eventually (fun π : ProbabilityMeasure (Address q → Bool) =>
              TreeGibbs (tree q) (π : Measure _) (Real.exp b))
              (ae (μ : Measure (ProbabilityMeasure (Address q → Bool)))) ∧
            ∀ π : ProbabilityMeasure (Address q → Bool),
              TreeMarkovLaw (tree q) (q + 1) (π : Measure _) (Real.exp b) →
                (μ : Measure (ProbabilityMeasure (Address q → Bool))) {π} = 0)

theorem lemma191_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) : Lemma191 := by
  have hs : Tendsto (fun q : ℕ => q + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun q => Nat.le_add_right q 1) tendsto_id
  filter_upwards [hs.eventually (Table.gradient_sequence h), hs.eventually large_degree]
    with q hq hd
  obtain ⟨P, hP, hseq⟩ := hq
  refine ⟨P, hP, ?_⟩
  intro n G z b f hn hn' hreg hgraphs hhost hbad hz hwindow _ hf heig hgap ρ hρ ho
  exact fullyRandom_eigen_limits (by linarith only [hd.2]) hseq hn hn' hreg hgraphs hhost
    ρ hρ ho hbad hz hwindow hf heig hgap

end
end Transition

#print axioms Transition.lemma191_of_no_badLimit
