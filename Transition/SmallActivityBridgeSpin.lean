import Transition.SmallActivityBridgeConcentrate
namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local MeasureTheory
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2000000
variable {V : Type} [Countable V] [Infinite V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}

/-- Section 14, spin identification. The full empirical distribution of the
random rooted spin law concentrates in the weak topology. This uses §6.1 on
the stated event, with exactly its activity window and exponent. -/
theorem tilted_empirical_markov {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (G : ∀ i, Graph (n i))
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.IsTree) (hN : TreePorts T N)
    (proj : ∀ i, Fin (n i) → V → Fin (n i)) (hproj : ∀ i j, Covers N (G i) (proj i j))
    (ho : ∀ i j, proj i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val)))
    (hc : ∀ i X w, (c i X).proj w = proj i ((c i X).proj w o))
    {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) {l : ℝ} (hl : Tendsto z atTop (𝓝 l))
    (u : ∀ i, State (G i) → ℝ)
    (hu : ∀ i, normSq (law (G i) (z i)) (u i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => z i) (u i) / (n i:ℝ)) atTop (𝓝 0))
    {κ s b : ℝ} {A : ∀ m, Graph m → Prop}
    (hr : Rigid61 d κ A) (hg : ∀ᶠ i in atTop, A (n i) (G i))
    (ht : ∀ v, (T.neighborSet v).ncard = d)
    (hs : Scale d s) (hb : Turn d s b)
    (hlo : 1/(2*(d:ℝ)) ≤ l) (hhi : l ≤ Real.exp (b-(d:ℝ)^(-κ))) :
    ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧ TreeGibbs T ν l ∧
      TreeMarkovLaw T d ν l ∧
      (∀ (S : Finset V) (x : ↑S → Bool), InTiltProbability G z u
        (fun i X => (c i X).freq S x) (ν.real {ω | readSpin S ω = x})) ∧
      (∀ f : (V → Bool) → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        InTiltProbability G z u (fun i X => ∫ w,
          f ((fun j => decide (j ∈ X.val)) ∘ (c i X).proj w) ∂(c i X).law) (∫ x, f x ∂ν)) := by
  have h := select_tree_markov hn hn' G hd hT hN proj hproj ho hbad c hc hz hl u hu he
    hr hg ht hs hb hlo hhi
  obtain ⟨ν,hν,hG,hm⟩ := h.exists hu
  letI := hν
  have hl' : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun i => (hz i).le)
  refine ⟨ν,hν,hG,hm,?_,?_⟩
  · intro S x
    exact h.concentrate hT hl' hz hm _ _ fun _ _ _ ha =>
      (tendsto_pi_nhds.mp (ha.converges S)) x
  intro f hf hb
  exact h.concentrate hT hl' hz hm _ _ fun _ _ _ ha => ha.weak hN f hf hb

end
end Transition.Empirical
#print axioms Transition.Empirical.tilted_empirical_markov