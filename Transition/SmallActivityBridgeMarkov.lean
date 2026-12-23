import Transition.SmallActivityBridgeWeak
namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local MeasureTheory
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2000000
variable {V : Type} [Countable V] [Infinite V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}

def SelectMarkov (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (T : SimpleGraph V)
    (N : V → Fin d → V) (o : V) (z : ℕ → ℝ) (l : ℝ) (u : ∀ i, State (G i) → ℝ)
    (c : ∀ i (X : State (G i)), RandomCover N o (G i) (fun j => decide (j ∈ X.val))) :=
  ∀ (E : ∀ i, State (G i) → Prop) (η : ℝ), 0 < η →
    (∃ᶠ i in atTop, η ≤ mean (law (G i) (z i))
      (fun X => if E i X then (u i X)^2 else 0)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ∀ k, State (G (φ k)),
      (∀ k, E (φ k) (X k)) ∧ ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧
        CoverLimit (G':=fun k => G (φ k)) (n':=n ∘ φ)
          (s':=fun k i => decide (i ∈ (X k).val)) N o (fun k => c (φ k) (X k)) ν id ∧
        TreeGibbs T ν l ∧ TreeMarkovLaw T d ν l

theorem select_tree_markov {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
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
    SelectMarkov n G T N o z l u c := by
  intro E η hη hE
  obtain ⟨α,hα,hα'⟩ := extraction_of_frequently_atTop hE
  have ha := hα.tendsto_atTop
  obtain ⟨β,hβ,X,hX,ν,hν,hlim,hG⟩ := select_tree_gibbs (n:=n ∘ α) (fun i => hn (α i))
    (hn'.comp ha) (fun i => G (α i)) (fun i => hd (α i)) hT hN
    (fun i => proj (α i)) (fun i => hproj (α i)) (fun i => ho (α i))
    (fun r => (hbad r).comp ha) (fun i => c (α i)) (fun i => hc (α i))
    (fun i => hz (α i)) (hl.comp ha) (fun i => u (α i)) (fun i => hu (α i)) (he.comp ha)
    (fun i => E (α i)) hη (Eventually.of_forall hα')
  let φ := α ∘ β
  have hφ : StrictMono φ := hα.comp hβ
  refine ⟨φ,hφ,X,hX,ν,hν,hlim,hG,?_⟩
  letI := hν
  exact hr V T o hT ht (n ∘ φ) (fun i => G (φ i)) (hφ.tendsto_atTop.eventually hg)
    (fun i j => decide (j ∈ (X i).val)) (fun i => (c (φ i) (X i)).graph hN) ν hν
    (hlim.weak hN) l hlo hG s b hs hb hhi

end
end Transition.Empirical
#print axioms Transition.Empirical.select_tree_markov