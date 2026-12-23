import Transition.SmallActivityBridgeSelection
import Transition.RateBandRoot
import Transition.RateVanishing

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local MeasureTheory
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2000000

variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}

/-- Every positive-mass sequence of events under a normalized square tilt of
sublinear birth energy contains actual configurations whose rooted spin laws
converge on every cylinder to a Gibbs measure. The fixed choices of covers may
be arbitrary functions of the root, independent of the configuration. -/
theorem select_tree_gibbs {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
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
    (E : ∀ i, State (G i) → Prop) {η : ℝ} (hη : 0 < η)
    (hE : ∀ᶠ i : ℕ in atTop, η ≤ mean (law (G i) (z i))
      (fun X => if E i X then (u i X)^2 else 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ∀ k, State (G (φ k)),
      (∀ k, E (φ k) (X k)) ∧ ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧
        CoverLimit (G':=fun k => G (φ k)) (n':=n ∘ φ)
          (s':=fun k i => decide (i ∈ (X k).val)) N o (fun k => c (φ k) (X k)) ν id ∧
        TreeGibbs T ν l := by
  obtain ⟨α,hα,Y,hY,hres⟩ := select_cover_residuals_sublinear hn hn' G hd hT.1 hN
    proj hproj ho hbad hz u hu he E hη hE
  obtain ⟨β,hβ,ν,hν,hspin⟩ := spin_cylinder_subsequence
    (V:=V) (fun k => (c (α k) (Y k)).spinLaw) (fun _ => inferInstance)
  let φ := α ∘ β
  let X := fun k => Y (β k)
  have hφ : StrictMono φ := hα.comp hβ
  have ha : CoverLimit (G':=fun k => G (φ k)) (n':=n ∘ φ)
      (s':=fun k i => decide (i ∈ (X k).val)) N o (fun k => c (φ k) (X k)) ν id :=
    CoverLimit.of_spinLaw hspin
  refine ⟨φ,hφ,X,fun k => hY (β k),ν,hν,ha,?_⟩
  letI := hν
  have hl' : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun i => (hz i).le)
  refine CylinderSite.tree_gibbs (N:=N) ?_ hl' hN hT
  refine CylinderSite.of_cover_residual ha (hl.comp hφ.tendsto_atTop) hl' ?_
  intro i S x
  refine ((hres i S x).comp hβ.tendsto_atTop).congr (fun k => ?_)
  exact ((c (φ k) (X k)).root_average (proj (φ k)) (hc (φ k) (X k))
    (fun t => atom x t - resample N (z (φ k)) i (atom x) t)).symm
end
end Transition.Empirical
#print axioms Transition.Empirical.select_tree_gibbs