import Transition.Lemma191
import Transition.SmallActivitySemantic12
import Transition.FixedActivitySemantic

namespace Transition
open Classical Filter P8Hardcore MeasureTheory Band Empirical Address Field.Fine.Refined Finset Real
open scoped Topology Transition.Empirical
noncomputable section
set_option maxHeartbeats 1000000
attribute [local instance high] Small.stateFintype

namespace Native191
open ProbabilityTheory
variable {q m : ℕ} (G : Graph m) (b : ℝ) (f : State G → ℝ)

abbrev Point (q : ℕ) := ProbabilityMeasure (Address q → Bool)

/-- A uniform vertex and an independent uniform permutation at each address.
Different visits to one host vertex still use separate tree coordinates. -/
def observation (hm : 0 < m) (ρ : Fin m → Address q → Fin m) (X : State G) : Point q := by
  letI : MeasurableSpace (Fin m) := ⊤
  letI : MeasurableSingletonClass (Fin m) := ⟨fun _ => trivial⟩
  let U : Measure (Fin m) := uniformOn Set.univ
  letI : IsProbabilityMeasure U :=
    uniformOn_isProbabilityMeasure Set.finite_univ ⟨⟨0,hm⟩,Set.mem_univ _⟩
  let spin := fun w : Shuffle q × Fin m => fun v => decide (ρ w.2 (shuffle w.1 v) ∈ X.val)
  have hs : Measurable spin := measurable_pi_lambda _ fun v =>
    (measurable_of_finite (fun j => decide (j ∈ X.val))).comp (shuffled_vertex_measurable ρ v)
  exact ⟨((Measure.infinitePi permutationLaw).prod U).map spin,
    isProbabilityMeasure_map hs.aemeasurable⟩

def gamma := (m:ℝ)*(1+exp b)*Native142.discrete G (exp b)

def rho (X : State G) := literalMass G (exp b) X * (f X)^2

def sigma (X : State G) :=
  literalMass G (exp b) X * (∑ i, if h : Available G X i then
    exp b * (f (insertState G X i h) - f X)^2 else 0) / gamma G b

def distribution (hm : 0 < m) (ρ : Fin m → Address q → Fin m)
    (w : State G → ℝ) : Measure (Point q) :=
  ∑ X, ENNReal.ofReal (w X) • Measure.dirac (observation G hm ρ X)

theorem distribution_eq (hm : 0 < m) (ρ : Fin m → Address q → Fin m)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j)
    (hf : normSq (law G (exp b)) f = 1) (w : State G → ℝ)
    (hw : ∀ X, Field.Fine.Refined.density G b f X = w X) :
    (empiricalTilt G b f hf (fun X => fullyRandomCover hm ρ hρ ho
      (fun j => decide (j ∈ X.val))) : Measure _) = distribution G hm ρ w := by
  change (∑ X, ENNReal.ofReal (Field.Fine.Refined.density G b f X) • Measure.dirac
    (empiricalLaw (fullyRandomCover hm ρ hρ ho (fun j => decide (j ∈ X.val))))) = _
  unfold distribution
  refine sum_congr rfl fun X _ => ?_
  rw [hw]
  rfl

theorem sigma_formula (hm : 0 < m) (X : State G) :
    Field.Fine.Refined.density G b (gradientEnvelope G b f) X = sigma G b f X := by
  rw [gradient_density_formula G hm,sigma,literal_law,gamma,Native142.discrete_eq G _ (exp_pos _)]

def eigen :=
  (∑ X, literalMass G (exp b) X * f X) = 0 ∧ (∑ X, rho G b f X) = 1 ∧
    ∀ X, (∑ Y, Native142.clock G (exp b) X Y * f Y) =
      (1-Native142.discrete G (exp b)) * f X

theorem eigen_of (h : eigen G b f) : mean (law G (exp b)) f = 0 ∧
    normSq (law G (exp b)) f = 1 ∧
    ∀ X, step (heatBath G (exp b)) f X = (1-gap G (exp b))*f X := by
  simp only [eigen,rho,literal_law,Native142.clock_eq G _ (exp_pos _),
    Native142.discrete_eq G _ (exp_pos _)] at h
  exact h

theorem cover_exists (hreg : ∀ v, (G.neighborSet v).ncard = q+1) :
    ∃ ρ : Fin m → Address q → Fin m,
      (∀ j, Covers neighbor G (ρ j)) ∧ ∀ j, ρ j root = j := by
  obtain ⟨N,hN⟩ := regular_tree_ports (G:=G) (Nat.succ_pos q) hreg
  obtain ⟨a⟩ := hN.forward
  exact ⟨Address.project a,Address.project_cover hN a,fun _ => rfl⟩

end Native191

open Native191

/-- Frozen §19.1. The two probability distributions below are specified by
their finite mixtures of Dirac masses. All subsequential weak limits are
covered by quantification over arbitrary graph and activity sequences. -/
def Lemma191Semantic : Prop :=
  ∀ᶠ q : ℕ in atTop, ∃ P, Native11.graphEvent (q+1) P ∧
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z : ℕ → ℝ) (b : ℝ)
      (f : ∀ i, State (G i) → ℝ), ∀ hn : ∀ i, 0 < n i,
      Tendsto n atTop atTop →
      (∀ i j, ((G i).neighborSet j).ncard = q+1) →
      (∀ᶠ i in atTop, P (n i) (G i)) → RandomMark.Hosts n G →
      (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
      Tendsto z atTop (𝓝 b) → (∀ i, 0 ≤ z i ∧ z i ≤ Real.log 1.05) →
      (∀ i, eigen (G i) (z i) (f i)) →
      Tendsto (fun i => gamma (G i) (z i)) atTop (𝓝 0) →
      ∀ ρ : ∀ i, Fin (n i) → Address q → Fin (n i),
        (∀ i j, Covers neighbor (G i) (ρ i j)) → (∀ i j, ρ i j root = j) →
        ∃ R S : ℕ → ProbabilityMeasure (Point q),
          (∀ i, (R i : Measure _) = distribution (G i) (hn i) (ρ i) (rho (G i) (z i) (f i))) ∧
          (∀ i, (S i : Measure _) = distribution (G i) (hn i) (ρ i) (sigma (G i) (z i) (f i))) ∧
          (∀ μ, Tendsto R atTop (𝓝 μ) →
            Filter.Eventually (fun ξ : Point q => TreeGibbs (tree q) (ξ : Measure _) (exp b))
              (ae (μ : Measure (Point q)))) ∧
          (∀ μ, Tendsto S atTop (𝓝 μ) →
            (Filter.Eventually (fun ξ : Point q => TreeGibbs (tree q) (ξ : Measure _) (exp b))
              (ae (μ : Measure (Point q)))) ∧
            ∀ ξ : Point q, TreeMarkovLaw (tree q) (q+1) (ξ : Measure _) (exp b) →
              (μ : Measure _) {ξ} = 0)

theorem lemma191_semantic_of (h : Lemma191) : Lemma191Semantic := by
  filter_upwards [h] with q hq
  obtain ⟨P,hP,hseq⟩ := hq
  refine ⟨P,Native11.graphEvent_of hP,?_⟩
  intro n G z b f hn hn' hreg hgood hhost hbad hz hz' he hγ ρ hρ ho
  have he' i := eigen_of (G i) (z i) (f i) (he i)
  have hγ' : Tendsto (fun i => clockScale (V:=Fin (n i)) (z i) *
      gap (G i) (exp (z i))) atTop (𝓝 0) := by
    simpa only [clockScale,Fintype.card_fin,gamma,Native142.discrete_eq _ _ (exp_pos _)] using hγ
  have hf i := (he' i).2.1
  obtain ⟨hg,hR,hS⟩ := hseq n G z b f hn hn' hreg hgood hhost hbad hz hz'
    (fun i => (he' i).1) hf (fun i => (he' i).2.2) hγ' ρ hρ ho
  let c i (X : State (G i)) :=
    fullyRandomCover (hn i) (ρ i) (hρ i) (ho i) (fun j => decide (j ∈ X.val))
  let R i := empiricalTilt (G i) (z i) (f i) (hf i) (c i)
  let S i := empiricalTilt (G i) (z i) (gradientEnvelope (G i) (z i) (f i)) (hg i) (c i)
  refine ⟨R,S,fun i => ?_,fun i => ?_,hR,hS⟩
  · refine distribution_eq _ _ _ (hn i) (ρ i) (hρ i) (ho i) (hf i) _ ?_
    intro X
    rw [rho,literal_law]
    rfl
  exact distribution_eq _ _ _ (hn i) (ρ i) (hρ i) (ho i) (hg i) _
    (sigma_formula (G i) (z i) (f i) (hn i))

end
end Transition

#print axioms Transition.Native191.distribution_eq
#print axioms Transition.Native191.sigma_formula
#print axioms Transition.lemma191_semantic_of

