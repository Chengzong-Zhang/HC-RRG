import Transition.PaperProof
import Transition.Lemma191Uniform
import Transition.CoarseSectionSemantic
import Transition.SmallActivityBridgeUnique
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace Transition.Native191
open Classical Filter MeasureTheory P8Hardcore Empirical
open scoped Topology Transition.Empirical
noncomputable section
set_option maxHeartbeats 1100000
attribute [local instance high] Small.stateFintype

variable {q : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} (hn : ∀ i, 0 < n i)
  (π : ∀ i, Fin (n i) → Address q → Fin (n i))

/-- The limit is realized by deterministic configurations of the very
same underlying graphs along a strictly increasing subsequence. -/
def realized (ξ : Point q) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ∀ i, State (G (φ i)),
    Tendsto (fun i => observation (G (φ i)) (hn (φ i)) (π (φ i)) (X i)) atTop (𝓝 ξ)

theorem support {R : ℕ → ProbabilityMeasure (Point q)} {μ : ProbabilityMeasure (Point q)}
    (w : ∀ i, State (G i) → ℝ)
    (hR : ∀ i, (R i : Measure _) = distribution (G i) (hn i) (π i) (w i))
    (hμ : Tendsto R atTop (𝓝 μ)) :
    ∀ᵐ ξ ∂(μ : Measure (Point q)), realized (G := G) hn π ξ := by
  letI : PseudoMetricSpace (Point q) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let F (i : ℕ) (X : State (G i)) := observation (G i) (hn i) (π i) X
  let A (k : ℕ) : Set (Point q) := {x | ∃ i ≥ k, ∃ X, F i X = x}
  have ha (k : ℕ) : ∀ᵐ ξ ∂(μ : Measure (Point q)), ξ ∈ closure (A k) := by
    have ho : IsOpen (closure (A k))ᶜ := isClosed_closure.isOpen_compl
    have hlim : Tendsto (fun i => (R i : Measure _) (closure (A k))ᶜ) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with i hi
      rw [hR,distribution,Measure.finset_sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro X _
      have hx : F i X ∈ closure (A k) := subset_closure (show F i X ∈ A k from ⟨i,hi,X,rfl⟩)
      rw [Measure.smul_apply,Measure.dirac_apply' _ ho.measurableSet]
      have hnot : observation (G i) (hn i) (π i) X ∉ (closure (A k))ᶜ := fun h => h hx
      simp [Set.indicator, hnot]
    rw [ae_iff]
    exact le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ ho).trans_eq
      hlim.liminf_eq) bot_le
  filter_upwards [ae_all_iff.mpr ha] with ξ hξ
  obtain ⟨u,hu⟩ := (𝓝 ξ).exists_antitone_basis
  have hex (k : ℕ) : ∃ i ≥ k, ∃ X, F i X ∈ u k := by
    obtain ⟨y,hy,⟨i,hi,X,hX⟩⟩ := mem_closure_iff_nhds.mp (hξ k) _ (hu.mem k)
    exact ⟨i,hi,X,hX.symm ▸ hy⟩
  choose a ha X hX using hex
  have ht : Tendsto (fun i => F (a i) (X i)) atTop (𝓝 ξ) := by
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨k,hk⟩ := hu.mem_iff.mp hU
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hk (hu.antitone hi (hX i))
  obtain ⟨φ,hφ,hmono⟩ := strictMono_subseq_of_id_le ha
  exact ⟨a ∘ φ,hmono,fun i => X (φ i),ht.comp hφ.tendsto_atTop⟩

end
end Transition.Native191

#print axioms Transition.Native191.support

namespace Transition
open Classical Filter P8Hardcore MeasureTheory Band Empirical Address Native191 Real
open scoped Topology Transition.Empirical
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1000000

theorem Native191.ae_nonhomogeneous {q : ℕ} {μ : ProbabilityMeasure (Point q)} {b : ℝ}
    (h : ∀ ξ : Point q, TreeMarkovLaw (tree q) (q+1) (ξ : Measure _) (exp b) →
      (μ : Measure _) {ξ} = 0) :
    Filter.Eventually (fun ξ : Point q => ¬ Native6.homogeneous (tree q) (q+1)
      (ξ : Measure _) (exp b)) (ae (μ : Measure (Point q))) := by
  by_cases he : ∃ ξ : Point q, TreeMarkovLaw (tree q) (q+1) (ξ : Measure _) (exp b)
  · obtain ⟨ξ,hξ⟩ := he
    rw [ae_iff]
    refine measure_mono_null ?_ (h ξ hξ)
    intro η hη
    change ¬¬ Native6.homogeneous (tree q) (q+1) (η : Measure _) (exp b) at hη
    have hη' := Native6.homogeneous_iff.mp (not_not.mp hη)
    exact ProbabilityMeasure.toMeasure_injective
      (TreeLaw.unique (Address.isTree q) (exp_pos _).le hη' hξ)
  exact Eventually.of_forall fun ξ hξ => he ⟨ξ,Native6.homogeneous_iff.mp hξ⟩

/-- A common event for all graph sequences, both tilts and all limits,
with empirical realization and the transition-probability definition
of the homogeneous Markov law. -/
def Lemma191Realized : Prop :=
  ∀ᶠ q : ℕ in atTop, ∃ P, Native11.graphEvent (q+1) P ∧
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z : ℕ → ℝ) (b : ℝ)
      (f : ∀ i, State (G i) → ℝ), ∀ hn : ∀ i, 0 < n i,
      Tendsto n atTop atTop →
      (∀ i j, ((G i).neighborSet j).ncard = q+1) →
      (∀ᶠ i in atTop, P (n i) (G i)) →
      Tendsto z atTop (𝓝 b) → (∀ i, 0 ≤ z i ∧ z i ≤ Real.log 1.05) →
      (∀ i, eigen (G i) (z i) (f i)) →
      Tendsto (fun i => gamma (G i) (z i)) atTop (𝓝 0) →
      ∀ ρ : ∀ i, Fin (n i) → Address q → Fin (n i),
        (∀ i j, Covers neighbor (G i) (ρ i j)) → (∀ i j, ρ i j root = j) →
        ∃ R S : ℕ → ProbabilityMeasure (Point q),
          (∀ i, (R i : Measure _) = distribution (G i) (hn i) (ρ i) (rho (G i) (z i) (f i))) ∧
          (∀ i, (S i : Measure _) = distribution (G i) (hn i) (ρ i) (sigma (G i) (z i) (f i))) ∧
          (∀ μ, Tendsto R atTop (𝓝 μ) →
            Filter.Eventually (fun ξ : Point q => realized (G := G) hn ρ ξ ∧
              TreeGibbs (tree q) (ξ : Measure _) (exp b)) (ae (μ : Measure (Point q)))) ∧
          (∀ μ, Tendsto S atTop (𝓝 μ) →
            (Filter.Eventually (fun ξ : Point q => realized (G := G) hn ρ ξ ∧
              TreeGibbs (tree q) (ξ : Measure _) (exp b)) (ae (μ : Measure (Point q)))) ∧
            (Filter.Eventually (fun ξ : Point q => ¬ Native6.homogeneous (tree q) (q+1)
              (ξ : Measure _) (exp b)) (ae (μ : Measure (Point q)))) ∧
            ∀ ξ : Point q, Native6.homogeneous (tree q) (q+1) (ξ : Measure _) (exp b) →
              (μ : Measure _) {ξ} = 0)

theorem lemma191_realized_of (h : Lemma191) : Lemma191Realized := by
  filter_upwards [lemma191_uniform_of h] with q hq
  obtain ⟨P,hP,hseq⟩ := hq
  refine ⟨P,hP,?_⟩
  intro n G z b f hn hn' hreg hgood hz hwin he hγ ρ hρ ho
  obtain ⟨R,S,hR,hS,hR',hS'⟩ := hseq n G z b f hn hn' hreg hgood hz hwin he hγ ρ hρ ho
  refine ⟨R,S,hR,hS,fun μ hμ => ?_,fun μ hμ => ?_⟩
  · exact (Native191.support (G := G) hn ρ (fun i => rho (G i) (z i) (f i)) hR hμ).and (hR' μ hμ)
  exact ⟨(Native191.support (G := G) hn ρ (fun i => sigma (G i) (z i) (f i)) hS hμ).and
      (hS' μ hμ).1, Native191.ae_nonhomogeneous (hS' μ hμ).2,
    fun ξ hξ => (hS' μ hμ).2 ξ (Native6.homogeneous_iff.mp hξ)⟩

theorem lemma191_realized_proved : Lemma191Realized := lemma191_realized_of lemma191_proved

end
end Transition

#print axioms Transition.lemma191_realized_proved
#print axioms Transition.Native191.ae_nonhomogeneous
#print axioms Transition.lemma191_realized_of
