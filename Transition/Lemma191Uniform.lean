import Transition.Lemma191Semantic
import Transition.GeometryVacancyFineNearDiagonal
import Transition.EmpiricalSparseSequences

namespace Transition
open Classical P8Hardcore Filter MeasureTheory Empirical Address Field.Fine.Refined Band
open scoped Topology Transition.Empirical
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1200000

namespace Native191
open Small Amp Relaxed

private theorem tests {d : ℕ} (T : ℕ → ∀ m, Graph m → Prop)
    (hT : ∀ j, WithHighProbabilityDegree d (T j)) (k : ℕ) :
    WithHighProbabilityDegree d (fun m H => ∀ j ≤ k, T j m H) := by
  induction k with
  | zero =>
    intro ε hε
    obtain ⟨M,hM⟩ := hT 0 ε hε
    refine ⟨M,fun m hm he hd => (hM m hm he hd).trans (prob_mono ?_)⟩
    intro H h j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ k ih =>
    intro ε hε
    obtain ⟨M,hM⟩ := whp_and ih (hT (k+1)) ε hε
    refine ⟨M,fun m hm he hd => (hM m hm he hd).trans (prob_mono ?_)⟩
    intro H h j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact h.2
    exact h.1 j (Nat.le_of_lt_succ hj)

/-- A single sequence of graph events, independent of the activity, the
tilt and the test radius. Any diverging size sequence eventually in the
events automatically satisfies all local hypotheses used in §19.1. -/
theorem host_event {d : ℕ} (hd : 0 < d) :
    ∃ H, WithHighProbabilityDegree d H ∧
      ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)), Tendsto n atTop atTop →
        (∀ i j, ((G i).neighborSet j).ncard = d) → (∀ᶠ i in atTop, H (n i) (G i)) →
        RandomMark.Hosts n G ∧
        ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0) := by
  choose ρ hρ hSparse using fun k => sparse_whp d hd (tol_pos k)
  let T (k m : ℕ) (J : Graph m) :=
    ((∀ v, (J.neighborSet v).ncard = d) → Native81.spatial J k) ∧
    Native81.sparse J (tol k) (ρ k*m) ∧ badRootFraction J k ≤ tol k
  have hT (k : ℕ) : WithHighProbabilityDegree d (T k) :=
    whp_and (spatial_whp d k hd) (whp_and (hSparse k) (badRootFraction_whp d k hd (tol_pos k)))
  obtain ⟨a,ha,hA⟩ := diagonal_whp _ (tests T hT)
  refine ⟨_,hA,?_⟩
  intro n G hn hreg hG
  have hlim := ha.comp hn
  constructor
  · intro R η hη
    obtain ⟨r,hr⟩ := (tol_zero.eventually (gt_mem_nhds hη)).exists
    refine ⟨ρ r,hρ r,?_⟩
    filter_upwards [hG,hlim.eventually (eventually_ge_atTop R),
      hlim.eventually (eventually_ge_atTop r)] with i hi hR hr'
    refine ⟨(hi R hR).1 (hreg i),?_⟩
    have hs := Native81.edge_of _ (hi r hr').2.1
    intro S hS
    exact (hs S hS).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tol_zero.comp hlim) (Eventually.of_forall fun _ => by unfold badRootFraction; positivity) ?_
  filter_upwards [hG,hlim.eventually (eventually_ge_atTop r)] with i hi hr
  exact (badRootFraction_mono (G i) hr).trans (hi (a (n i)) le_rfl).2.2

end Native191
open Native191
open Real

/-- §19.1 with regularity and the single high probability graph event as
the only graph restrictions, uniformly for all diverging size sequences. -/

def Lemma191Uniform : Prop :=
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
            Filter.Eventually (fun ξ : Point q => TreeGibbs (tree q) (ξ : Measure _) (exp b))
              (ae (μ : Measure (Point q)))) ∧
          (∀ μ, Tendsto S atTop (𝓝 μ) →
            (Filter.Eventually (fun ξ : Point q => TreeGibbs (tree q) (ξ : Measure _) (exp b))
              (ae (μ : Measure (Point q)))) ∧
            ∀ ξ : Point q, TreeMarkovLaw (tree q) (q+1) (ξ : Measure _) (exp b) →
              (μ : Measure _) {ξ} = 0)


theorem lemma191_uniform_of (h : Lemma191) : Lemma191Uniform := by
  filter_upwards [lemma191_semantic_of h] with q hq
  obtain ⟨P,hP,hseq⟩ := hq
  obtain ⟨H,hH,hhost⟩ := host_event (Nat.succ_pos q)
  have hp : WithHighProbabilityDegree (q+1) P := by
    intro ε hε
    obtain ⟨M,hM⟩ := hP ε hε
    exact ⟨M,fun n hn he hd => (hM n hn he hd).2⟩
  refine ⟨_, Native11.graphEvent_of (Relaxed.whp_and hp hH), ?_⟩
  intro n G z b f hn hn' hreg hgood
  obtain ⟨hh,hr⟩ := hhost n G hn' hreg (hgood.mono fun _ h => h.2)
  exact hseq n G z b f hn hn' hreg (hgood.mono fun _ h => h.1) hh hr

end
end Transition

#print axioms Transition.Native191.host_event
#print axioms Transition.lemma191_uniform_of
