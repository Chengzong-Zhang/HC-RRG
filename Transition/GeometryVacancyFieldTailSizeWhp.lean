import Transition.GeometryVacancyFieldTailSizeBound
import Transition.GeometryLargeLower

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real
open scoped Topology

/-- Simultaneous finite graph events used for the tail joint-size bound. -/
def TailSizeGraphEvent (C : ℝ) (d n : ℕ) (G : Graph n) : Prop :=
  JointProperty d (jointKappa C) n G ∧ JointWeightedLower C d G ∧
    ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ (jointDegree C:ℝ)) →
      S.card ≤ 2.01*(n:ℝ)*L d/d

theorem tail_size_events_whp (C : ℝ) (hC : 1000 ≤ C) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (TailSizeGraphEvent C d) := by
  filter_upwards [lemma63_proved C (by linarith : 1 ≤ C),joint_weighted_whp hC,
    bounded_degree_sets_whp (jointDegree C:ℝ)] with d h₀ h₁ h₂
  exact whp_pair h₀ (whp_pair h₁ h₂ (fun _ _ _ ha hb => And.intro ha hb))
    (fun _ _ _ ha hb => And.intro ha hb)

/-- At every sufficiently large degree, one high-probability graph event
serves the joint-size assertion on all its empirical Gibbs tail limits. -/
def OrdinaryTailJointHighMassWhp : Prop :=
  ∀ C : ℝ, 1000 ≤ C → ∀ᶠ d in atTop,
    WithHighProbabilityDegree d (TailSizeGraphEvent C d) ∧
    ∀ (V : Type) (T : SimpleGraph V) (N : V → Fin d → V) (v : V)
      (a : Forward N), TreePorts T N → TreeShape a →
    ∀ (m : ℕ → ℕ) (F : ∀ k, Graph (m k)) (σ : ∀ k, Fin (m k) → Bool)
      (c : ∀ k, RandomCover N v (F k) (σ k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
      CoverLimit N v c ν id → (∀ᶠ k in atTop, 0 < m k) →
      (∀ᶠ k in atTop, TailSizeGraphEvent C d (m k) (F k)) →
    ∀ l b : ℝ, 0 < l → l ≤ 1.05 → Scale d b → TreeGibbs T ν l →
      TailJointHighMass N v ν C b

theorem ordinary_tail_joint_high_mass_whp_proved : OrdinaryTailJointHighMassWhp := by
  intro C hC
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tail_size_events_whp C hC,large_degree,
    hL.eventually (eventually_ge_atTop (2000/jointSmall C))] with d hd hdeg hlarge
  refine ⟨hd,?_⟩
  intro V T N v a hports ht m F σ c ν hν hcover hpos hevent l b hl hl' hb hG
  exact ordinary_tail_joint_high_mass_proved V d T N v a hports ht m F σ c ν hν hcover hpos
    l C b hdeg.1 (by linarith) hlarge hl hl' hb hG
    (hevent.mono fun _ hk => hk.1) (hevent.mono fun _ hk => hk.2.1)
    (hevent.mono fun _ hk => hk.2.2)

end
end Transition.Band

#print axioms Transition.Band.tail_size_events_whp
#print axioms Transition.Band.ordinary_tail_joint_high_mass_whp_proved
