import Transition.GeometryVacancyFineNearLowSequence
import Transition.GeometryVacancyFieldSection
import Transition.Scales
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1700000
open Spread Local Band Empirical MeasureTheory Bridge
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {κ s b : ℝ} {A : ∀ m, Graph m → Prop}

open Real Field.Fine.Refined
attribute [local instance high] Small.stateFintype
variable {ε : ℝ} {x : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}

def SequenceExclusion (d : ℕ) (P : ∀ m, Graph m → Prop) :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (x : ℕ → ℝ) (f : ∀ i, State (G i) → ℝ),
    (∀ i, 0 < n i) → Tendsto n atTop atTop →
    (∀ i j, ((G i).neighborSet j).ncard = d) →
    (∀ᶠ i in atTop, P (n i) (G i)) → RandomMark.Hosts n G →
    (∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0)) →
    (∀ i, 0 ≤ x i ∧ x i ≤ log 1.05) →
    (∀ i, normSq (Transition.law (G i) (exp (x i))) (f i) = 1) →
    (∀ i X, step (heatBath (G i) (exp (x i))) (f i) X =
      (1-gap (G i) (exp (x i)))*f i X) →
    Tendsto (fun i => clockScale (V:=Fin (n i)) (x i)*gap (G i) (exp (x i))) atTop (𝓝 0) →
    rare d G x (fun i => gradientEnvelope (G i) (x i) (f i))

theorem gradient_sequence (hne : ∀ᶠ d in atTop, ¬ BadLimit d) :
    ∀ᶠ d in atTop, ∃ P, WithHighProbabilityDegree d P ∧ SequenceExclusion d P := by
  obtain ⟨κ,hκ,D,hD⟩ := lemma62_proved
  have ht := neg_power_limit (show 0 < 2*κ by positivity)
  filter_upwards [hne,large_degree,eventually_ge_atTop 3,eventually_ge_atTop D,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 0.2))] with d hne hd hd' hD' hδ
  obtain ⟨A,hA,hr⟩ := hD d hD'
  obtain ⟨s,hs,_⟩ := hA.2.1.1
  have hW : WithHighProbabilityDegree d A := by
    intro ε hε
    obtain ⟨m,hm⟩ := hA.2.2 ε hε
    exact ⟨m,fun i hi he hdi => (hm i hi he hdi).2⟩
  have hk : (d:ℝ)^(-2*κ) ≤ 0.2 := by rw [neg_mul]; exact hδ
  refine ⟨_,Vacancy.joint_event hW (lower_whp hd.1 (by linarith [hd.2])),?_⟩
  intro n G x f hn hn' hreg hg hh hbad hx hnorm heig hgap
  exact low_rare hd' hne hr hs hk hn hn' hreg hg hh hbad hx hnorm heig hgap

theorem gradient_of_sequence
    (h : ∀ᶠ d in atTop, ∃ P, WithHighProbabilityDegree d P ∧ SequenceExclusion d P) :
    GradientLow := by
  filter_upwards [h,eventually_gt_atTop 0] with d h hd ε hε
  obtain ⟨P,hP,hseq⟩ := h
  apply whp_of_sparse_tree_sequences hd hP
  intro n G hn hn' hreg hg hh hbad
  apply Classical.byContradiction
  intro hf
  obtain ⟨φ,hφ,hw⟩ := extraction_of_frequently_atTop (show ∃ᶠ i in atTop,
    ¬lowEvent d ε (n i) (G i) by simpa only [Filter.Frequently,not_not] using hf)
  unfold lowEvent at hw
  push_neg at hw
  choose x hx hx' f hm hw using hw
  have ht := hφ.tendsto_atTop
  have hlarge := hn'.comp ht
  have hsmall : Tendsto (fun i => clockScale (V:=Fin (n (φ i))) (x i)*
      gap (G (φ i)) (exp (x i))) atTop (𝓝 0) := by
    have hu : Tendsto (fun i => (n (φ i):ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hlarge).inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => (hm i).tiny.le)
    letI : Nonempty (Fin (n (φ i))) := Fin.pos_iff_nonempty.mp (hn _)
    rw [Small.gap_bridge]
    exact mul_nonneg (by unfold clockScale; positivity)
      (gap_positive_general _ (exp_pos _)).le
  have hh' : RandomMark.Hosts (n ∘ φ) (fun i => G (φ i)) := by
    intro r η hη
    obtain ⟨ρ,hρ,hsp⟩ := hh r η hη
    exact ⟨ρ,hρ,ht.eventually hsp⟩
  have hr := hseq (n ∘ φ) (fun i => G (φ i)) x f (fun i => hn _) hlarge
    (fun i => hreg _) (ht.eventually hg) hh' (fun r => (hbad r).comp ht)
    (fun i => ⟨(hx i).le,hx' i⟩) (fun i => (hm i).norm) (fun i => (hm i).eigen) hsmall
  unfold rare at hr
  obtain ⟨i,hi⟩ := (hr.eventually (ge_mem_nhds hε)).exists
  exact not_lt.mpr hi (hw i)

theorem gradient_of_no_bad (hne : ∀ᶠ d in atTop, ¬ BadLimit d) : GradientLow :=
  gradient_of_sequence (gradient_sequence hne)
end
end Transition.Table
#print axioms Transition.Table.gradient_sequence
#print axioms Transition.Table.gradient_of_no_bad
