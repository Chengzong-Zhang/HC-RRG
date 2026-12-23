import Transition.SmallActivityBridgeChangeMean
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
variable [Countable V] [IsProbabilityMeasure ν]

theorem closed_detector {A : Type} [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A]
    {s : Set A} (hs : IsClosed s) :
    ∃ f : A → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x, x ∈ s ↔ f x = 0 := by
  letI := TopologicalSpace.metrizableSpaceMetric A
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    exact ⟨fun _ => 1,continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ => by simp⟩
  refine ⟨fun x => min 1 (Metric.infDist x s),
    continuous_const.min (Metric.continuous_infDist_pt s),fun x =>
    ⟨le_min zero_le_one Metric.infDist_nonneg,min_le_left _ _⟩,?_⟩
  intro x
  rw [hs.mem_iff_infDist_zero h]
  exact ⟨fun he => by simp [he],fun he => by
    by_contra hh
    exact (lt_min zero_lt_one (lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hh))).ne' he⟩

theorem DrawLimit.closed (h : DrawLimit G v g R p π φ ν)
    (hφ : Tendsto φ atTop atTop) (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hv : ∀ i, 0 < v i)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (hbad : ∀ k, Tendsto (fun i => badRootFraction (G i) k) atTop (𝓝 0))
    {s : Set (Record V)} (hs : IsClosed s) (k : ℕ)
    (hg : ∀ i X a, goodRoot (G i) k (π i a o) →
      record (G i) (g i) (R i) (π i a) X ∈ s) : ∀ᵐ x ∂ν, x ∈ s := by
  obtain ⟨f,hf,hb,he⟩ := closed_detector hs
  have ht : (∫ x, f x ∂ν) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (h f hf) ((hbad k).comp hφ) (Eventually.of_forall ?_)
    intro i
    apply le_trans _ ((bad_error (hu (φ i)) (hv _) (hR _) k 1).trans (one_mul _)).le
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
      ((weights_probability (hv _) (hp _) (hR _)).1 a)
    dsimp only
    split
    next hh => exact ((he _).mp (hg _ _ _ hh)).le
    exact (hb _).2
  have hi : Integrable f ν := by
    refine (integrable_const (μ:=ν) (1:ℝ)).mono' hf.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1];exact (hb x).2
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => (hb x).1) hi).mp
    (ht.antisymm (integral_nonneg fun x => (hb x).1))
  exact hz.mono fun x hx => (he x).mpr hx
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.closed