import Transition.SmallActivityBridgeFixedLaw
import Transition.SmallActivityBridgeSandwich
import Transition.SmallActivityBridgeMeasureExt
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
variable {T : SimpleGraph V} {μ : Measure (V → Bool)}

theorem positive_unit_ext [Countable V] {ρ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : ∀ f : (V → Bool) → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∫ x, f x ∂μ) = (∫ x, f x ∂ρ)) : μ = ρ := by
  apply unit_integral_ext
  intro f hf hb
  have hh := h (fun x => (1+f x)/2) ((continuous_const.add hf).div_const _)
    (fun x => by constructor <;> linarith only [abs_le.mp (hb x)])
  have hi {η : Measure (V → Bool)} [IsProbabilityMeasure η] : Integrable f η :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_div,integral_div,integral_add (integrable_const _) hi,
    integral_add (integrable_const _) hi] at hh
  simpa using (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp hh

theorem DrawLimit.spins_eq [Countable V] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : DrawLimit G v g R p π id ν)
    (hn : ∀ i, 0 < n i) (hu : ∀ i, Uniform (p i) (π i) o) (hp : ∀ i, IsProbability (p i))
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hl : FixedLaw n G v R N o μ) :
    ν.map spins = μ := by
  have hs := (spins_continuous (V:=V)).measurable
  letI := MeasureTheory.isProbabilityMeasure_map (μ:=ν) hs.aemeasurable
  apply positive_unit_ext
  intro f hf hb
  rw [integral_map hs.aemeasurable hf.measurable.aestronglyMeasurable]
  choose q r hq hr hq' hr' using fun i =>
    avg_sandwich (hn i) (hu i) (hp i) (g i) (v i) (R i) f
  have hl₁ := hl (fun i j => π i (q i j)) (fun i j => hπ i _) hq f hf hb
  have hl₂ := hl (fun i j => π i (r i j)) (fun i j => hπ i _) hr f hf hb
  simp_rw [← Small.stateFintype_eq] at hl₁ hl₂
  have H := tendsto_of_tendsto_of_tendsto_of_le_of_le hl₁ hl₂ hq' hr'
  exact tendsto_nhds_unique (h _ (hf.comp spins_continuous))
    H
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.spins_eq