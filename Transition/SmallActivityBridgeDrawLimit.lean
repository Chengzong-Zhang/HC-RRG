import Transition.SmallActivityBridgeSampling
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

def DrawLimit (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) (g : ∀ i, Field (G i))
    (R : ∀ i, State (G i) → ℝ) (p : ∀ i, W i → ℝ) (π : ∀ i, W i → V → Fin (n i))
    (φ : ℕ → ℕ) (ν : Measure (Record V)) :=
  Weak (fun i => weights (G i) (v i) (R i) (p i))
    (fun i => draw (G i) (g i) (R i) (π i)) φ ν

theorem draw_subseq [Countable V] {M a : ℝ} (ha : 0 < a) (hv : ∀ i, a ≤ v i)
    (hM : 0 ≤ M) (hf : ∀ i, Diffuse (G i) (fun _ => v i) (g i) (R i) M)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (hp : ∀ i, IsProbability (p i)) (π : ∀ i, W i → V → Fin (n i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (Record V), IsProbabilityMeasure ν ∧
      (∀ᵐ y ∂ν, Bounded (Real.sqrt (M/a)) y) ∧ DrawLimit G v g R p π φ ν :=
  marked_subseq _ (fun i => weights_probability (ha.trans_le (hv i)) (hp i) (hR i)) _
    (Real.sqrt_nonneg _) (fun i s => record_bound (G i) ha (hv i) _ _ hM (hf i) (π i s.2) s.1)

theorem DrawLimit.root (h : DrawLimit G v g R p π φ ν)
    (hl : Tendsto (v ∘ φ) atTop (𝓝 l))
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hu : ∀ i, Uniform (p i) (π i) o)
    {M : ℝ} (hf : ∀ i, Diffuse (G i) (fun _ => v i) (g i) (R i) M)
    (hv : ∀ i, 0 < v i) (hn : ∀ i, 0 < n i) :
    Tendsto (fun i => E (G (φ i)) (fun _ => v (φ i)) (g (φ i))) atTop
      (𝓝 (l * ∫ y, square o y ∂ν)) ∧
    Tendsto (fun i => adjacencyTransfer (G (φ i)) (fun _ => v (φ i)) (g (φ i)) (R (φ i)))
      atTop (𝓝 (l^2 * ∫ y, adjacent N o y ∂ν)) := by
  have hs : Continuous (square o) := by unfold square;fun_prop
  have ha : Continuous (adjacent N o) := by unfold adjacent;fun_prop
  exact ⟨(hl.mul (h _ hs)).congr fun i => mean_square (hu _) (hf _) (hv _) (hn _),
    ((hl.pow 2).mul (h _ ha)).congr fun i => mean_adjacent (hu _) (hπ _)⟩
end
end Transition.Table
#print axioms Transition.Table.draw_subseq
#print axioms Transition.Table.DrawLimit.root