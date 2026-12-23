import Transition.SmallActivityBridgeDrawLimit
import Transition.WeakSpectralGraph
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}
variable {C : ℝ}
section Finite

def Lower (G : Graph m) (C : ℝ) : Prop :=
  ∀ x : Fin m → ℝ, -(C * ∑ i, (x i)^2) ≤ ∑ i, ∑ j, x i*adjacencyEntry G i j*x j

def neighborProd (N : V → Fin d → V) (o : V) (F : V → Record V → ℝ) (x : Record V) :=
  ∑ j, F o x * F (N o j) x

def Descends (G : Graph m) (g : Field G) (R : State G → ℝ) (π : W → V → Fin m)
    (F : V → Record V → ℝ) :=
  ∃ Y : State G → Fin m → ℝ, ∀ s : State G × W, ∀ j,
    F j (draw G g R π s) = Y s.1 (π s.2 j)

theorem lower_draw (hG : Lower G C) (hπ : ∀ a, Covers N G (π a)) (hu : Uniform p π o)
    (hw : 0 < w) {F : V → Record V → ℝ} (hF : Descends G g R π F) :
    -(C * mean (weights G w R p) (fun s => (F o (draw G g R π s))^2)) ≤
      mean (weights G w R p) (fun s => neighborProd N o F (draw G g R π s)) := by
  obtain ⟨Y,hY⟩ := hF
  let E (X : State G) (i) := ∑ j, Y X i * adjacencyEntry G i j * Y X j
  have he (s : State G × W) :
      neighborProd N o F (draw G g R π s) = E s.1 (π s.2 o) := by
    unfold neighborProd E
    simp only [hY,← mul_sum,mul_assoc]
    rw [(hπ s.2).sum o (Y s.1)]
    simp only [rateAdj,mul_sum,mul_assoc]
  simp only [he,hY]
  rw [average_projected G w R hu E, average_projected G w R hu (fun X i => (Y X i)^2)]
  unfold mean
  rw [mul_sum,← sum_neg_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm,← mul_neg,← mul_div_assoc,← neg_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hG (Y X)) (Nat.cast_nonneg _))
    (mul_nonneg (sq_nonneg _) (hardCore_pos _ _ (fun _ => hw) _).le)

end Finite
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}

theorem DrawLimit.lower (h : DrawLimit G v g R p π φ ν)
    (hφ : Tendsto φ atTop atTop) (hG : ∀ᶠ i in atTop, Lower (G i) C)
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hu : ∀ i, Uniform (p i) (π i) o)
    (hv : ∀ i, 0 < v i) {F : V → Record V → ℝ} (hc : ∀ j, Continuous (F j))
    (hF : ∀ᶠ i in atTop, Descends (G i) (g i) (R i) (π i) F) :
    -(C * ∫ x, (F o x)^2 ∂ν) ≤ ∫ x, neighborProd N o F x ∂ν := by
  have he : Continuous (neighborProd N o F) := by
    unfold neighborProd
    exact continuous_finset_sum _ (fun j _ => (hc o).mul (hc _))
  refine le_of_tendsto_of_tendsto ((h _ ((hc o).pow 2)).const_mul C).neg (h _ he) ?_
  filter_upwards [hφ.eventually hG,hφ.eventually hF] with i hi hf
  exact lower_draw hi (hπ _) (hu _) (hv _) hf

theorem lower_whp (hd : 0 < d) (hL : 1 ≤ L d) :
    WithHighProbabilityDegree d (fun n G => DegreeLE G d → Lower G (WeakSpectral.cost d)) :=
  WeakSpectral.graph_lower_whp hd hL
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.lower
#print axioms Transition.Table.lower_whp