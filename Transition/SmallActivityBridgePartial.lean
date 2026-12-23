import Transition.SmallActivityBridgeChangeMean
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
variable {T : SimpleGraph V}

theorem DrawLimit.partial_energy (h : DrawLimit G v g R p π φ ν)
    (hφ : Tendsto φ atTop atTop) (hl : Tendsto (v ∘ φ) atTop (𝓝 l))
    (hN : TreePorts T N) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hv : ∀ i, 0 < v i)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (hb : ∀ i s, Bounded B (draw (G i) (g i) (R i) (π i) s))
    (hbad : ∀ k, Tendsto (fun i => badRootFraction (G i) k) atTop (𝓝 0))
    (ht : T.Connected) {D : ℝ}
    (he : ∀ k, ∃ y : ℝ, y ≤ D ∧ Tendsto (fun i =>
      energyTransfer (G (φ i)) (fun _ => v (φ i)) (g (φ i)) (R (φ i)) k) atTop (𝓝 y))
    (S : Finset V) (hs : ∀ j ∈ S, o ≠ j ∧ ¬ T.Adj o j) :
    l^2 * (∫ x, changeSum N o S x ∂ν) ≤ D := by
  let q (j : V) : T.Walk o j := (ht o j).some
  let k := (∑ j ∈ S, (q j).length) + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hS (j) (hj : j ∈ S) : ∃ r : T.Walk o j, r.length ≤ k :=
    ⟨q j,(single_le_sum (f:=fun i => (q i).length) (fun i _ => Nat.zero_le _) hj).trans
      (Nat.le_succ _)⟩
  obtain ⟨y,hy,hy'⟩ := he k
  have ht' := hy'.add (((hl.pow 2).mul_const ((S.card:ℝ)*(2*B)^2)).mul ((hbad k).comp hφ))
  rw [mul_zero,add_zero] at ht'
  exact (le_of_tendsto_of_tendsto ((hl.pow 2).mul (h _ (change_continuous N o S))) ht'
    (Eventually.of_forall fun i => mean_change (hu _) hN (hπ _) hk hS hs
      (hv _) (hp _) (hR _) (hb _))).trans hy

end
end Transition.Table
#print axioms Transition.Table.DrawLimit.partial_energy