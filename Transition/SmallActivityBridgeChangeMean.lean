import Transition.SmallActivityBridgeChange
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}
variable {T : SimpleGraph V} {S : Finset V} {k : ℕ}

theorem bad_error (hu : Uniform p π o)
    (hw : 0 < w) (hR : normSq (hardCore G (fun _ => w)) R = 1) (k : ℕ) (C : ℝ) :
    mean (weights G w R p) (fun s => if goodRoot G k (π s.2 o) then 0 else C) =
      C * badRootFraction G k := by
  rw [average_projected G w R hu (fun _ i => if goodRoot G k i then 0 else C)]
  have h₁ : (∑ i, if goodRoot G k i then 0 else C) =
      ((univ.filter fun i => ¬goodRoot G k i).card:ℝ) * C := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : goodRoot G k i <;> simp [hi]
  have h₂ := (tilt_probability hw hR).2
  simp only [mean,h₁,← sum_mul,h₂,one_mul,badRootFraction]
  ring

theorem mean_change (hu : Uniform p π o) (hN : TreePorts T N) (hπ : ∀ a, Covers N G (π a))
    (hk : 1 ≤ k) (hS : ∀ j ∈ S, ∃ q : T.Walk o j, q.length ≤ k)
    (hs : ∀ j ∈ S, o ≠ j ∧ ¬ T.Adj o j)
    (hw : 0 < w) (hp : IsProbability p) (hR : normSq (hardCore G (fun _ => w)) R = 1)
    (hb : ∀ s, Bounded B (draw G g R π s)) :
    w^2 * mean (weights G w R p) (fun s => changeSum N o S (draw G g R π s)) ≤
      energyTransfer G (fun _ => w) g R k +
        w^2 * (S.card * (2*B)^2) * badRootFraction G k := by
  rw [energyTransfer,← average_projected G w R hu
    (fun X i => ∑ j, rootedDiff G (fun _ => w) g R k X i j),
    ← bad_error hu hw hR k (w^2 * (S.card * (2*B)^2))]
  unfold mean
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((weights_probability hw hp hR).1 s)
  dsimp only
  by_cases hr : goodRoot G k (π s.2 o)
  · rw [if_pos hr,add_zero]
    exact change_good hN (hπ s.2) hk hS hs hr g R w s.1
  rw [if_neg hr]
  refine (mul_le_mul_of_nonneg_left (change_bound N o S (hb s)) (sq_nonneg w)).trans
    (le_add_of_nonneg_left (sum_nonneg fun j _ => ?_))
  unfold rootedDiff
  split_ifs <;> positivity
end
end Transition.Table
#print axioms Transition.Table.mean_change