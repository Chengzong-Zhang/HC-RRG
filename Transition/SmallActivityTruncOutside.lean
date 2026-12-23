import Transition.SmallActivityTruncate
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : ℕ)

variable (A : Finset (Fin n)) (L : Fin n → Fin n) (X : State G)
def point := ∑ i, ∑ j, kAt G u g R X i j
theorem point_mean : mean (hardCore G u) (point G u g R) = Kt G u g R :=
  (state_sum G u (kAt G u g R)).symm

theorem retained (htc : ∀ i j, together A L i j → Close G R i j) (hu : ∀ i, 0 < u i) :
    blockK G u g A L X ≤ point G u g R X + ∑ i, ∑ j, removedCost G u g A L X i j := by
  rw [inside_sum,point,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [kAt]
  by_cases hc : Close G R i j
  swap
  · rw [if_neg hc,if_neg (mt (htc i j) hc),zero_add]
    unfold removedCost
    split <;> positivity
  rw [if_pos hc]
  by_cases ht : together A L i j
  · simp [removedCost,ht]
  rw [if_neg ht]
  by_cases he : i = j
  · subst j
    have hp := hu i
    simp only [removedCost,SimpleGraph.irrefl,false_and,if_false,add_zero,polar,if_pos rfl,← sq]
    positivity
  by_cases ha : G.Adj i j
  · rw [polar,if_neg he,if_pos ha,removedCost,if_pos ⟨ha,ht⟩]
    exact neg_le_iff_add_nonneg.mp (neg_abs_le (adjProd G u g X i j))
  rw [polar,if_neg he,if_neg ha,removedCost,if_neg (fun h => ha h.1),add_zero,← sq]
  exact mul_nonneg (mul_nonneg (hu i).le (hu j).le) (sq_nonneg _)

theorem outside_bound (htc : ∀ i j, together A L i j → Close G R i j) {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) {τ : ℝ} (ht : 0 < τ) :
    blockK G u g A L X ≤ point G u g R X + crossTotal G u g A L X +
      1.05*d*(τ * Q G u g X + τ⁻¹ * U G u g A X) := by
  refine (Trunc.retained G u g R A L X htc hu).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    off_cost G u g A L X hu hu' ht i j))).trans ?_)
  simp only [sum_add_distrib]
  refine add_le_add le_rfl ((adj_mass G hd _ (Amp.charge_nonneg G u g A X hu ht)).trans_eq ?_)
  simp only [Amp.charge,← mul_sum,sum_add_distrib,Q,U]
  ring
end
end Transition.Trunc
#print axioms Transition.Trunc.outside_bound
