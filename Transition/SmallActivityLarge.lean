import Transition.SmallActivityYoung
import Transition.SmallActivityParameters
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

theorem E_nonnegative (hu : ∀ i, 0 < u i) : 0 ≤ E G u g := by
  rw [state_E]
  exact sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le
    (sum_nonneg fun i _ => mass_nonneg G u g X hu i)

theorem lower_polar (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (i j : Fin n) (X : State G) :
    (if i = j then mass G u g X i else 0) + diffTerm G u g i j X ≤
      polar G u g g X i j + 1.05/2 *
        (if G.Adj i j then mass G u g X i + mass G u g X j else 0) := by
  have hi := hu i
  by_cases he : i = j
  · subst j
    simp [mass,diffTerm,polar]
    nlinarith [mul_nonneg (sq_nonneg (u i)) (sq_nonneg (g i X))]
  by_cases ha : G.Adj i j
  · simp only [if_neg he,diffTerm,ha,not_true_eq_false,and_false,if_false,zero_add,polar,if_true]
    have hp := (neg_le_abs (adjProd G u g X i j)).trans
      (by simpa using prod_young G u g X hu hu' (τ:=1) zero_lt_one i j :
        |adjProd G u g X i j| ≤ 1.05/2 * (mass G u g X i + mass G u g X j))
    unfold adjProd at hp
    linarith
  simp [polar,diffTerm,he,ha,sq]

theorem lower_bound {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) :
    E G u g + H G u g ≤ K G u g + 1.05*d*E G u g := by
  have he : E G u g = fieldSum G u (fun X i j => if i = j then mass G u g X i else 0) := by
    rw [state_E,state_sum]
    simp [Q]
    rfl
  have hh : H G u g = fieldSum G u (fun X i j => diffTerm G u g i j X) := rfl
  refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (adj_cost G u g hd hu) (by norm_num : (0:ℝ) ≤ 1.05/2)).trans_eq (by ring)))
  rw [he,hh]
  simp only [K,fieldSum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  rw [mul_left_comm (1.05/2:ℝ),← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (lower_polar G u g hu hu' i j X) (hardCore_pos G u hu X).le
end
end Transition.Amp
#print axioms Transition.Amp.lower_bound
