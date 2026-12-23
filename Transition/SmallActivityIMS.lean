import Transition.SmallActivityKinetic
import Transition.SmallActivityAdjCost
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

theorem band_K {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    (∑ k ∈ active G u g W, K G u (band G u g W k)) ≤ K G u g +
      penalty W * H G u g + 1.05 * penalty W * (2 * (d:ℝ) * E G u g) := by
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (adj_cost G u g hd hu) (by positivity)))
  unfold K H fieldSum mean
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,mul_left_comm (penalty W),mul_left_comm (1.05 * penalty W),
    ← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (band_polar G u g W hu hu' i j X) (hardCore_pos G u hu X).le

theorem df_ims {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    (∑ k ∈ active G u g W, E G u (band G u g W k)) = E G u g ∧
    (∑ k ∈ active G u g W, K G u (band G u g W k)) ≤ K G u g +
      (π^2*(1+2.1*d)/W^2) * (H G u g + E G u g) := by
  refine ⟨band_E G u g W,(band_K G u g W hd hu hu').trans ?_⟩
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  have hE : 0 ≤ E G u g := sum_nonneg fun i _ => sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le (mul_nonneg (hu i).le (sq_nonneg _))
  have hh := H_nonneg G u g hu
  rw [show π^2*(1+2.1*d)/W^2 = penalty W * (1+2.1*d) by unfold penalty; ring]
  linarith [mul_nonneg hp hE,mul_nonneg (mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) d)) hh]
end
end Transition.Amp
#print axioms Transition.Amp.df_ims
