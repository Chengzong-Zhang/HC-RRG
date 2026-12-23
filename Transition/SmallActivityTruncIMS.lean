import Transition.SmallActivityTruncate
import Transition.SmallActivityIMS
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : ℕ)

variable (W : ℝ)
theorem band_K {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    (∑ k ∈ active G u g W, Kt G u (band G u g W k) R) ≤ Kt G u g R +
      penalty W * Ht G u g R + 1.05 * penalty W * (2 * (d:ℝ) * E G u g) := by
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (adj_cost G u g hd hu) (by positivity)))
  unfold Kt Ht fieldSum
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,mul_left_comm (penalty W),mul_left_comm (1.05 * penalty W),
    ← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  by_cases hc : Close G R i j
  · simp only [kAt,hAt,if_pos hc]
    exact band_polar G u g W hu hu' i j X
  simp only [kAt,hAt,if_neg hc,sum_const_zero,mul_zero,zero_add]
  have hi := mass_nonneg G u g X hu i
  have hj := mass_nonneg G u g X hu j
  split <;> positivity

theorem df_ims {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    (∑ k ∈ active G u g W, E G u (band G u g W k)) = E G u g ∧
    (∑ k ∈ active G u g W, Kt G u (band G u g W k) R) ≤ Kt G u g R +
      (π^2*(1+2.1*d)/W^2) * (Ht G u g R + E G u g) := by
  refine ⟨band_E G u g W,(Trunc.band_K G u g R W hd hu hu').trans ?_⟩
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  have hE := E_nonnegative G u g hu
  have hh := Ht_nn G u g R hu
  rw [show π^2*(1+2.1*d)/W^2 = penalty W * (1+2.1*d) by unfold penalty; ring]
  linarith [mul_nonneg hp hE,mul_nonneg (mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) d)) hh]
end
end Transition.Trunc
#print axioms Transition.Trunc.df_ims
