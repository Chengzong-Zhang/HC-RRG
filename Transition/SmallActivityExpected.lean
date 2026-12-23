import Transition.SmallActivityMarkedSeries
import Transition.SmallActivityAdjCost
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part
variable (R : ℕ) (α : ℝ)

theorem mean_label (hu : ∀ i, 0 < u i) (i : Fin n) :
    mean (hardCore G u) (labelMean G u g (ball G R) i) =
      mean (hardCore G u) (fun X => mass G u g X i) := by
  rw [labelMean,← fiber_cond,mean_step (fiber_kernel G _ _ (hardCore_pos G u hu))
    (fiber_reversible G _ _)]
  simp only [scaled_sq G u g hu,mass]

theorem mean_marked (hw : 0 < W) (ha : 0 < α) (hu : ∀ i, 0 < u i) (S : Finset ℤ) :
    α * (1-exp (-2*W)) *
      (∑ k ∈ S, mean (hardCore G u) (fun X => (level W k)^2 * (marks G u g W R α k X).card)) ≤
      E G u g := by
  have hm : E G u g = ∑ i, mean (hardCore G u) (labelMean G u g (ball G R) i) := by
    rw [state_E]
    simp only [mean_label G u g R hu]
    simp only [mean,Q,mul_sum]
    rw [sum_comm]
  rw [hm]
  unfold mean
  rw [sum_comm,sum_comm (s:=univ) (t:=univ),mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (marked_sum G u g W R α hw ha hu X S)
    (hardCore_pos G u hu X).le
end
end Transition.Amp
#print axioms Transition.Amp.mean_marked
