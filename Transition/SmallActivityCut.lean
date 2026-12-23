import Transition.SmallActivitySub
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000

theorem tail_point {x m α : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hxm : 0 < x → 0 < m)
    (ha : 0 < α) :
    (log (1/α)-1) * (if m < α*x then x else 0) ≤ discrepancy x m - x + m := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [discrepancy,hm]
  have hp := hxm hx
  unfold discrepancy
  by_cases h : m < α*x
  · rw [if_pos h]
    have hdiv : 1/α < x/m := (div_lt_div_iff₀ ha hp).mpr (by linarith)
    have hl := log_le_log (by positivity) hdiv.le
    rw [log_div hx.ne' hp.ne'] at hl
    linarith only [mul_le_mul_of_nonneg_right hl hx.le,hm]
  · rw [if_neg h,mul_zero]
    have hl := log_le_sub_one_of_pos (div_pos hp hx)
    rw [log_div hp.ne' hx.ne'] at hl
    have he := mul_le_mul_of_nonneg_right hl hx.le
    rw [sub_mul (m/x),div_mul_cancel₀ _ hx.ne'] at he
    linarith only [he]

theorem tail_entropy {n : ℕ} (G : Graph n) (μ f : State G → ℝ) (hμ : ∀ X, 0 < μ X)
    (B : Finset (Fin n)) {α : ℝ} (ha : 0 < α) :
    (log (1/α)-1) * mean μ (fun X => if condSq G μ f B X < α*(f X)^2 then (f X)^2 else 0)
      ≤ blockLoss G μ f B := by
  let g X := (f X)^2
  let h := condSq G μ f B
  have he : step (fiberK G μ B) g = h := fiber_cond G μ B f
  have hm : mean μ h = mean μ g := by
    rw [← he]
    exact mean_step (fiber_kernel G μ B hμ) (fiber_reversible G μ B) _
  have hh : blockLoss G μ f B = mean μ (fun X => discrepancy (g X) (h X) - g X + h X) := by
    have h1 : blockLoss G μ f B = mean μ (fun X => discrepancy (g X) (h X)) := by
      change phiEnt μ g - phiEnt μ h = mean μ _
      rw [← he]
      exact fiber_log G μ B hμ g
    rw [h1]
    simp only [mean,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    unfold mean at hm
    rw [hm,sub_add_cancel]
  rw [hh,mean,mean,mul_sum]
  apply sum_le_sum
  intro X _
  rw [mul_left_comm (log _ - 1)]
  refine mul_le_mul_of_nonneg_left (tail_point (sq_nonneg _) (cond_nonneg G μ hμ f B X) ?_ ha) (hμ X).le
  rw [show condSq G μ f B X = step (fiberK G μ B) g X from (congrFun he X).symm]
  exact step_positive G μ B hμ g (fun _ => sq_nonneg _) X

end
end Transition.Local
#print axioms Transition.Local.tail_entropy
