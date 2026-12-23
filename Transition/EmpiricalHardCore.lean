import Transition.EmpiricalDrift
import Transition.BarrierKernel

namespace Transition.Empirical
noncomputable section
open Classical Finset P8Hardcore

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {z : ℝ}

theorem average_residual_change {Ω : Type*} [Fintype Ω] {K : V → Ω → Ω → ℝ}
    {ψ : V → Ω → ℝ} {x y : Ω} {B : ℝ} (ha : ∀ i v, |residual K ψ i v| ≤ B)
    (J : Finset V) (hJ : ∀ i ∉ J, residual K ψ i x = residual K ψ i y) :
    |averageResidual K ψ x-averageResidual K ψ y| ≤
      2*B*(J.card:ℝ)/Fintype.card V := by
  unfold averageResidual
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)),← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_subset (subset_univ J) (fun i _ hi => sub_eq_zero.mpr (hJ i hi))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ J, 2*B := by
      refine sum_le_sum fun i _ => (abs_sub _ _).trans ?_
      linarith only [ha i x,ha i y]
    _ = _ := by simp [mul_comm]

theorem hardCore_tilt_residual_bound (hz : 0 < z) (ψ : V → State G → ℝ)
    (F : State G → ℝ) {B M D t : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (ht : 0 < t)
    (ha : ∀ i x, |residual (siteKernel G (fun _ => z)) ψ i x| ≤ B)
    (hA : ∀ x, |averageResidual (siteKernel G (fun _ => z)) ψ x| ≤ M)
    (hchange : ∀ i x y, 0 < siteKernel G (fun _ => z) i x y →
      |averageResidual (siteKernel G (fun _ => z)) ψ x -
       averageResidual (siteKernel G (fun _ => z)) ψ y| ≤ D) :
    mean (hardCore G (fun _ => z))
      (fun x => F x^2 * (averageResidual (siteKernel G (fun _ => z)) ψ x)^2) ≤
      (B*M/t) * (2*birthEnergy G (fun _ => z) F/(1+z)) / Fintype.card V +
        (2*B*M*t+B*D)*normSq (hardCore G (fun _ => z)) F := by
  have h := tilt_residual_bound (siteKernel G (fun _ => z)) ψ (hardCore G (fun _ => z)) F
    (fun x => (hardCore_pos G _ (fun _ => hz) x).le)
    (fun i => ⟨siteKernel_nonneg G _ (fun _ => hz) i,siteKernel_sum G _ (fun _ => hz) i⟩)
    (siteKernel_balance G _)
    (fun i => BarrierKernel.site_step_idempotent G _ (fun _ => hz) i (ψ i))
    hB hM ht ha hA hchange
  rwa [hardCore_resampling_energy G z F hz] at h

end
end Transition.Empirical

#print axioms Transition.Empirical.hardCore_tilt_residual_bound
