import Transition.SmallActivityProduct
import Transition.SmallActivityLogSum
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (A C : Finset (Fin n)) (u : Fin n → ℝ)

theorem loss_subadditive (hs : Separated G A C) (hu : ∀ k, 0 < u k)
    (f : State G → ℝ) : blockLoss G (hardCore G u) f (A ∪ C) ≤
      blockLoss G (hardCore G u) f A + blockLoss G (hardCore G u) f C := by
  let μ := hardCore G u
  let K := fiberK G μ
  let g Y := (f Y)^2
  let h := step (K C) g
  have hp (X) : 0 < μ X := hardCore_pos G u hu X
  have ha := fiber_kernel G μ A hp
  have hg (X) : 0 ≤ g X := sq_nonneg _
  have hh (X) : 0 ≤ h X :=
    sum_nonneg fun Y _ => mul_nonneg ((fiber_kernel G μ C hp).1 X Y) (hg Y)
  have hgh (X) : 0 < g X → 0 < h X := step_positive G μ C hp g hg X
  have hs' : Separated G C A := ⟨hs.1.symm,fun i hi j hj e => hs.2 j hj i hi e.symm⟩
  have he : step (K C) (step (K A) g) = step (K (A ∪ C)) g := by
    rw [union_comm]
    exact pair_conditional G C A hs' u hu g
  have he' : step (K A) h = step (K (A ∪ C)) g := pair_conditional G A C hs u hu g
  have hx : mean μ (fun X => discrepancy (step (K A) g X) (step (K A) h X)) ≤
      mean μ (fun X => discrepancy (g X) (h X)) := by
    refine le_trans ?_ (le_of_eq (mean_step ha (fiber_reversible G μ A) _))
    apply sum_le_sum
    intro X _
    exact mul_le_mul_of_nonneg_left (log_sum ⟨ha.1 X,ha.2 X⟩ hg hh hgh) (hp X).le
  have h1 : phiEnt μ g - phiEnt μ h = mean μ (fun X => discrepancy (g X) (h X)) :=
    fiber_log G μ C hp g
  have h2 : phiEnt μ (step (K A) g) - phiEnt μ (step (K C) (step (K A) g)) =
      mean μ (fun X => discrepancy (step (K A) g X) (step (K C) (step (K A) g) X)) :=
    fiber_log G μ C hp _
  rw [he] at h2
  rw [he',← h1,← h2] at hx
  simp only [blockLoss,← fiber_cond]
  change phiEnt μ g - phiEnt μ (step (K (A ∪ C)) g) ≤
    (phiEnt μ g - phiEnt μ (step (K A) g)) + (phiEnt μ g - phiEnt μ h)
  linarith only [hx]

end
end Transition.Local
#print axioms Transition.Local.loss_subadditive
