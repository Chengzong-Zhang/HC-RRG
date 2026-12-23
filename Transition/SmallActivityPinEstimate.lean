import Transition.SmallActivityRestore
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)
  (u : Fin n → ℝ) (f : State G → ℝ)

theorem restore_death (Z : State (Residual G B X)) :
    death G B f (restore G B X Z) =
      ∑ i, deathAt (Residual G B X) (f ∘ restore G B X) i Z := by
  let Y := restore G B X Z
  have hsub : freeSet G B X ⊆ B := filter_subset _ _
  unfold death
  rw [← sum_subset hsub (fun i hi h => by
    unfold deathAt
    rw [eraseState_of_absent G i _ (restore_forced G B X Z hi h),sub_self,zero_pow (by decide : 2 ≠ 0)])]
  rw [← sum_attach]
  exact sum_congr rfl fun i _ => by simp only [deathAt,Function.comp_apply,restore_erase]

theorem restore_energy (hu : ∀ i, 0 < u i) :
    mean (fiberK G (hardCore G u) B X) (death G B f) =
      birthEnergy (Residual G B X) (fun i => u i.val) (f ∘ restore G B X) := by
  rw [restore_mean G B X u hu,← death_eq (Residual G B X) (fun i => u i.val) (fun i => hu i.val)]
  simp only [mean,Function.comp_apply,restore_death,mul_sum]
  rw [sum_comm]

theorem restore_entropy (hu : ∀ i, 0 < u i) :
    phiEnt (fiberK G (hardCore G u) B X) (fun Y => (f Y)^2) =
      @phiEnt _ (Small.stateFintype (Residual G B X))
        (hardCore (Residual G B X) (fun i => u i.val))
        (fun Z => ((f ∘ restore G B X) Z)^2) := by
  exact congrArg₂ (fun m v : ℝ => v - m * Real.log m)
    (restore_mean G B X u hu (fun Y => (f Y)^2))
    (restore_mean G B X u hu (fun Y => (f Y)^2 * Real.log ((f Y)^2)))

theorem induced_residual :
    Residual G B X = (G.comap (fun i : ↥B => i.val)).comap
      (fun j : ↥(freeSet G B X) => (⟨j.val,(mem_filter.mp j.property).1⟩ : ↥B)) := rfl

theorem residual_cycle (hs : SingleCycle (G.comap (fun i : ↥B => i.val))) :
    SingleCycle (Residual G B X) := by
  rw [induced_residual]
  exact cycle_comap _ _ (fun i j h => Subtype.ext (congrArg (fun z : ↥B => z.val) h)) hs

theorem conditional_lsi {d : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hl : UniformLSI d a C)
    (hd : DegreeLE G d) (hs : SingleCycle (G.comap (fun i : ↥B => i.val)))
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    blockLoss G (hardCore G u) f B ≤ C * birthEnergy G u f := by
  have hp (i) := ha.trans_le (hu i).1
  have hμ (Y) := hardCore_pos G u hp Y
  have hcost : mean (hardCore G u) (death G B f) ≤ birthEnergy G u f := by
    rw [← sum_siteCost G u f hp]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun i _ _ => siteCost_nonneg G u f hp i))
    simp only [death,siteCost,mean,mul_sum]
    rw [sum_comm]
  have hc : 0 ≤ C → blockLoss G (hardCore G u) f B ≤ C * birthEnergy G u f := by
    intro hC
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hC)
    rw [fiber_loss G _ B hμ,← mean_step (fiber_kernel G _ B hμ) (fiber_reversible G _ B) (death G B f)]
    rw [mean,mean,mul_sum]
    apply sum_le_sum
    intro Y _
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (hμ Y).le
    change phiEnt _ _ ≤ C * mean (fiberK G (hardCore G u) B Y) (death G B f)
    rw [restore_entropy G B Y u f hp,restore_energy G B Y u f hp]
    exact hl _ _ (degree_comap G _ Subtype.val_injective hd) (residual_cycle G B Y hs)
      (fun i => u i.val) (fun i => hu i.val) (f ∘ restore G B Y)
  exact hc hC

end
end Transition.Local
#print axioms Transition.Local.conditional_lsi
