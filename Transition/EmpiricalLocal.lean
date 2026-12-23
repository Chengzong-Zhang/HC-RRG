import Transition.TiltResidualLimit
import Transition.SmallActivityMarks
import Transition.EmpiricalTest

namespace Transition.Empirical
open P8Hardcore Finset Local Part Small
noncomputable section
open Classical
set_option maxHeartbeats 2500000
attribute [local instance high] Small.stateFintype

variable {n d : ℕ} (G : Graph n)

theorem local_site_residual {z : ℝ} (hz : 0 < z) {k : ℕ}
    {ψ : Fin n → State G → ℝ} (hψ : IsLocalTest G k ψ)
    (j : Fin n) (X Y : State G) (hXY : Agree G X.val Y.val (max k 1) j) :
    residual (siteKernel G (fun _ => z)) ψ j X =
      residual (siteKernel G (fun _ => z)) ψ j Y := by
  have hrest (v : Fin n) (hv : Close G k j v) := hXY v (hv.mono (le_max_left _ _))
  have herase : Agree G (eraseState G X j).val (eraseState G Y j).val k j := by
    intro v hv
    by_cases h : v = j
    · subst v
      simp [eraseState]
    · simpa only [eraseState_mem_of_ne _ _ h] using hrest v hv
  have hav : Available G (eraseState G X j) j ↔ Available G (eraseState G Y j) j := by
    rw [available_after_clear, available_after_clear]
    have hs (v : Fin n) (h : G.Adj j v) := hXY v ((close_adj h).mono (le_max_right k 1))
    exact ⟨fun h v hv hv' => h v hv ((hs v hv).mpr hv'),
      fun h v hv hv' => h v hv ((hs v hv).mp hv')⟩
  have hfill : Agree G (occupyIfAvailable G X j).val (occupyIfAvailable G Y j).val k j := by
    intro v hv
    by_cases h : v = j
    · subst v
      rwa [occupyIfAvailable_mem, occupyIfAvailable_mem]
    · simpa only [occupyIfAvailable_mem_of_ne _ _ h] using hrest v hv
  have hs : step (siteKernel G (fun _ => z) j) (ψ j) X =
      step (siteKernel G (fun _ => z) j) (ψ j) Y := by
    rw [site_step_eq_common_coin G z hz, site_step_eq_common_coin G z hz,
      hψ j _ _ herase, hψ j _ _ hfill]
  exact congrArg₂ (· - ·) (hψ j _ _ hrest) hs

/-- A real hard-core single-site update changes at most a ball's worth of
root residuals, uniformly in the rest of the configuration. -/
theorem hardCore_residual_locality {z : ℝ} (hz : 0 < z) (hd : DegreeLE G d)
    {k : ℕ} {ψ : Fin n → State G → ℝ} (hψ : IsLocalTest G k ψ)
    (i : Fin n) (X Y : State G) (hXY : 0 < siteKernel G (fun _ => z) i X Y) :
    ∃ J : Finset (Fin n), J.card ≤ (d+1)^(max k 1) ∧ ∀ j ∉ J,
      residual (siteKernel G (fun _ => z)) ψ j X =
        residual (siteKernel G (fun _ => z)) ψ j Y := by
  have hf : Y ∈ siteFiber G i X := by
    by_contra h
    simp [siteKernel,h] at hXY
  have he : eraseState G Y i = eraseState G X i := by simpa [siteFiber] using hf
  refine ⟨Part.ball G (max k 1) i, Spread.ball_card G hd i _, fun j hj => ?_⟩
  apply local_site_residual G hz hψ j X Y
  intro v hv
  have hvi : v ≠ i := by
    rintro rfl
    exact hj (mem_filter.mpr ⟨mem_univ _,hv.symm⟩)
  rw [← eraseState_mem_of_ne G X hvi, ← eraseState_mem_of_ne G Y hvi, he]

theorem tilted_local_test_residual [Nonempty (Fin n)] {z : ℝ} (hz : 0 < z)
    (hd : DegreeLE G d) {k : ℕ} (ψ : Fin n → State G → ℝ) (hψ : IsLocalTest G k ψ)
    (F : State G → ℝ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hbound : ∀ i X, |ψ i X| ≤ M)
    (hF : normSq (law G z) F = 1)
    (he : birthEnergy G (fun _ => z) F ≤ E) :
    mean (law G z) (fun X => F X^2 *
      (averageResidual (siteKernel G (fun _ => z)) ψ X)^2) ≤
    8*M^2*(E+1)/Real.sqrt n + 8*M^2*((d+1)^(max k 1):ℕ)/n := by
  have h := tilted_gibbs_residual G hz ψ F hM hE hbound hF he
    ((d+1)^(max k 1)) (hardCore_residual_locality G hz hd hψ)
  simp only [Fintype.card_fin] at h
  exact h

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_local_test_residual
