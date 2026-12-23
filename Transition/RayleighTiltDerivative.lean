import Transition.RayleighTiltLaws

namespace Transition
open Classical P8Hardcore Real Finset Filter Local Amp
noncomputable section
set_option maxHeartbeats 3000000
attribute [local instance high] Small.stateFintype

variable {n : ℕ} [Nonempty (Fin n)] (G : Graph n)

theorem logInverseBirthGap_ae_square_tilts {d : ℕ} (hd : DegreeLE G d) :
    ∀ᵐ b : ℝ, ∃ F H : State G → ℝ,
      let μ := law G (exp b)
      normSq μ F = 1 ∧ normSq μ H = 1 ∧
      birthEnergy G (fun _ => exp b) F ≤ 1+exp b ∧
      birthEnergy G (fun _ => exp b) H ≤ exp b*(2*(d:ℝ)+1) ∧
      deriv (logInverseBirthGap G) b =
        mean (fun X => μ X * (F X)^2) (stateSize G) -
        mean (fun X => μ X * (H X)^2) (stateSize G) - 1 := by
  filter_upwards [logInverseBirthGap_ae G] with b hb
  let z := exp b
  let μ := law G z
  let δ := spectralGap μ (heatBath G z)
  let γ := (n:ℝ)*(1+z)*δ
  have hz : 0 < z := exp_pos _
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr inferInstance)
  have hclock : 0 < (n:ℝ)*(1+z) := by positivity
  have hγ : 0 < γ := mul_pos hclock (gap_positive_general G hz)
  have hupper : γ ≤ 1+z := by
    have hδ := gap_upper_general G hz (Classical.choice (inferInstance : Nonempty (Fin n)))
    rw [Fintype.card_fin] at hδ
    exact (mul_le_mul_of_nonneg_left hδ hclock.le).trans_eq (by field_simp [hn.ne'])
  obtain ⟨f,hm,hf,hdiri,he⟩ := normalized_gap_eigenfunction G hz
  change mean μ f = 0 at hm
  have hD : birthEnergy G (fun _ => z) f = γ := by
    rw [dirichlet_heatBath G z hz f,Fintype.card_fin] at hdiri
    exact ((div_eq_iff hclock.ne').mp hdiri).trans (mul_comm _ _)
  have hv : variance μ f = 1 := by
    simpa only [variance,hm,sub_zero,normSq] using hf
  have hnonconstant : ∃ x y, f x ≠ f y := by
    by_contra heq
    push_neg at heq
    have heq' : f = fun _ => f (emptyState G) := funext fun x => heq x _
    have hm' : mean μ (fun _ => f (emptyState G)) = f (emptyState G) := by
      simp only [mean,← sum_mul,μ,law,hardCore_sum G _ (fun _ => hz.le),one_mul]
    have hzero : f (emptyState G) = 0 := hm'.symm.trans (heq' ▸ hm)
    rw [heq',hzero] at hf
    simp [normSq,mean] at hf
  have hmin : δ = rayleigh G z f := by rw [rayleigh,hdiri,hv,div_one]
  let H := fun X => Angle.rad G (fun _ => z) (birthGradient G f) X / sqrt γ
  obtain ⟨hH,hHE⟩ := normalized_gradient_tilt_energy G hd hz hγ hupper f hf hD
    (birth_eigen_of_heatBath G hz f he)
  refine ⟨f,H,hf,hH,hD.trans_le hupper,hHE,?_⟩
  rw [← show normalizedTilt (stateSize G) (fun X => (f X)^2) b =
    (fun X => μ X*(f X)^2) from funext (squared_tilt_eq G f b hf)]
  rw [← show normalizedTilt (stateSize G) (gradientWeight G f) b =
    (fun X => μ X*(H X)^2) from funext fun X => gradient_tilt_eq G f b X hγ hD]
  rw [normalizedTilt_mean,normalizedTilt_mean]
  exact hb f hnonconstant hmin hm

end
end Transition

#print axioms Transition.logInverseBirthGap_ae_square_tilts
