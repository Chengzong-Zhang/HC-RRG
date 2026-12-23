import Transition.RayleighWitness
import Transition.SmallActivityRadial
import Transition.SmallActivityNormalized

namespace Transition
open P8Hardcore Real Finset Local Amp
noncomputable section
open Classical
set_option maxHeartbeats 1700000
attribute [local instance high] Small.stateFintype

variable {n : ℕ} (G : Graph n)

private theorem diagonal_scalar (z : ℝ) (f : State G → ℝ) :
    diagonalBirthEnergy G (fun _ => z) f = (1+z)*birthEnergy G (fun _ => z) f := by
  rw [← E_gradient, state_E, mean_idx]
  unfold diagonalBirthEnergy mean Q mass
  simp only [mul_sum]
  exact sum_congr rfl fun X _ => sum_congr rfl fun i _ => by ring

private theorem adjacent_scalar_lower {d : ℕ} (hd : DegreeLE G d) {z : ℝ} (hz : 0 < z)
    (f : State G → ℝ) :
    -(z*(d:ℝ))*birthEnergy G (fun _ => z) f ≤ adjacentBirthEnergy G (fun _ => z) f := by
  let u : Fin n → ℝ := fun _ => z
  let g := birthGradient G f
  have hcost := adj_cost G u g hd (fun _ => hz)
  have hadj : -(z/2) * fieldSum G u (fun X i j =>
      if G.Adj i j then mass G u g X i + mass G u g X j else 0) ≤
        adjacentBirthEnergy G u f := by
    rw [state_sum, mean_idx]
    unfold adjacentBirthEnergy mean
    simp only [mul_sum]
    refine sum_le_sum fun X _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : G.Adj i j
    · simp only [if_pos hij, mass]
      change -(z/2) * (hardCore G u X * (z*(g i X)^2 + z*(g j X)^2)) ≤
        hardCore G u X * (z*z*(g i X*g j X))
      have h := mul_nonneg (hardCore_pos G u (fun _ => hz) X).le
        (mul_nonneg (sq_nonneg z) (sq_nonneg (g i X+g j X)))
      nlinarith only [h]
    · simp [hij]
  refine le_trans ?_ hadj
  rw [← E_gradient]
  have h := mul_le_mul_of_nonpos_left hcost (show -(z/2) ≤ 0 by linarith)
  convert h using 1 <;> ring

theorem normalized_gradient_tilt_energy [Nonempty (Fin n)] {d : ℕ} (hd : DegreeLE G d) {z γ : ℝ}
    (hz : 0 < z) (hγ : 0 < γ) (hupper : γ ≤ 1+z) (f : State G → ℝ)
    (hn : normSq (law G z) f = 1)
    (hD : birthEnergy G (fun _ => z) f = γ)
    (he : ∀ X, negativeGenerator G (fun _ => z) f X = γ*f X) :
    let F := fun X => Angle.rad G (fun _ => z) (birthGradient G f) X / sqrt γ
    normSq (law G z) F = 1 ∧
      birthEnergy G (fun _ => z) F ≤ z*(2*(d:ℝ)+1) := by
  let u : Fin n → ℝ := fun _ => z
  let g := birthGradient G f
  let R := Angle.rad G u g
  let c := (sqrt γ)⁻¹
  have hcsq : c^2 = γ⁻¹ := by dsimp [c]; rw [inv_pow, sq_sqrt hγ.le]
  have hlegal : Legal G g := fun _ _ h => dif_neg h
  have hH : H G u g = secondDifferenceEnergy G u f := by
    rw [state_H, mean_idx]
    rfl
  have hnorm : normSq (law G z) (negativeGenerator G u f) = γ^2 := by
    have he' : ∀ X, negativeGenerator G u f X = γ*f X := he
    unfold normSq mean
    simp only [he',mul_pow,mul_left_comm (law G z _),← mul_sum]
    change γ^2 * normSq (law G z) f = γ^2
    rw [hn,mul_one]
  have hboch := bochner_identity G u (fun _ => hz) f
  rw [hnorm,diagonal_scalar,← hH,hD] at hboch
  have hadj := adjacent_scalar_lower G hd hz f
  rw [hD] at hadj
  have hsecond : H G u g ≤ z*d*γ := by
    have h := mul_le_mul_of_nonneg_right hupper hγ.le
    nlinarith only [hboch,hadj,h]
  have hcharge := field_charge_of_ceiling G u g hd (fun _ => hz) hz.le (fun _ => le_rfl) hlegal
  rw [← Angle.radial_identity G u g (fun _ => hz),E_gradient,hD] at hcharge
  have hrad : birthEnergy G u R ≤ z*(2*(d:ℝ)+1)*γ := by
    linarith only [hcharge,hsecond,Angle.I_nonneg G u g (fun _ => hz)]
  have hnormR : normSq (law G z) R = γ := by
    change mean (hardCore G u) (fun X => R X ^ 2) = γ
    simp only [R,Angle.rad_sq G u g (fun _ => hz)]
    have heq := hD
    rw [← E_gradient, state_E, mean_idx] at heq
    exact heq
  change normSq (law G z) (fun X => R X / sqrt γ) = 1 ∧
    birthEnergy G u (fun X => R X / sqrt γ) ≤ z*(2*(d:ℝ)+1)
  have hc : (fun X => R X / sqrt γ) = fun X => c*(R X-0) := by
    funext X
    simp [c, div_eq_mul_inv, mul_comm]
  rw [hc,affine_birth,hcsq]
  constructor
  · simp only [sub_zero,normSq,mean,mul_pow,mul_left_comm (law G z _),← mul_sum]
    change c^2 * normSq (law G z) R = 1
    rw [hcsq,hnormR,inv_mul_cancel₀ hγ.ne']
  · exact (mul_le_mul_of_nonneg_left hrad (inv_nonneg.mpr hγ.le)).trans_eq (by
      rw [mul_left_comm,inv_mul_cancel₀ hγ.ne',mul_one])

end
end Transition

#print axioms Transition.normalized_gradient_tilt_energy
