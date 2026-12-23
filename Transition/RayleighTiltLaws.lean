import Transition.RayleighTiltEnergy
import Transition.UpperGap

namespace Transition
open Classical P8Hardcore Real Finset Local Amp
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance high] Small.stateFintype

variable {n : ℕ} (G : Graph n)

theorem squared_tilt_eq (f : State G → ℝ) (b : ℝ)
    (hf : normSq (law G (exp b)) f = 1) (X : State G) :
    normalizedTilt (stateSize G) (fun x => (f x)^2) b X = law G (exp b) X * (f X)^2 := by
  change mean (hardCore G (fun _ => exp b)) (fun x => (f x)^2) = 1 at hf
  rw [mean_tilt] at hf
  have ht := (div_eq_iff (partition_tilt_pos G b).ne').mp hf
  rw [one_mul] at ht
  simp only [normalizedTilt, ht, law, hardCore, weight_exp, partition_tilt, div_mul_eq_mul_div]

theorem radial_sq_eq_gradient_weight (f : State G → ℝ) (b : ℝ) (X : State G) :
    Angle.rad G (fun _ => exp b) (birthGradient G f) X ^ 2 = exp b * gradientWeight G f X := by
  rw [Angle.rad_sq G _ _ (fun _ => exp_pos _) X]
  simp only [Q, mass, gradientWeight, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : Available G X i <;> simp [birthGradient, hi]

theorem gradient_tilt_eq (f : State G → ℝ) (b : ℝ) (X : State G)
    {γ : ℝ} (hγ : 0 < γ) (hD : birthEnergy G (fun _ => exp b) f = γ) :
    normalizedTilt (stateSize G) (gradientWeight G f) b X =
      law G (exp b) X * (Angle.rad G (fun _ => exp b) (birthGradient G f) X / sqrt γ)^2 := by
  rw [birth_tilt] at hD
  have he := (div_eq_iff (partition_tilt_pos G b).ne').mp hD
  have ht : tilt (stateSize G) (gradientWeight G f) b =
      γ * tilt (stateSize G) (fun _ => 1) b / exp b := by
    apply (eq_div_iff (exp_pos b).ne').mpr
    rw [mul_comm,he]
  simp only [normalizedTilt,ht,law,hardCore,weight_exp,partition_tilt,div_pow,
    sq_sqrt hγ.le,radial_sq_eq_gradient_weight]
  field_simp [(partition_tilt_pos G b).ne',hγ.ne',(exp_pos b).ne']
  <;> ring

theorem birth_eigen_of_heatBath [Nonempty (Fin n)] {z δ : ℝ} (hz : 0 < z)
    (f : State G → ℝ) (h : ∀ X, step (heatBath G z) f X = (1-δ)*f X) (X : State G) :
    negativeGenerator G (fun _ => z) f X = ((n:ℝ)*(1+z)*δ)*f X := by
  rw [clock G hz, h X, Fintype.card_fin]
  ring

end
end Transition

#print axioms Transition.squared_tilt_eq
#print axioms Transition.gradient_tilt_eq
#print axioms Transition.birth_eigen_of_heatBath
