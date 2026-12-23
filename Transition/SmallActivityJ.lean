import Transition.SmallActivityCancel
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)

variable (g : Field G)
theorem potential_sum (hu : ∀ i, 0 < u i) :
    (∑ i, V G u t (weightedField G u g i)) = potential G u t g := by
  simp only [V,potential,mean,Amp.Q,Amp.mass,Amp.scaled_sq G u g hu,mul_sum]
  rw [sum_comm]

theorem J_eq :
    Angle.J G u g f = ∑ i, Dir G u f (Angle.relative G u g f i) := by
  unfold Angle.J Dir mean
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_sum]
  apply congrArg (hardCore G u X * ·)
  dsimp only
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Available G X j
  · simp only [dif_pos hj,mul_sum]
    exact sum_congr rfl fun i _ => by rw [sub_sq_comm]
  simp [hj]

theorem J_identity (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) :
    Angle.J G u g f =
      (∑ i, birthEnergy G u (weightedField G u g i)) - potential G u t g := by
  rw [J_eq,← potential_sum G u t g hu,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← picone G u f t hu ht]
  have he : (fun X => f X * Angle.relative G u g f i X) = weightedField G u g i := by
    funext X
    exact mul_div_cancel₀ _ (hf X).ne'
  rw [he]

theorem J_upper {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) {α : ℝ} (ha : 0 ≤ α) (he : ∀ X, t X = α*log (f X ^ 2))
    {B : ℝ} (hB : 1 ≤ B) (hr : RatioUpper G f B) :
    Angle.J G u (birthGradient G f) f ≤
      (1.05*(2*d+1)+2*α*B) * birthEnergy G u f := by
  have hg : Legal G (birthGradient G f) := fun _ _ h => dif_neg h
  have hh := Amp.lower_bound G u (birthGradient G f) hd hu hu'
  have hcost := field_charge G u _ hd hu hu' hg
  have hc := cancellation G u f t hu hf ht he
  have hp := mul_le_mul_of_nonneg_left (remainder_bounds G u f hu hf hB hr).2
    (by positivity : 0 ≤ 2*α)
  rw [E_gradient] at hh hcost
  rw [J_identity G u f t _ hu hf ht]
  linarith only [hh,hcost,hc,hp,birthEnergy_nonneg G u hu f]
end
end Transition.Relative
#print axioms Transition.Relative.J_upper
