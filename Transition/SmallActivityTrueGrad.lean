import Transition.SmallActivityNormalized
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

def normalized (f : State G → ℝ) :=
  scale G (birthGradient G f) (1/√(birthEnergy G u f))

theorem normalized_gradient (hu : ∀ i, 0 < u i)
    (f : State G → ℝ) (hf : ∀ X, 0 < f X) (ha : 0 < birthEnergy G u f) :
    Legal G (normalized G u f) ∧ E G u (normalized G u f) = 1 ∧
    (∀ X, rad G u (normalized G u f) X =
      f X * √(relMass G u (birthGradient G f) f X / birthEnergy G u f)) ∧
    birthEnergy G u (rad G u (normalized G u f)) =
      birthEnergy G u (fun X => f X * √(relMass G u (birthGradient G f) f X)) /
        birthEnergy G u f ∧
    I G u (normalized G u f) ≤ J G u (birthGradient G f) f / birthEnergy G u f ∧
    (∀ T, trunc G u (normalized G u f) T =
      trunc G u (birthGradient G f) T / birthEnergy G u f) := by
  unfold normalized
  have hs : (1/√(birthEnergy G u f))^2 = 1 / birthEnergy G u f := by
    rw [div_pow,one_pow,sq_sqrt ha.le]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i X hi
    simp [scale,birthGradient,hi]
  · rw [scale_E,hs,E_gradient,one_div,inv_mul_cancel₀ ha.ne']
  · intro X
    rw [scale_rad,abs_of_pos (by positivity : 0 < 1/√(birthEnergy G u f)),
      envelope G u _ f hu hf,sqrt_div (show 0 ≤ relMass G u (birthGradient G f) f X from
        sum_nonneg fun _ _ => sq_nonneg _)]
    ring
  · rw [scale_rad_D,hs,show rad G u (birthGradient G f) =
      fun X => f X * √(relMass G u (birthGradient G f) f X) from
        funext (envelope G u _ f hu hf)]
    ring
  · rw [scale_I G u _ _ hu,hs,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (I_le_J G u _ f hu hf) ha.le
  intro T
  rw [scale_trunc,hs]
  ring
end
end Transition.Angle
#print axioms Transition.Angle.normalized_gradient
