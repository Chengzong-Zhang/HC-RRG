import Transition.SmallActivityRelative
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

def scale (c : ℝ) : Field G := fun i X => c * g i X

variable (c : ℝ)
theorem scale_Q (X : State G) : Q G u (scale G g c) X = c^2 * Q G u g X := by
  simp only [Q,mass,scale,mul_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem scale_rad (X : State G) :
    rad G u (scale G g c) X = |c| * rad G u g X := by
  rw [rad,scale_Q,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,rad]

theorem scale_E : E G u (scale G g c) = c^2 * E G u g := by
  rw [state_E,state_E,mean,mean,mul_sum]
  exact sum_congr rfl fun X _ => by rw [scale_Q,mul_left_comm]

theorem scale_D (f : State G → ℝ) :
    birthEnergy G u (fun X => c * f X) = c^2 * birthEnergy G u f := by
  simp only [birthEnergy,mul_sum]
  refine sum_congr rfl fun X _ => sum_congr rfl fun j _ => ?_
  by_cases h : Available G X j <;> simp [h,← mul_sub,mul_pow] <;> ring

theorem scale_rad_D :
    birthEnergy G u (rad G u (scale G g c)) = c^2 * birthEnergy G u (rad G u g) := by
  rw [show rad G u (scale G g c) = fun X => |c| * rad G u g X from funext (scale_rad G u g c),
    scale_D,sq_abs]

theorem scale_I (hu : ∀ i, 0 < u i) :
    I G u (scale G g c) = c^2 * I G u g := by
  have he (i) : weightedField G u (scale G g c) i = fun X => c * weightedField G u g i X := by
    funext X
    rw [weightedField,weightedField,scale,mul_left_comm]
  have h := radial_identity G u (scale G g c) hu
  simp only [scale_rad_D,he,scale_D,← mul_sum,← radial_identity G u g hu] at h
  linarith

theorem scale_masked (P : Fin n → Fin n → Prop) :
    masked G u (scale G g c) P = c^2 * masked G u g P := by
  simp only [masked,fieldSum,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  have he : birthGradient G (scale G g c i) j X = c * birthGradient G (g i) j X := by
    by_cases h : Available G X j <;> simp [birthGradient,h,scale,mul_sub]
  simp only [mask,polar,he]
  unfold scale
  split_ifs <;> ring

theorem scale_trunc (T : Option ℕ) : trunc G u (scale G g c) T = c^2 * trunc G u g T := by
  rw [trunc_eq,trunc_eq,scale_masked]
end
end Transition.Angle
#print axioms Transition.Angle.scale_I
#print axioms Transition.Angle.scale_trunc
