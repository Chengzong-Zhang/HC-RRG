import Transition.SmallActivityRadial
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

variable (f : State G → ℝ)

def relative (i : Fin n) (X : State G) := weightedField G u g i X / f X
def relMass (X : State G) := ∑ i, relative G u g f i X ^ 2

def J := mean (hardCore G u) (fun X =>
    ∑ j, if hj : Available G X j then
      u j * f X * f (insertState G X j hj) *
        (∑ i, (relative G u g f i X - relative G u g f i (insertState G X j hj))^2)
    else 0)

theorem envelope (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (X : State G) :
    rad G u g X = f X * √(relMass G u g f X) := by
  simp only [relMass,relative,div_pow,← sum_div,← Q_eq G u g hu]
  rw [sqrt_div (show 0 ≤ Q G u g X from sum_nonneg fun i _ => mass_nonneg G u g X hu i),
    sqrt_sq (hf X).le,mul_div_cancel₀ _ (hf X).ne']
  rfl

theorem relative_metric (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (X Y : State G) :
    rad G u g X * rad G u g Y * (∑ i, (dir G u g i X - dir G u g i Y)^2) ≤
    f X * f Y * (∑ i, (relative G u g f i X - relative G u g f i Y)^2) := by
  simp only [relative,div_eq_inv_mul]
  rw [scale_metric G u g hu X Y (f X)⁻¹ (f Y)⁻¹]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
    (mul_pos (hf X) (hf Y)).le)
  have hx := (hf X).ne'
  have hy := (hf Y).ne'
  field_simp

theorem I_le_J (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) : I G u g ≤ J G u g f := by
  rw [I_eq,J]
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  dsimp only
  refine sum_le_sum fun j _ => ?_
  by_cases hj : Available G X j
  · rw [dif_pos hj,dif_pos hj]
    simp only [mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (relative_metric G u g f hu hf X (insertState G X j hj)) (hu j).le
  simp [hj]

theorem mean_relMass (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) :
    mean (fun X => (f X)^2 * hardCore G u X) (relMass G u g f) = E G u g := by
  rw [state_E]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [mul_comm ((f X)^2),mul_assoc]
  refine congrArg _ ?_
  rw [← rad_sq G u g hu,envelope G u g f hu hf,mul_pow,sq_sqrt]
  exact sum_nonneg fun _ _ => sq_nonneg _
end
end Transition.Angle
#print axioms Transition.Angle.I_le_J
#print axioms Transition.Angle.mean_relMass
