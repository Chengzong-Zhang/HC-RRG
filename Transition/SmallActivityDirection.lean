import Transition.SmallActivityAngle
import Transition.SmallActivityLarge
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

def rad (X : State G) := √(Q G u g X)
def dir (i : Fin n) (X : State G) := weightedField G u g i X / rad G u g X

theorem rad_nonneg (X : State G) : 0 ≤ rad G u g X := sqrt_nonneg _

theorem Q_eq (hu : ∀ i, 0 < u i) (X : State G) :
    Q G u g X = ∑ i, (weightedField G u g i X)^2 := by
  simp only [Q,mass,scaled_sq G u g hu]

theorem rad_sq (hu : ∀ i, 0 < u i) (X : State G) : rad G u g X ^ 2 = Q G u g X :=
  sq_sqrt (sum_nonneg fun i _ => mass_nonneg G u g X hu i)

theorem factor (hu : ∀ i, 0 < u i) (X : State G) (i : Fin n) :
    rad G u g X * dir G u g i X = weightedField G u g i X := by
  unfold dir
  by_cases hr : rad G u g X = 0
  · have h := single_le_sum (s:=univ)
      (fun j _ => sq_nonneg (weightedField G u g j X)) (mem_univ i)
    rw [← Q_eq G u g hu,← rad_sq G u g hu,hr] at h
    rw [hr,zero_mul]
    nlinarith
  rw [mul_div_cancel₀ _ hr]

theorem dir_sq (hu : ∀ i, 0 < u i) (X : State G) :
    (∑ i, dir G u g i X ^ 2) ≤ 1 := by
  simp only [dir,div_pow,← sum_div,rad_sq G u g hu,← Q_eq G u g hu]
  by_cases h : Q G u g X = 0
  · simp [h]
  rw [div_self h]

variable (W C : ℝ)
def light : Field G := fun i X => g i X * cos (angle W C (dir G u g i X))
def heavy : Field G := fun i X => g i X * sin (angle W C (dir G u g i X))

theorem legal (hg : Legal G g) : Legal G (light G u g W C) ∧ Legal G (heavy G u g W C) := by
  constructor <;> intro i X h <;> simp [light,heavy,hg _ _ h]

theorem squares (i : Fin n) (X : State G) :
    (light G u g W C i X)^2 + (heavy G u g W C i X)^2 = (g i X)^2 := by
  rw [light,heavy,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem energy :
    E G u (light G u g W C) + E G u (heavy G u g W C) = E G u g := by
  simp only [E,← sum_add_distrib,← mul_add,squares]

theorem zero_angle (hw : 0 < W) {x : ℝ} (hc : 0 ≤ C) (hx : C*|x| ≤ 1) :
    angle W C x = 0 := by
  have hh := log_nonpos (mul_nonneg hc (abs_nonneg x)) hx
  simp [angle,max_eq_right hh,min_eq_left hw.le]

theorem full_angle (hw : 0 < W) {x : ℝ} (hx : exp W ≤ C*|x|) :
    angle W C x = π/2 := by
  have hh : W ≤ log (C*|x|) := (le_log_iff_exp_le ((exp_pos W).trans_le hx)).mpr hx
  rw [angle,min_eq_right (hh.trans (le_max_left _ _)),div_self hw.ne',mul_one]

theorem weighted_light (hu : ∀ i, 0 < u i) (X : State G) (i : Fin n) :
    weightedField G u (light G u g W C) i X =
      rad G u g X * dir G u g i X * cos (angle W C (dir G u g i X)) := by
  rw [factor G u g hu]
  simp only [light,weightedField,mul_assoc]

theorem weighted_heavy (hu : ∀ i, 0 < u i) (X : State G) (i : Fin n) :
    weightedField G u (heavy G u g W C) i X =
      rad G u g X * dir G u g i X * sin (angle W C (dir G u g i X)) := by
  rw [factor G u g hu]
  simp only [heavy,weightedField,mul_assoc]
end
end Transition.Angle
#print axioms Transition.Angle.energy
