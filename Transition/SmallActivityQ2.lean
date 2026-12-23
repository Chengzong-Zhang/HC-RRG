import Transition.SmallActivityJ
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)


variable (g : Field G)
open Angle Amp

def rootMass (X : State G) := √(relMass G u g f X)

theorem root_picone (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) :
    birthEnergy G u (fun X => f X * rootMass G u f g X) - potential G u t g =
      Dir G u f (rootMass G u f g) := by
  have he : V G u t (fun X => f X * rootMass G u f g X) = potential G u t g := by
    unfold V rootMass potential
    simp_rw [← envelope G u g f hu hf,rad_sq G u g hu]
  rw [← he]
  exact picone G u f t hu ht _

theorem root_dir (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) : Dir G u f (rootMass G u f g) ≤ J G u g f := by
  rw [← root_picone G u f t g hu hf ht, J_identity G u f t g hu hf ht,
    ← radial_identity G u g hu, show (fun X => f X * rootMass G u f g X) = rad G u g from
      (funext (envelope G u g f hu hf)).symm]
  exact sub_le_sub_right (le_add_of_nonneg_right (I_nonneg G u g hu)) _

theorem root_upper (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) {M : ℝ} (hM : ∀ X, t X ≤ M) :
    birthEnergy G u (fun X => f X * rootMass G u f g X) ≤
      M * E G u g + J G u g f := by
  have he : potential G u t g ≤ M * E G u g := by
    rw [state_E,potential]
    unfold mean
    rw [mul_sum]
    refine sum_le_sum fun X _ => ?_
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM X)
      (sum_nonneg fun i _ => mass_nonneg G u g X hu i)) (hardCore_pos G u hu X).le
  linarith only [he,root_picone G u f t g hu hf ht,root_dir G u f t g hu hf ht]

theorem edge_Q {x y B a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : y/x ≤ B) :
    a^2 * (y-x)^2 ≤ 2*(y*b-x*a)^2 + 2*B*(x*y*(b-a)^2) := by
  have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp hr)
    (mul_nonneg hy.le (sq_nonneg (b-a)))
  linarith only [sq_nonneg ((y*b-x*a)+y*(b-a)),hp]

theorem second_moment (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    {B : ℝ} (hr : RatioUpper G f B) :
    mean (fun X => f X^2 * hardCore G u X)
      (fun X => (relMass G u (birthGradient G f) f X)^2) ≤
      2 * birthEnergy G u (fun X => f X * rootMass G u f (birthGradient G f) X) +
        2*B * Dir G u f (rootMass G u f (birthGradient G f)) := by
  let v := rootMass G u f (birthGradient G f)
  have e (X) : (f X)^2 * (relMass G u (birthGradient G f) f X)^2 =
      v X ^ 2 * Q G u (birthGradient G f) X := by
    rw [← rad_sq G u _ hu,envelope G u _ f hu hf,mul_pow]
    unfold v rootMass
    rw [sq_sqrt (show 0 ≤ relMass G u (birthGradient G f) f X from
      sum_nonneg fun _ _ => sq_nonneg _)]
    ring
  have e' (μ q : State G → ℝ) : mean μ q = @mean _ (Small.stateFintype G) μ q :=
    congrArg (fun S => @mean _ S μ q) (Small.stateFintype_eq G)
  rw [Dir,mean_idx,e']
  unfold mean birthEnergy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  dsimp only
  rw [mul_comm ((f X)^2),mul_assoc,e X,mul_left_comm (2:ℝ),mul_left_comm (2*B),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  rw [Q,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Available G X i
  · simp only [mass,birthGradient,dif_pos hi]
    have hh := mul_le_mul_of_nonneg_left
      (edge_Q (a:=v X) (b:=v (insertState G X i hi)) (hf X) (hf _) (hr X i hi)) (hu i).le
    unfold v at *
    linarith only [hh]
  simp [hi,mass,birthGradient]
end
end Transition.Relative

#print axioms Transition.Relative.root_upper
#print axioms Transition.Relative.second_moment