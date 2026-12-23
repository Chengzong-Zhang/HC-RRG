import Transition.SmallActivityDirection
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

def turn (X : State G) (i j : Fin n) :=
  if hj : Available G X j then
    u j * rad G u g X * rad G u g (insertState G X j hj) *
      (dir G u g i X - dir G u g i (insertState G X j hj))^2
  else 0

def I := fieldSum G u (turn G u g)

theorem turn_nonneg (hu : ∀ i, 0 < u i) (X : State G) (i j : Fin n) :
    0 ≤ turn G u g X i j := by
  unfold turn
  split
  next hj =>
    exact mul_nonneg (mul_nonneg (mul_nonneg (hu j).le (rad_nonneg _ _ _ _))
      (rad_nonneg _ _ _ _)) (sq_nonneg _)
  exact le_rfl

theorem I_nonneg (hu : ∀ i, 0 < u i) : 0 ≤ I G u g := by
  unfold I fieldSum
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun X _ => ?_
  exact mul_nonneg (hardCore_pos G u hu X).le (turn_nonneg G u g hu X i j)

theorem I_eq : I G u g = mean (hardCore G u) (fun X =>
    ∑ j, if hj : Available G X j then
      u j * rad G u g X * rad G u g (insertState G X j hj) *
      (∑ i, (dir G u g i X - dir G u g i (insertState G X j hj))^2)
    else 0) := by
  rw [I,state_sum]
  refine sum_congr rfl fun X _ => ?_
  apply congrArg (hardCore G u X * ·)
  dsimp only
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Available G X j <;> simp [turn,hj,mul_sum]

theorem pair_scaled (hu : ∀ i, 0 < u i) (X Y : State G) (i j : Fin n) :
    u i*u j*(g i X - g i Y)^2 =
      u j*(weightedField G u g i X - weightedField G u g i Y)^2 := by
  rw [weightedField,weightedField,← mul_sub,mul_pow,sq_sqrt (hu i).le]
  ring

variable (W C : ℝ)
theorem gradient (hu : ∀ i, 0 < u i) (X : State G) (i j : Fin n) :
    u i*u j*(birthGradient G (light G u g W C i) j X)^2 +
    u i*u j*(birthGradient G (heavy G u g W C i) j X)^2 ≤
    u i*u j*(birthGradient G (g i) j X)^2 + penalty W * turn G u g X i j := by
  by_cases hj : Available G X j
  · let Y := insertState G X j hj
    simp only [turn,birthGradient,dif_pos hj,pair_scaled G u _ hu,
      weighted_light G u g W C hu,weighted_heavy G u g W C hu]
    rw [← factor G u g hu X i,← factor G u g hu Y i,← mul_add]
    refine (mul_le_mul_of_nonneg_left (kinetic W C _ _ (rad_nonneg G u g Y)
      (rad_nonneg G u g X) _ _) (hu j).le).trans_eq ?_
    unfold Y penalty
    ring
  simp [turn,birthGradient,hj]

theorem adj (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (X : State G) (i j : Fin n) :
    adjProd G u (light G u g W C) X i j + adjProd G u (heavy G u g W C) X i j ≤
    adjProd G u g X i j + 1.05*penalty W*(mass G u g X i + mass G u g X j) := by
  simp only [adjProd,scaled_prod G u _ hu,weighted_light G u g W C hu,
    weighted_heavy G u g W C hu]
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (dot W C (rad G u g X) (dir G u g i X)
    (dir G u g j X)) (by positivity)).trans ?_
  rw [mul_add,factor G u g hu,factor G u g hu,scaled_sq G u g hu,scaled_sq G u g hu]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (root_weight u hu hu' i j) (by positivity))
    (add_nonneg (mass_nonneg G u g X hu i) (mass_nonneg G u g X hu j))
end
end Transition.Angle
#print axioms Transition.Angle.gradient
#print axioms Transition.Angle.adj
