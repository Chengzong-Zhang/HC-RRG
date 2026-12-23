import Transition.SmallActivityLarge
namespace Transition.LowGradient
noncomputable section
open Classical Real P8Hardcore Local Finset
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)


theorem point_bound (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (χ : State G → ℝ) (g : Local.Field G) {C : ℝ}
    (hχ : ∀ X i, |birthGradient G χ i X| ≤ C)
    (X : State G) (i j : V) :
    commutator G u g χ X i j ≤ C^2 * (3*(u i*(g i X)^2) + diffTerm G u g i j X) := by
  have hp : 0 ≤ 3*(u i*(g i X)^2) + diffTerm G u g i j X :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hu i).le (sq_nonneg _)))
      (diff_nonneg _ _ _ hu _ _ _)
  unfold commutator
  split
  next h =>
    split
    next hj =>
      let Y := insertState G X j hj
      have hx : g i X*g i Y ≤ 2*(g i X)^2+(g i Y-g i X)^2 := by
        nlinarith only [sq_nonneg (g i Y-2*g i X),sq_nonneg (g i Y-g i X),sq_nonneg (g i X)]
      have h₁ := mul_le_mul_of_nonneg_left hx (mul_nonneg (hu i).le (hu j).le)
      have h₂ := mul_le_mul_of_nonneg_left (hu' j) (mul_nonneg (hu i).le (sq_nonneg (g i X)))
      have h₃ : u i*u j*g i X*g i Y ≤ 3*(u i*(g i X)^2) + diffTerm G u g i j X := by
        rw [diffTerm,if_pos h,birthGradient,dif_pos hj]
        unfold Y at *
        linarith only [h₁,h₂,mul_nonneg (hu i).le (sq_nonneg (g i X))]
      rw [mul_comm (C^2)]
      exact mul_le_mul h₃ ((sq_abs _).symm.le.trans
        (pow_le_pow_left₀ (abs_nonneg _) (hχ X j) 2)) (sq_nonneg _) hp
    exact mul_nonneg (sq_nonneg _) hp
  exact mul_nonneg (sq_nonneg _) hp

theorem comm_bound (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (χ : State G → ℝ) (g : Local.Field G) {C : ℝ}
    (hχ : ∀ X i, |birthGradient G χ i X| ≤ C) :
    fieldSum G u (commutator G u g χ) ≤ C^2 * (3*Fintype.card V*E G u g + H G u g) := by
  have hh : 3*Fintype.card V*E G u g = fieldSum G u (fun X i _ => 3*(u i*(g i X)^2)) := by
    simp only [fieldSum,sum_const,card_univ,nsmul_eq_mul,E,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hh]
  unfold H fieldSum mean
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  rw [← mul_add,mul_left_comm (C^2)]
  exact mul_le_mul_of_nonneg_left (point_bound G u hu hu' χ g hχ X i j) (hardCore_pos G u hu X).le

end
end Transition.LowGradient
#print axioms Transition.LowGradient.comm_bound
