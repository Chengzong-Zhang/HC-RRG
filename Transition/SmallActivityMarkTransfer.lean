import Transition.SmallActivityMarks
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

def edgeMark (k : ℕ) (X : State G) (i j : Fin n) :=
  if Close G k i j ∧ i ≠ j ∧ ¬ G.Adj i j then
    if hj : Available G X j then
      u i * u j * (R X * (mark G g R i (insertState G X j hj)-mark G g R i X))^2
    else 0
  else 0

def defect (k : ℕ) (X : State G) (i j : Fin n) :=
  if Close G k i j ∧ i ≠ j ∧ ¬ G.Adj i j then
    if hj : Available G X j then
      let Y := insertState G X j hj
      u i * u j * ((R X-R Y)*mark G g R i Y)^2
    else 0
  else 0

theorem real_young {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    (x+y)^2 ≤ (1+ε)*x^2 + (1+1/ε)*y^2 := by
  apply le_of_mul_le_mul_left _ he
  rw [mul_add ε,← mul_assoc ε (1+1/ε),mul_add ε 1,mul_div_cancel₀ _ he.ne']
  linarith [sq_nonneg (ε*x-y)]

theorem compare {ε M : ℝ} (he : 0 < ε) (hu : ∀ i, 0 < u i) (hf : Diffuse G u g R M)
    (k : ℕ) (X : State G) (i j : Fin n) :
    edgeMark G u g R k X i j ≤ (1+ε) * Trunc.hAt G u g k i j X +
      (1+1/ε) * defect G u g R k X i j := by
  by_cases h : Close G k i j ∧ i ≠ j ∧ ¬ G.Adj i j
  · rw [edgeMark,defect,if_pos h,if_pos h,Trunc.hAt,if_pos h.1,diffTerm,if_pos h.2,birthGradient]
    by_cases hj : Available G X j
    · simp only [dif_pos hj]
      let Y := insertState G X j hj
      have hr : R X * (mark G g R i Y - mark G g R i X) =
          (g i Y-g i X) + (R X-R Y)*mark G g R i Y := by
        rw [mul_sub,restore G u g R hu hf,sub_mul,restore G u g R hu hf]
        ring
      rw [hr]
      exact (mul_le_mul_of_nonneg_left (real_young he _ _)
        (mul_pos (hu i) (hu j)).le).trans_eq (by ring)
    simp [hj]
  rw [edgeMark,defect,if_neg h,if_neg h,mul_zero,add_zero]
  exact mul_nonneg (by positivity) (Trunc.hAt_nn G u g k hu i j X)

theorem defect_col {M : ℝ} (hu : ∀ i, 0 < u i) (hM : 0 ≤ M)
    (hf : Diffuse G u g R M) {d : ℕ} (hd : DegreeLE G d)
    (k : ℕ) (X : State G) (j : Fin n) :
    (∑ i, defect G u g R k X i j) ≤
      ((d:ℝ)+1)^k * (M/n) * (u j * (birthGradient G R j X)^2) := by
  let b := (M/n) * (u j * (birthGradient G R j X)^2)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (mul_nonneg (hu j).le (sq_nonneg _))
  have hi (i) : defect G u g R k X i j ≤ if Close G k j i then b else 0 := by
    unfold defect
    split
    next h =>
      rw [if_pos h.1.symm]
      split
      next hj =>
        let Y := insertState G X j hj
        unfold b
        rw [birthGradient,dif_pos hj]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (mark_bound G u g R hM hf Y i)
            (mul_nonneg (hu j).le (sq_nonneg (R Y-R X))))
        exact le_of_eq (by dsimp only [Y]; ring)
      exact hb
    split <;> first | exact hb | exact le_rfl
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast ball_card G hd j k

theorem defect_bound {M : ℝ} (hu : ∀ i, 0 < u i) (hM : 0 ≤ M)
    (hf : Diffuse G u g R M) {d : ℕ} (hd : DegreeLE G d) (k : ℕ) :
    fieldSum G u (defect G u g R k) ≤
      ((d:ℝ)+1)^k * (M/n) * birthEnergy G u R := by
  rw [state_sum,mean_idx]
  unfold mean birthEnergy
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  dsimp only
  rw [mul_left_comm _ (hardCore G u X)]
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => (defect_col G u g R hu hM hf hd k X j).trans_eq ?_
  by_cases h : Available G X j <;> simp [h,birthGradient]

theorem transfer {M ε : ℝ} (hu : ∀ i, 0 < u i) (hM : 0 ≤ M) (he : 0 < ε)
    (hf : Diffuse G u g R M) {d : ℕ} (hd : DegreeLE G d) (k : ℕ) :
    fieldSum G u (edgeMark G u g R k) ≤
      (1+ε) * Trunc.Ht G u g k + (1+1/ε) * (((d:ℝ)+1)^k * (M/n) * birthEnergy G u R) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (defect_bound G u g R hu hM hf hd k) (by positivity)))
  simp only [Trunc.Ht,fieldSum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  rw [mul_left_comm (1+ε),mul_left_comm (1+1/ε),← mul_add]
  exact mul_le_mul_of_nonneg_left (compare G u g R he hu hf k X i j) (hardCore_pos G u hu X).le
end
end Transition.Spread
#print axioms Transition.Spread.compare
#print axioms Transition.Spread.defect_col
#print axioms Transition.Spread.transfer
