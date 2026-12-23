import Transition.EscapeBlock
import Transition.EscapeMarkSecond

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {E K C : Type} [Fintype E] [Fintype K] [Fintype C] {d : ℕ}

set_option maxHeartbeats 900000 in
theorem many_marks (e : (K × Fin d) ↪ E) (p : C → ℝ)
    (hp : P8Hardcore.IsProbability p) (P : C → Prop) {L b : ℝ}
    (hL : 1 ≤ L) (hb : 0.003*L ≤ b)
    (hm : (d:ℝ)*expectation p (markFlag P) ≤ exp (-5000)) :
    (∑ g : E → C, if (∀ i : K, markSum (markFlag P) (fun j => g (e (i,j))) ≥ b)
      then colorWeight p g else 0) ≤ exp (-14*L*Fintype.card K) := by
  let F := fun g : K × Fin d → C =>
    if (∀ i : K, markSum (markFlag P) (fun j => g (i,j)) ≥ b) then (1:ℝ) else 0
  let q := expectation p (markFlag P)
  have hq : 0 ≤ q := sum_nonneg fun c _ => mul_nonneg (hp.1 c) (by unfold markFlag; split <;> norm_num)
  let w := fun c => p c * exp (5000*markFlag P c)
  have hw : ∑ c, w c = 1 + (exp (5000)-1)*q := by
    unfold q expectation
    conv_rhs => arg 1; rw [← hp.2]
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : P c <;> simp [w,markFlag,h] <;> ring
  have hwb : ∑ c, w c ≤ exp (exp 5000*q) := by
    rw [hw]
    linarith [add_one_le_exp (exp 5000*q)]
  calc
    _ = ∑ g : E → C, colorWeight p g * F (g ∘ e) := by
      simp only [F,mul_ite,mul_one,mul_zero,Function.comp_apply]
    _ = ∑ g : K × Fin d → C, colorWeight p g * F g := by
      rw [color_marginal e p hp.2 F]
      apply sum_congr _ (fun _ _ => rfl)
      ext g
      simp
    _ ≤ exp (-5000*(Fintype.card K*b)) * ∑ g : K × Fin d → C, ∏ i, w (g i) := by
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      unfold F w
      split_ifs with h
      · have hs := sum_le_sum (s:=univ) (fun i _ => (h i))
        simp only [markSum,sum_const,card_univ,nsmul_eq_mul] at hs
        rw [prod_mul_distrib,← exp_sum,← mul_left_comm,← exp_add,← mul_sum,Fintype.sum_prod_type]
        exact mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (by linarith))
          (prod_nonneg fun _ _ => hp.1 _)
      · rw [mul_zero]
        exact mul_nonneg (exp_nonneg _) (prod_nonneg fun _ _ => mul_nonneg (hp.1 _) (exp_nonneg _))
    _ ≤ exp (-5000*(Fintype.card K*b)) * exp (exp 5000*q)^Fintype.card (K × Fin d) := by
      rw [← Fintype.prod_sum (fun _ : K × Fin d => w),prod_const,card_univ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (exp_nonneg _)) hwb _) (exp_nonneg _)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,exp_le_exp,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      change (d:ℝ)*q ≤ exp (-5000) at hm
      have hq' := mul_le_mul_of_nonneg_left hm (exp_nonneg 5000)
      rw [← exp_add,add_neg_cancel,exp_zero] at hq'
      have h : -5000*b+(d:ℝ)*(exp 5000*q) ≤ -14*L := by linarith only [hb,hq',hL]
      linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card K))]

end
end Transition.EscapeMarks

