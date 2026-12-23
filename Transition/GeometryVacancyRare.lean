import Transition.GeometryVacancyProducts

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {C K : Type} [Fintype C] [Fintype K]

def rareCount (P : C → Prop) (x : K → C) := (univ.filter fun i => P (x i)).card

theorem rare_tail (p : C → ℝ) (P : C → Prop) (hp : ∀ c, 0 ≤ p c)
    (hone : ∑ c, p c = 1) {q : ℝ} (hq : expectation p (fun c => if P c then 1 else 0) ≤ q)
    {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    (∑ x : K → C, if k < (rareCount P x:ℝ) then colorWeight p x else 0) ≤
      exp (Fintype.card K*q*exp t-t*k) := by
  let a (c : C) := if P c then (1:ℝ) else 0
  let W (c : C) := p c*exp (t*a c)
  have ha (x : K → C) : (∑ i, a (x i)) = (rareCount P x:ℝ) := by
    unfold a rareCount
    rw [sum_boole]
  have hW (c : C) : W c ≤ p c + exp t*(p c*a c) := by
    unfold W a
    split
    · rw [mul_one,mul_one,mul_comm (exp t)]
      exact le_add_of_nonneg_left (hp c)
    · simp
  have hw : ∑ c, W c ≤ exp (q*exp t) := by
    refine (sum_le_sum (s:=univ) (fun c _ => hW c)).trans ?_
    rw [sum_add_distrib,hone,← mul_sum,add_comm,mul_comm (exp t)]
    exact (add_le_add (mul_le_mul_of_nonneg_right hq (exp_nonneg _)) (le_refl 1)).trans
      (Real.add_one_le_exp _)
  have hsum := pow_le_pow_left₀ (show 0 ≤ ∑ c, W c from sum_nonneg
    fun c _ => mul_nonneg (hp c) (exp_nonneg _)) hw (Fintype.card K)
  have hh (x : K → C) : (if k < (rareCount P x:ℝ) then colorWeight p x else 0) *
      exp (t*k) ≤ ∏ i, W (x i) := by
    unfold W
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum,ha]
    have hm : 0 ≤ ∏ i, p (x i) := prod_nonneg (fun _ _ => hp _)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h.le ht)) hm
    · rw [zero_mul]
      positivity
  have hx := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [← sum_mul,← Fintype.prod_sum (fun (_ : K) c => W c),prod_const,card_univ] at hx
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  refine hx.trans (hsum.trans_eq ?_)
  rw [← exp_nat_mul,mul_assoc]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.rare_tail
