import Transition.ColorLaw
import Transition.InsertionTail
import Transition.GeometryExpand

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {C : Type} [Fintype C] {d : ℕ}

def expectation (p : C → ℝ) (F : C → ℝ) := ∑ c, p c*F c

def vacancy (a : C → ℝ) (x : Fin d → C) := ∏ i, a (x i)

def hits (Y : C → Prop) (x : Fin d → C) := ∃ i, Y (x i)

theorem vacancy_mean (p a : C → ℝ) :
    expectation (colorWeight (A:=Fin d) p) (vacancy a) = expectation p a ^ d := by
  unfold expectation vacancy colorWeight
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin d) c => p c*a c)]
  simp

theorem vacancy_square (p a : C → ℝ) :
    expectation (colorWeight (A:=Fin d) p) (fun x => vacancy a x ^ 2) =
      expectation p (fun c => a c ^ 2) ^ d := by
  rw [← vacancy_mean]
  congr 1
  funext x
  simp only [vacancy,prod_pow]

theorem vacancy_hit_mean (p a : C → ℝ) (Y : C → Prop) :
    expectation (colorWeight (A:=Fin d) p) (fun x => if hits Y x then vacancy a x else 0) =
      expectation p a ^ d - (expectation p a - expectation p (fun c => if Y c then a c else 0)) ^ d := by
  let b := fun c => if Y c then 0 else a c
  have hb : expectation p a - expectation p (fun c => if Y c then a c else 0) =
      expectation p b := by
    unfold expectation b
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    dsimp only
    split <;> ring
  rw [hb,← vacancy_mean,← vacancy_mean]
  unfold expectation
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    have hz : vacancy b x = 0 := prod_eq_zero (mem_univ i) (by simp [b,hi])
    rw [hz,mul_zero,sub_zero]
  · have he : vacancy b x = vacancy a x :=
      prod_congr rfl fun i _ => if_neg (show ¬Y (x i) from fun hi => h ⟨i,hi⟩)
    rw [he,sub_self,mul_zero]

theorem vacancy_second_bound (p w : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (hp' : ∑ c, p c = 1) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514) :
    expectation (colorWeight (A:=Fin d) p)
      (fun x => vacancy (fun c => 1-w c) x ^ 2) ≤
        exp (-(1.486*d*expectation p w)) := by
  rw [vacancy_square]
  have h : expectation p (fun c => (1-w c)^2) ≤ 1-1.486*expectation p w := by
    unfold expectation
    conv_rhs => rw [← hp',mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro c _
    dsimp only
    have hh := mul_le_mul_of_nonneg_right (hw c).2 (hw c).1
    rw [show p c - 1.486*(p c*w c) = p c*(1-1.486*w c) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (hp c)
  have h₀ : 0 ≤ expectation p (fun c => (1-w c)^2) :=
    sum_nonneg fun c _ => mul_nonneg (hp c) (sq_nonneg _)
  refine (pow_le_pow_left₀ h₀ (h.trans (Real.one_sub_le_exp_neg _)) d).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem truncation (p U : C → ℝ) (hp : ∀ c, 0 ≤ p c) {a : ℝ} (ha : 0 < a) :
    expectation p U - expectation p (fun c => min (U c) a) ≤
      expectation p (fun c => U c^2)/a ∧
    expectation p (fun c => if a < U c then 1 else 0) ≤
      expectation p (fun c => U c^2)/a^2 := by
  unfold expectation
  rw [← sum_sub_distrib,sum_div,sum_div]
  constructor
  · apply sum_le_sum
    intro c _
    dsimp only
    rw [← mul_sub,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp c)
    rcases le_total (U c) a with h|h
    · rw [min_eq_left h,sub_self]; positivity
    rw [min_eq_right h,le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h (ha.le.trans h)]
  · apply sum_le_sum
    intro c _
    dsimp only
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp c)
    split_ifs with h
    · exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ ha.le h.le 2)
    · positivity

end
end Transition.Vacancy
#print axioms Transition.Vacancy.vacancy_hit_mean
#print axioms Transition.Vacancy.vacancy_second_bound
#print axioms Transition.Vacancy.truncation
