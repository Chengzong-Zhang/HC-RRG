import Transition.GeometryVacancyGrid
import Transition.EscapeMarkSecond
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy EscapeMarks
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

theorem sharp_second (p w : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (hp' : ∑ c, p c = 1) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.5002) :
    expectation (colorWeight (A:=Fin d) p)
      (fun x => vacancy (fun c => 1-w c) x ^ 2) ≤
        exp (-(1.4998*d*expectation p w)) := by
  rw [vacancy_square]
  have h : expectation p (fun c => (1-w c)^2) ≤ 1-1.4998*expectation p w := by
    unfold expectation
    conv_rhs => rw [← hp',mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro c _
    dsimp only
    have hh := mul_le_mul_of_nonneg_right (hw c).2 (hw c).1
    rw [show p c - 1.4998*(p c*w c) = p c*(1-1.4998*w c) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (hp c)
  have h₀ : 0 ≤ expectation p (fun c => (1-w c)^2) :=
    sum_nonneg fun c _ => mul_nonneg (hp c) (sq_nonneg _)
  refine (pow_le_pow_left₀ h₀ (h.trans (Real.one_sub_le_exp_neg _)) d).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring


def block (w : C → ℝ) (Y : C → Prop) (U : ℝ → ℝ → ℝ) (x : Fin d → C) :=
  U (vacancy (fun c => 1-w c) x) (markSum (markFlag Y) x)

def Bounded (U : ℝ → ℝ → ℝ) (M A : ℝ) :=
  ∀ r k : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ k →
    0 ≤ U r k ∧ U r k ≤ M ∧ U r k ≤ A*r

omit [Fintype C] in
theorem unit (w : C → ℝ) (Y : C → Prop)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.5002) (x : Fin d → C) :
    0 ≤ vacancy (fun c => 1-w c) x ∧ vacancy (fun c => 1-w c) x ≤ 1 ∧
    0 ≤ markSum (markFlag Y) x :=
  ⟨prod_nonneg (fun i _ => by dsimp; linarith [(hw (x i)).2]),
    prod_le_one (fun i _ => by dsimp; linarith [(hw (x i)).2])
      (fun i _ => sub_le_self _ (hw (x i)).1),
    sum_nonneg (fun i _ => by unfold markFlag; split <;> norm_num)⟩

theorem block_second (p w : C → ℝ) (Y : C → Prop) (U : ℝ → ℝ → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.5002) (hu : Bounded U M A) :
    expectation (colorWeight (A:=Fin d) p) (fun x => block w Y U x ^ 2) ≤
      A^2*exp (-(1.4998*d*expectation p w)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sharp_second (d:=d) p w hp hone hw)
    (sq_nonneg A))
  rw [expectation,expectation,mul_sum]
  apply sum_le_sum
  intro x _
  obtain ⟨h₁,h₂,h₃⟩ := unit w Y hw x
  obtain ⟨h₀,_,h₄⟩ := hu _ _ h₁ h₂ h₃
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₄ 2) (prod_nonneg fun _ _ => hp _)

theorem excess (p : C → ℝ) (Y : C → Prop) (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hy : d*expectation p (markFlag Y) ≤ 4*L d) :
    expectation (colorWeight (A:=Fin d) p)
      (fun x => markSum (markFlag Y) x - min (markSum (markFlag Y) x) (20*L d)) ≤
        exp (-12*L d) := by
  have h₁ : 0 ≤ expectation p (markFlag Y) :=
    sum_nonneg fun c _ => mul_nonneg (hp c) (by unfold markFlag; split <;> norm_num)
  have h₂ : 0 ≤ exp 1-1 := sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)
  have h₃ : 1+(exp 1-1)*expectation p (markFlag Y) ≤ exp (2*expectation p (markFlag Y)) := by
    linarith only [add_one_le_exp (2*expectation p (markFlag Y)),
      mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9] : exp 1-1 ≤ 2) h₁]
  apply le_trans (b:=exp (-(20*L d))*expectation (colorWeight (A:=Fin d) p)
    (fun x => exp (1*markSum (markFlag Y) x)))
  · rw [expectation,expectation,mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm,← exp_add,one_mul]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp _)
    rcases le_total (markSum (markFlag Y) x) (20*L d) with h|h
    · rw [min_eq_left h,sub_self]; exact exp_nonneg _
    rw [min_eq_right h]
    linarith only [add_one_le_exp (-(20*L d)+markSum (markFlag Y) x)]
  rw [markCount_exponential p hone]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ d)
    (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul,← exp_add]
  exact exp_le_exp.mpr (by linarith only [hy])

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.block_second
#print axioms Transition.Field.Fine.Hit.excess

