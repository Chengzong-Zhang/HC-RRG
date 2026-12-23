import Transition.GeometryVacancyFieldSibling
namespace Transition.Field
noncomputable section
open Band Real Finset Classical
variable {A : Type} [Fintype A] {d : ℕ} {l : ℝ}

def OtherBranches (i : Fin d) (f : Bool × (Fin d → A) → ℝ) :=
  ∀ x y, x.1 = y.1 → (∀ j, j ≠ i → x.2 j = y.2 j) → f x = f y

theorem attach_test (b : Fin d → Branch A) (i : Fin d) (f : Bool × (Fin d → A) → ℝ)
    (h : OtherBranches i f) :
    (∑ x, attach l b x*((if (b i).occupied (x.2 i) then (1:ℝ) else 0)*f x)) =
      (b i).p * ∑ x, attach l b x*((1-(if x.1 then (1:ℝ) else 0))*f x) := by
  have hz (s : Fin d → A) :
      attach l b (true,s)*((if (b i).occupied (s i) then (1:ℝ) else 0)*f (true,s)) = 0 := by
    split
    · rename_i hi
      have h₁ : ∏ j, (b j).vacant (s j) = 0 := prod_eq_zero (mem_univ i)
        (by simp [Branch.vacant,hi])
      simp [Band.attach,h₁]
    · ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool]
  simp only [hz,sum_const_zero,zero_add,if_true,Bool.false_eq_true,if_false,sub_self,sub_zero,
    zero_mul,mul_zero,one_mul]
  exact split_sum b i (fun s => f (false,s)) (fun x y he => h (false,x) (false,y) rfl he)

def transfer (q : ℝ) := q/(1-q)

def edgeTest (q : ℝ) (i : Fin d) (f : BallState d A → ℝ) (s : BallState d A) :=
  (ballBit (some i) s - transfer q*(1-ballBit none s))*f s

theorem ball_test (hl : 0 ≤ l) (b : Ball d A) (i : Fin d) (f : BallState d A → ℝ)
    (h : OtherBranches i f) (q : ℝ) :
    (∑ s, ballLaw l hl b s*edgeTest q i f s) =
      ((childBranch l hl b i).p - transfer q)*
      ∑ s, ballLaw l hl b s*((1-ballBit none s)*f s) := by
  have he : (∑ s, ballLaw l hl b s*(ballBit (some i) s*f s)) =
      (childBranch l hl b i).p *
        ∑ s, ballLaw l hl b s*((1-ballBit none s)*f s) := by
    unfold ballLaw
    simp only [div_mul_eq_mul_div,← sum_div,← mul_div_assoc]
    exact congrArg (· / attachZ l (childBranch l hl b)) (attach_test (l:=l) _ _ _ h)
  have h₁ (s : BallState d A) :
      ballLaw l hl b s*edgeTest q i f s =
        ballLaw l hl b s*(ballBit (some i) s*f s)-
          transfer q*(ballLaw l hl b s*((1-ballBit none s)*f s)) := by
    unfold edgeTest
    ring
  simp only [h₁,sum_sub_distrib,← mul_sum,he,sub_mul]

theorem ball_test_range (hl : 0 ≤ l) (b : Ball d A) (f : BallState d A → ℝ)
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    |∑ s, ballLaw l hl b s*((1-ballBit none s)*f s)| ≤ 1 := by
  have h := ball_probability hl b
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq h.2)
  intro s _
  rw [abs_mul,abs_of_nonneg (h.1 s)]
  apply mul_le_of_le_one_right (h.1 s)
  cases h : s.1 <;> simp [ballBit,h,(hf s).2,abs_of_nonneg (hf s).1]

end
end Transition.Field
#print axioms Transition.Field.ball_test

