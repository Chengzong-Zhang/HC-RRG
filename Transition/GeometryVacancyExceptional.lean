import Transition.GeometryVacancyRare

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B K C : Type} [Fintype A] [Fintype K] [Fintype C] {d : ℕ} [Nonempty K] [NeZero d]

def excess (w : C → ℝ) (M : ℝ) (x : Fin d → C) :=
  M < vacancy (fun c => 1-w c) x

def excessCount (w : C → ℝ) (M : ℝ) (g : K × Fin d → C) :=
  rareCount (excess w M) (fun i j => g (i,j))

theorem excess_tail (p w : C → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1) {M q t : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    (hq : exp (-(1.486*d*expectation p w))/M^2 ≤ q) (k : ℝ) :
    (∑ g : K × Fin d → C, if k < (excessCount w M g:ℝ) then colorWeight p g else 0) ≤
      exp (Fintype.card K*q*exp t-t*k) := by
  let e : (K × Fin d → C) ≃ (K → Fin d → C) :=
    ⟨fun g i j => g (i,j),fun x p => x p.1 p.2,fun _ => rfl,fun _ => rfl⟩
  have h₀ : ∀ x : Fin d → C, 0 ≤ colorWeight p x := fun _ => prod_nonneg fun _ _ => hp _
  have h₁ := (truncation _ (vacancy (d:=d) (fun c => 1-w c)) h₀ hM).2
  have h₂ := h₁.trans ((div_le_div_of_nonneg_right
    (vacancy_second_bound p w hp hone hw) (sq_nonneg M)).trans hq)
  refine (le_of_eq ?_).trans (rare_tail (K:=K) (colorWeight p) (excess w M)
    h₀ (block_mass p hone) h₂ ht k)
  apply Fintype.sum_equiv e
  intro g
  have he : colorWeight p g = colorWeight (colorWeight p) (e g) :=
    Fintype.prod_prod_type _
  rw [he]
  rfl

theorem outside_exceptional (e : B ⊕ (K × Fin d) ≃ A) (f : B → C) (blank : C)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (q k : ℝ) :
    (∑ p : P8Hardcore.Pairing A, if
      exp (-(1.486*d*expectation (slotLaw e f blank p) w))/M^2 ≤ q ∧
      k < (excessCount w M (outside e f blank p):ℝ) then (1:ℝ) else 0) /
      Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card (K × Fin d):ℝ)+1)^Fintype.card C *
        exp (Fintype.card K*q*exp t-t*k) := by
  let good := fun p => exp (-(1.486*d*expectation (slotLaw e f blank p) w))/M^2 ≤ q
  let test := fun p g => good p ∧ k < (excessCount w M (K:=K) (d:=d) g:ℝ)
  have hs (p σ) : test (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) = test p := by
    funext g
    unfold test good slotLaw
    rw [outside_relabel,empirical_perm]
  refine (le_of_eq ?_).trans (outside_condition e f blank test hs
    (r:=exp (Fintype.card K*q*exp t-t*k)) (by positivity) ?_)
  · apply congrArg (· / (Fintype.card (P8Hardcore.Pairing A):ℝ))
    apply sum_congr rfl
    intro p _
    unfold test good
    split_ifs <;> rfl
  intro p
  by_cases hp : good p
  · simp only [test,hp,true_and]
    refine (le_of_eq ?_).trans (excess_tail (K:=K) (d:=d) (slotLaw e f blank p) w hw
      (fun _ => by simp only [slotLaw,empirical]; positivity) (empirical_sum _) hM ht hp k)
    apply sum_congr (congrArg (fun I : Fintype (K × Fin d → C) => @univ _ I)
      (Subsingleton.elim _ _))
    intro g _
    split_ifs <;> rfl
  · simp only [test,hp,false_and,if_false,sum_const_zero]
    positivity

end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_exceptional

