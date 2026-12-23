import Transition.GeometryVacancyBlock

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B K C : Type} [Fintype A] [Fintype K] [Fintype C]
variable {d : ℕ} [Nonempty K] [NeZero d] {M v δ : ℝ}

def slotLaw (e : B ⊕ (K × Fin d) ≃ A) (f : B → C) (blank : C)
    (p : P8Hardcore.Pairing A) := empirical (outside e f blank p)

/-- Joint bound on an admissible exposure and the deviation of the exterior
sum. The initial exposure is never union-bounded. -/
theorem outside_deviation (e : B ⊕ (K × Fin d) ≃ A) (f : B → C) (blank : C)
    (U : (Fin d → C) → ℝ) (good : P8Hardcore.Pairing A → Prop)
    (hinv : ∀ p σ, good (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) ↔ good p)
    (hM : 0 < M) (hv₀ : 0 ≤ v) (hδ : 0 < δ)
    (hU : ∀ c, |U c| ≤ M)
    (hv : ∀ p, good p → expectation (colorWeight (slotLaw e f blank p)) (fun c => U c^2) ≤ v) :
    (∑ p : P8Hardcore.Pairing A, if good p ∧
      blockDeviation (slotLaw e f blank p) U δ (outside e f blank p) then (1:ℝ) else 0) /
      Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card (K × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card K:ℝ)*δ^2/(4*(v+M*δ)))) := by
  let test (p : P8Hardcore.Pairing A) (g : K × Fin d → C) :=
    good p ∧ blockDeviation (slotLaw e f blank p) U δ g
  have hs (p σ) : test (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) = test p := by
    funext g
    unfold test slotLaw
    rw [outside_relabel,empirical_perm,hinv]
  refine (le_of_eq ?_).trans (outside_condition e f blank test hs
    (r:=2*exp (-(Fintype.card K:ℝ)*δ^2/(4*(v+M*δ)))) (by positivity) ?_)
  · apply congrArg (· / (Fintype.card (P8Hardcore.Pairing A):ℝ))
    apply sum_congr rfl
    intro p _
    unfold test
    split_ifs <;> rfl
  intro p
  by_cases hp : good p
  · simp only [test,hp,true_and]
    refine (le_of_eq ?_).trans (block_bound (K:=K) (slotLaw e f blank p) U
      (fun c => by unfold slotLaw empirical; positivity)
      (empirical_sum _) hM hv₀ hδ hU (hv p hp))
    apply sum_congr (congrArg (fun I : Fintype (K × Fin d → C) => @univ _ I)
      (Subsingleton.elim _ _))
    intro g _
    rfl
  · simp only [test,hp,false_and,if_false,sum_const_zero]
    positivity

end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_deviation
