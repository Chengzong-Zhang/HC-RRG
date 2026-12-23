import Transition.GeometryVacancyOutside
import Transition.GeometryVacancySlot

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B K C : Type} [Fintype A] [Fintype K] [Fintype C]
variable {d : ℕ} [Nonempty K] [NeZero d] {M v δ : ℝ}

def scored (w : C → ℝ) (Y : C → Prop) (M : ℝ) (x : Fin d → C) : ℝ :=
  if hits Y x then min (vacancy (fun c => 1-w c) x) M else 0

theorem scored_range (w : C → ℝ) (Y : C → Prop) (hM : 0 < M)
    (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514) (x : Fin d → C) :
    0 ≤ scored w Y M x ∧ scored w Y M x ≤ M ∧
    scored w Y M x ≤ vacancy (fun c => 1-w c) x := by
  have h : 0 ≤ vacancy (fun c => 1-w c) x :=
    prod_nonneg fun i _ => by dsimp only; linarith [(hw (x i)).2]
  unfold scored
  split
  · exact ⟨le_min h hM.le,min_le_right _ _,min_le_left _ _⟩
  · exact ⟨le_rfl,hM.le,h⟩

theorem scored_second (p w : C → ℝ) (Y : C → Prop) (hp : ∀ c, 0 ≤ p c)
    (hone : ∑ c, p c = 1) (hM : 0 < M) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514) :
    expectation (colorWeight (A:=Fin d) p) (fun x => scored w Y M x ^ 2) ≤
      exp (-(1.486*d*expectation p w)) := by
  refine le_trans ?_ (vacancy_second_bound p w hp hone hw)
  apply sum_le_sum
  intro x _
  have h := scored_range w Y hM hw x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2.2 2) (prod_nonneg fun _ _ => hp _)

theorem outside_products (e : B ⊕ (K × Fin d) ≃ A) (f : B → C) (blank : C)
    (w : C → ℝ) (Y : C → Prop) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514)
    (hM : 0 < M) (hv₀ : 0 ≤ v) (hδ : 0 < δ) :
    (∑ p : P8Hardcore.Pairing A, if
      exp (-(1.486*d*expectation (slotLaw e f blank p) w)) ≤ v ∧
      blockDeviation (slotLaw e f blank p) (scored w Y M) δ (outside e f blank p)
      then (1:ℝ) else 0) / Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card (K × Fin d):ℝ)+1)^Fintype.card C *
        (2*exp (-(Fintype.card K:ℝ)*δ^2/(4*(v+M*δ)))) := by
  let good := fun p => exp (-(1.486*d*expectation (slotLaw e f blank p) w)) ≤ v
  have hi (p σ) : good (P8Hardcore.Pairing.relabel (extPerm e σ).symm p) ↔ good p := by
    unfold good slotLaw
    rw [outside_relabel,empirical_perm]
  have hU (x : Fin d → C) : |scored w Y M x| ≤ M := by
    have h := scored_range w Y hM hw x
    rw [abs_of_nonneg h.1]
    exact h.2.1
  have hV (p : P8Hardcore.Pairing A) (h : good p) :
      expectation (colorWeight (slotLaw e f blank p)) (fun x : Fin d → C => scored w Y M x ^ 2) ≤ v :=
    (scored_second _ w Y (fun _ => by unfold empirical; positivity)
      (empirical_sum _) hM hw).trans h
  refine (le_of_eq ?_).trans (outside_deviation e f blank _ good hi hM hv₀ hδ hU hV)
  apply congrArg (· / (Fintype.card (P8Hardcore.Pairing A):ℝ))
  apply sum_congr rfl
  intro p _
  unfold good
  split_ifs <;> rfl

end
end Transition.Vacancy
#print axioms Transition.Vacancy.outside_products
