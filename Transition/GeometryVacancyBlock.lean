import Transition.GeometryVacancyBernstein
import Transition.GeometryVacancyPerm

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {A B K C E : Type} [Fintype A] [Fintype K] [Fintype C] [Fintype E]
variable {d : ℕ} {M v δ : ℝ}

theorem block_mass (p : C → ℝ) (h : ∑ i, p i = 1) :
    ∑ x : Fin d → C, colorWeight p x = 1 := by
  unfold colorWeight
  rw [← Fintype.prod_sum (fun (_ : Fin d) c => p c)]
  simp [h]

def blockDeviation (p : C → ℝ) (U : (Fin d → C) → ℝ) (δ : ℝ) (g : K × Fin d → C) :=
  (Fintype.card K:ℝ)*δ ≤ |(∑ i, U (fun j => g (i,j))) -
    Fintype.card K*expectation (colorWeight p) U|

theorem block_bound (p : C → ℝ) (U : (Fin d → C) → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hM : 0 < M) (hv₀ : 0 ≤ v) (hδ : 0 < δ)
    (hU : ∀ c, |U c| ≤ M) (hv : expectation (colorWeight p) (fun c => U c^2) ≤ v) :
    (∑ g : K × Fin d → C, if blockDeviation p U δ g then colorWeight p g else 0) ≤
      2*exp (-(Fintype.card K:ℝ)*δ^2/(4*(v+M*δ))) := by
  let e : (K × Fin d → C) ≃ (K → Fin d → C) :=
    ⟨fun g i j => g (i,j),fun x p => x p.1 p.2,fun _ => rfl,fun _ => rfl⟩
  refine (le_of_eq ?_).trans (product_bound (K:=K) (colorWeight p) U
    (fun x => prod_nonneg fun _ _ => hp _) (block_mass p hone) hM hv₀ hδ hU hv)
  apply Fintype.sum_equiv e
  intro g
  unfold blockDeviation
  have he : colorWeight p g = colorWeight (colorWeight p) (e g) :=
    Fintype.prod_prod_type _
  rw [he]
  rfl

def empirical (f : E → C) := fun c => (colorCount f c:ℝ)/Fintype.card E

theorem empirical_perm (f : E → C) (σ : Equiv.Perm E) :
    empirical (f ∘ σ) = empirical f := by
  funext c
  have h : colorCount (f ∘ σ) c = colorCount f c :=
    Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))
  unfold empirical
  rw [h]

theorem empirical_sum [Nonempty E] (f : E → C) : ∑ c, empirical f c = 1 := by
  unfold empirical
  rw [← sum_div,← Nat.cast_sum,sum_colorCount,div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.block_bound
