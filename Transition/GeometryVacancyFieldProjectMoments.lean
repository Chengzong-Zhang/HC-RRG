import Transition.GeometryVacancyFieldProjectError
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {q : ℝ}
namespace LocalData
variable (e : LocalData G l p)
include e

theorem project_mass (d : ℕ) :
    |Vacancy.mass d p-Vacancy.mass d (project G l p)| ≤ (d:ℝ)/n*totalMismatch G l p := by
  unfold Vacancy.mass totalMismatch
  rw [← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (d:ℝ)/n by positivity),← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => ?_)) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr (e.projection i).2.1)]
  exact (e.projection i).2.2.1

theorem project_square (hq : Reference d l q) :
    (∑ i, (p i-q)^2) ≤ (∑ i, (project G l p i-q)^2)+2*totalMismatch G l p := by
  unfold totalMismatch
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hp,h₁,h₂,_⟩ := e.projection i
  have h₃ : p i+project G l p i-2*q ≤ 2 := by linarith [hq.1,(e.range i).2]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h₁),h₂]

end LocalData
end
end Transition.Field
#print axioms Transition.Field.LocalData.project_mass
#print axioms Transition.Field.LocalData.project_square
