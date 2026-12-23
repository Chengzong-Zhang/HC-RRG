import Transition.GeometryVacancyFieldPerturbed
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}
theorem approx_early_row (r : Ready d β) (e : LocalData G l p)
    {i : Fin n} (hi : power d (-β)/2 ≤ p i) :
    row G (low (· ∈ H) p) i ≤ β*L d+log 2.1+mismatch G l p i := by
  have h₀ : row G (low (· ∈ H) p) i ≤ row G p i := by
    refine sum_le_sum fun j _ => ?_
    unfold low
    split
    · exact (e.sites j).1.le
    · exact le_rfl
  have hp := (e.sites i).1
  have hq : 0 < 1-p i := by linarith [(e.range i).2]
  have hl := e.activity
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hu : l*(1-p i)/p i ≤ 2.1/power d (-β) := by
    rw [div_le_div_iff₀ hp hd]
    linarith only [hi,mul_le_mul_of_nonneg_right e.bounded hd.le,mul_pos (mul_pos hl hp) hd]
  refine (h₀.trans (e.row_le i)).trans (add_le_add ?_ le_rfl)
  refine ((log_le_log (by positivity : 0 < l*(1-p i)/p i) hu).trans_eq ?_)
  rw [log_div (by norm_num) hd.ne',power,log_rpow r.hp,L]
  ring

theorem total_for (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (U : Finset (Fin n)) :
    ∑ i ∈ U, mismatch G l p i ≤ totalMismatch G l p :=
  sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => abs_nonneg _)
end
end Transition.Field
#print axioms Transition.Field.approx_early_row
