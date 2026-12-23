import Transition.GeometryVacancyFieldProjection
import Transition.GeometryVacancyFieldPerturbed
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

namespace Supersolution
variable {t : ℝ}

variable (e : Supersolution G l p)
include e

theorem range : ∀ i, 0 < p i ∧ p i ≤ 0.514 := e.toLocalData.range
theorem logistic : ∀ i, h (log l-z l (p i)) = p i := e.toLocalData.logistic

theorem row_le (i : Fin n) : row G p i ≤ z l (p i) :=
  le_trans (branch_bound _ e.range (e.sites i).1
    (fun j hj => e.edges i j (mem_filter.mp hj).2)) (e.dominates i)

theorem joint_test (i : Fin n) :
    ∑ j, adjacencyEntry G i j*h (log l-z l (p j)) ≤ z l (p i) := by
  simp only [e.logistic,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
  exact e.row_le i

theorem low_equation (r : Ready d β) (hH : ∀ i ∉ H, p i ≤ power d (-β)) (i : Fin n)
    (hi : i ∉ H) :
    let R := raw G H (high (· ∈ H) p) i
    let M := row G (low (· ∈ H) p) i
    0 < R ∧ 0 ≤ log (l*R/p i)-M ∧
      log (l*R/p i)-M ≤ 8*power d (-β)*(L d+M)+2*mismatch G l p i := by
  have h := local_low r (neighbors G i) e.range (A:=(· ∈ H)) hH (e.sites i).1
    (hH i hi) e.activity e.bounded
  simp only [raw,if_pos hi]
  exact ⟨h.1,(sub_nonneg.mpr (e.dominates i)).trans h.2.1,h.2.2⟩

theorem low_bound (r : Ready d β) (hH : ∀ i ∉ H, p i ≤ power d (-β)) (i : Fin n) :
    low (· ∈ H) p i ≤ l*raw G H (high (· ∈ H) p) i := by
  by_cases hi : i ∈ H
  · simp [low,raw,hi]
  obtain ⟨hR,hM,_⟩ := e.low_equation r hH i hi
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hn : 0 ≤ row G (low (· ∈ H) p) i :=
    sum_nonneg (fun j _ => (low_range e.range (A:=(· ∈ H)) hH hd.le j).1)
  have hl := e.activity
  have hp := (e.sites i).1
  have hlog := hn.trans (sub_nonneg.mp hM)
  simp only [low,if_neg hi]
  exact (one_le_div hp).mp ((log_nonneg_iff (div_pos (mul_pos hl hR) hp)).mp hlog)

omit e in
theorem vacancy_pos (r : Ready d β) (e : Supersolution G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (ht : trunc d β ≤ t) (i : Outside H) :
    0 < exteriorVacancy G H p t i :=
  lt_min (e.low_equation r ha i.val i.property).1 ((rpow_pos_of_pos r.hp _).trans_le ht)

end Supersolution
end
end Transition.Field
#print axioms Transition.Field.Supersolution.vacancy_pos
