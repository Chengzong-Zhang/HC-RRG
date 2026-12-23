import Transition.GeometryVacancyFieldJensen
import Transition.GeometryVacancyFieldAverage
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ} {β l t : ℝ}

def exteriorWeight (H : Finset (Fin n)) (p : Fin n → ℝ) (i : Outside H) := p i.val

def exteriorVacancy (G : Graph n) (H : Finset (Fin n)) (p : Fin n → ℝ) (t : ℝ)
    (i : Outside H) := min (raw G H (high (· ∈ H) p) i.val) t

def extend (H : Finset (Fin n)) (x : Outside H → ℝ) (i : Fin n) :=
  if h : i ∉ H then x ⟨i,h⟩ else 0

theorem extend_zero (x : Outside H → ℝ) (i : Fin n) (hi : i ∈ H) : extend H x i = 0 :=
  dif_neg (not_not.mpr hi)

theorem extend_eq (x : Outside H → ℝ) (i : Outside H) : extend H x i.val = x i := by
  simp [extend,i.property]

theorem extend_sum (x : Outside H → ℝ) (f : Fin n → ℝ) :
    ∑ i, extend H x i*f i = ∑ i, x i*f i.val := by
  refine Eq.trans ?_ ((outside_sum H (fun i => extend H x i*f i)).trans ?_)
  · exact sum_congr rfl (fun i _ => by
      by_cases hi : i ∈ H <;> simp [hi,extend_zero x])
  · exact sum_congr rfl (fun i _ => by rw [extend_eq])

theorem extend_mass (x : Outside H → ℝ) :
    Vacancy.mass d (extend H x) = scaled ((d:ℝ)/n) x := by
  have h := extend_sum x (fun _ => 1)
  simp only [mul_one] at h
  rw [Vacancy.mass,h,scaled]

theorem weight_mass (p : Fin n → ℝ) :
    scaled ((d:ℝ)/n) (exteriorWeight H p) = M d H p := by
  rw [← extend_mass]
  have he : extend H (exteriorWeight H p) = low (· ∈ H) p := by
    funext i
    by_cases hi : i ∈ H <;> simp [extend,hi,exteriorWeight,low]
  rw [he]
  rfl

theorem vacancy_mass (p : Fin n → ℝ) :
    scaled ((d:ℝ)/n) (exteriorVacancy G H p t) =
      d/(n:ℝ)*total G H (high (· ∈ H) p) t := by
  unfold scaled total
  apply congrArg
  apply sum_congr rfl
  intro i _
  simp only [exteriorVacancy,raw,if_pos i.property,vertexVacancy]

theorem vacancy_pos (r : Ready d β) (e : Equations G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (ht : trunc d β ≤ t) (i : Outside H) :
    0 < exteriorVacancy G H p t i :=
  lt_min (e.low_equation r ha i.val i.property).1 ((rpow_pos_of_pos r.hp _).trans_le ht)

theorem trial_bound (x : Outside H → ℝ) {D : ℝ} (hD : 0 ≤ D) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ D)
    (i : Fin n) : 0 ≤ extend H x i ∧ extend H x i ≤ D := by
  unfold extend
  split
  · exact hx _
  · exact ⟨le_rfl,hD⟩

end
end Transition.Field
#print axioms Transition.Field.weight_mass
#print axioms Transition.Field.vacancy_mass
