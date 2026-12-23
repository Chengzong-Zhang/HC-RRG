import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {a : ℝ} {S : Finset (Fin n)}

theorem weighted_branch (e : Equations G l p) (i : Fin n) (hs : S ⊆ H)
    (hp : ∀ j ∈ S, a ≤ p j) :
    row G (low (· ∈ H) p) i/(1-p i) + a*(∑ j ∈ S, adjacencyEntry G i j) ≤ z l (p i) := by
  have he := e.exactness i
  unfold defect at he
  rw [sub_eq_zero.mp he]
  have h₀ : ∑ j ∈ S, adjacencyEntry G i j =
      ∑ j ∈ neighbors G i, if j ∈ S then (1:ℝ) else 0 := by
    simp only [neighbors,adjacencyEntry,← sum_filter,filter_filter]
    congr 1
    ext j
    simp [and_comm]
  rw [h₀,mul_sum,row,sum_div,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hq := e.edges i j (mem_filter.mp hj).2
  by_cases h : j ∈ H
  · simp only [low,if_pos h,zero_div,zero_add]
    refine le_trans ?_ (phi_lower (e.sites i).1.le (e.sites j).1.le hq)
    split
    next h => simpa using hp j h
    next => simpa using (e.sites j).1.le
  · have hnot : j ∉ S := fun hj => h (hs hj)
    simp only [low,if_neg h,if_neg hnot,mul_zero,add_zero,phi]
    have hh : 0 < 1-p i := by linarith [(e.range i).2]
    have hv : 0 < 1-p j/(1-p i) := sub_pos.mpr ((div_lt_one hh).mpr (by linarith))
    linarith only [log_le_sub_one_of_pos hv]

theorem shifted (e : Equations G l p) (i : Fin n) (hs : S ⊆ H)
    (hp : ∀ j ∈ S, a ≤ p j) {u : ℝ} (hu : (1-p i)*u ≤ row G (low (· ∈ H) p) i) :
    a*(∑ j ∈ S, adjacencyEntry G i j) ≤ z l (p i)-max 0 u := by
  have h₀ : 0 < 1-p i := by linarith [(e.range i).2]
  have h₁ : 0 ≤ row G (low (· ∈ H) p) i := by
    refine sum_nonneg fun j _ => ?_
    unfold low
    split
    · exact le_rfl
    · exact (e.sites j).1.le
  have h₂ : max 0 u ≤ row G (low (· ∈ H) p) i/(1-p i) :=
    max_le (div_nonneg h₁ h₀.le) ((le_div_iff₀ h₀).mpr (by rwa [mul_comm]))
  linarith only [h₂,weighted_branch e i hs hp]

end
end Transition.Field
#print axioms Transition.Field.shifted
