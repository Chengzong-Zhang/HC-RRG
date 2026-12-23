import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

def size (u v : Fin n → ℝ) (i : Fin n) := |u i|/v i
def price (u v : Fin n → ℝ) (i : Fin n) := u i^2/v i

structure Control (u v : Fin n → ℝ) (K : ℝ) : Prop where
  wt : ∀ i, 0 ≤ v i ∧ v i ≤ K
  cap : ∀ i, |u i| ≤ 2*v i

namespace Control
variable (c : Control u v K)
include c

theorem scaled_abs (i : Fin n) : v i*size u v i = |u i| := by
  rcases (c.wt i).1.eq_or_lt with h|h
  · rw [← h,zero_mul]
    linarith only [h,c.cap i,abs_nonneg (u i)]
  · exact mul_div_cancel₀ _ h.ne'

theorem price_eq (i : Fin n) : price u v i = |u i| *size u v i := by
  unfold price size
  rw [← mul_div_assoc,← sq,sq_abs]

theorem size_bounds (i : Fin n) : 0 ≤ size u v i ∧ size u v i ≤ 2 := by
  refine ⟨div_nonneg (abs_nonneg _) (c.wt i).1,?_⟩
  rcases (c.wt i).1.eq_or_lt with h|h
  · simp [size,← h]
  · exact (div_le_iff₀ h).mpr (c.cap i)

theorem price_pos (i : Fin n) : 0 ≤ price u v i :=
  div_nonneg (sq_nonneg _) (c.wt i).1

theorem price_cs (S : Finset (Fin n)) :
    (∑ i ∈ S, |u i|)^2 ≤ (∑ i, v i)*(∑ i ∈ S, price u v i) := by
  have h (i j : Fin n) : 2*|u i| *|u j| ≤ v i*price u v j+v j*price u v i := by
    rw [c.price_eq,c.price_eq,← c.scaled_abs i,← c.scaled_abs j]
    linarith only [mul_nonneg (mul_nonneg (c.wt i).1 (c.wt j).1)
      (sq_nonneg (size u v i-size u v j))]
  have hh := sum_le_sum (s:=S) fun i _ => sum_le_sum (s:=S) fun j _ => h i j
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hh
  have hw : (∑ i ∈ S, v i) ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg
    (subset_univ S) (fun i _ _ => (c.wt i).1)
  linarith only [hh,mul_le_mul_of_nonneg_right hw (sum_nonneg (s:=S) fun i _ => c.price_pos i)]

end Control
end
end Transition.Field
#print axioms Transition.Field.Control.price_cs

