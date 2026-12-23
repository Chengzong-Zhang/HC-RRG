import Transition.GeometryVacancyFieldBands
import Transition.GeometryVacancyFieldBandEnergy
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

def center (d : ℕ) (G : Graph n) (u : Fin n → ℝ) (i j : Fin n) :=
  (adjacencyEntry G i j-(N n d)⁻¹)*u i*u j

theorem center_symm (d : ℕ) (G : Graph n) (u : Fin n → ℝ) (i j : Fin n) :
    center d G u i j = center d G u j i := by
  unfold center adjacencyEntry
  rw [G.adj_comm]
  ring

theorem center_form (d : ℕ) (G : Graph n) (u : Fin n → ℝ) (S : Finset (Fin n)) :
    form (center d G u) S S =
      (∑ i ∈ S, u i*(∑ j ∈ S, adjacencyEntry G i j*u j))-(∑ i ∈ S, u i)^2/N n d := by
  rw [sq,div_eq_mul_inv,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold center
  ring

theorem center_signed (d : ℕ) (G : Graph n) (u : Fin n → ℝ) (S : Finset (Fin n)) :
    form (center d G u) S S =
      2*form (center d G (fun i => max (u i) 0)) S S+
      2*form (center d G (fun i => max (-u i) 0)) S S-
      form (center d G (fun i => |u i|)) S S := by
  unfold form
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold center
  have hplus (x : ℝ) : max x 0 = (|x|+x)/2 := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right h,abs_of_nonpos h]; ring
  simp only [hplus,abs_neg]
  ring
end
end Transition.Field
#print axioms Transition.Field.center_form
#print axioms Transition.Field.center_signed




