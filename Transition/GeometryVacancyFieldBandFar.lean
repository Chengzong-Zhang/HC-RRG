import Transition.GeometryVacancyFieldBandForm
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

def farFee (d : ℕ) (G : Graph n) (γ : ℝ) (u v : Fin n → ℝ) (i : Fin n) :=
  γ*price u v i*(row G v i+(∑ j, v j)/N n d)

theorem far_band (d : ℕ) (G : Graph n) (hγ : 0 < γ) (c : Control u v K)
    (i : Fin n) (T : Finset (Fin n)) (h : ∀ j ∈ T, size u v j ≤ γ*size u v i) :
    |∑ j ∈ T, center d G u i j| ≤ farFee d G γ u v i := by
  have hN : 0 ≤ (N n d)⁻¹ := by unfold N; positivity
  have ha (j) : 0 ≤ adjacencyEntry G i j := by unfold adjacencyEntry; split <;> norm_num
  have ht (j) : 0 ≤ (adjacencyEntry G i j+(N n d)⁻¹)*v j :=
    mul_nonneg (add_nonneg (ha j) hN) (c.wt j).1
  have he : (∑ j, (adjacencyEntry G i j+(N n d)⁻¹)*v j) =
      row G v i + (∑ j, v j)/N n d := by
    simp only [add_mul,sum_add_distrib,← mul_sum,adjacencyEntry,ite_mul,
      one_mul,zero_mul,← sum_filter,row,neighbors,div_eq_mul_inv]
    <;> ring
  unfold farFee
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he' := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ T) (fun j _ _ => ht j)) (mul_nonneg hγ.le (c.price_pos i))
  refine le_trans ?_ he'
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h₁ : |adjacencyEntry G i j-(N n d)⁻¹| ≤ adjacencyEntry G i j+(N n d)⁻¹ := by
    simpa [abs_of_nonneg (ha j), abs_of_nonneg hN] using abs_sub (adjacencyEntry G i j) ((N n d)⁻¹)
  have h₂ : |u j| ≤ v j*(γ*size u v i) :=
    (c.scaled_abs j).symm.le.trans (mul_le_mul_of_nonneg_left (h j hj) (c.wt j).1)
  rw [center,abs_mul,abs_mul,c.price_eq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) h₂ (abs_nonneg _)
    (mul_nonneg (add_nonneg (ha j) hN) (abs_nonneg _))).trans_eq ?_
  ring
end
end Transition.Field
#print axioms Transition.Field.far_band
