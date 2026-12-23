import Transition.GeometryGibbs

namespace Transition
open P8Hardcore Finset Classical
noncomputable section
variable {ι : Type} {A B ρ M : ℝ}

/-- A bounded linear form attains its lower bound at a vertex of the box. -/
theorem cut_linear (T : Finset ι) (x w : ι → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ M) (hM : 0 ≤ M)
    (h : ∀ U ⊆ T, -A ≤ ∑ i ∈ U, w i) :
    -(M*A) ≤ ∑ i ∈ T, x i*w i := by
  let U := T.filter (fun i => w i < 0)
  have hU := h U (filter_subset _ _)
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left hU hM).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s:=U) (f:=fun i => M*w i) (g:=fun i => x i*w i) ?_).trans ?_
  · intro i hi
    obtain ⟨hit,hw⟩ := mem_filter.mp hi
    exact mul_le_mul_of_nonpos_right (hx i hit).2 hw.le
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi hi'
    exact mul_nonneg (hx i hi).1 (le_of_not_gt (fun hw => hi' (mem_filter.mpr ⟨hi,hw⟩)))

theorem cut_weighted (T : Finset ι) (x y : ι → ℝ) (a : ι → ι → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ M) (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ M)
    (hM : 0 ≤ M)
    (h : ∀ U ⊆ T, ∀ V ⊆ T, ρ*U.card*V.card - B*(U.card+(V.card:ℝ)) ≤
      ∑ i ∈ U, ∑ j ∈ V, a i j) :
    let X := ∑ i ∈ T, x i
    let Y := ∑ j ∈ T, y j
    ρ*X*Y - B*M*(X+Y) ≤ ∑ i ∈ T, x i*(∑ j ∈ T, a i j*y j) := by
  intro X Y
  have h₁ (V : Finset ι) (hV : V ⊆ T) :
      -(B*X) ≤ ∑ j ∈ V, ((∑ i ∈ T, x i*a i j) - ρ*X + B*M) := by
    have hw (U : Finset ι) (hU : U ⊆ T) :
        -(B*V.card) ≤ ∑ i ∈ U, ((∑ j ∈ V, a i j) - ρ*V.card + B) := by
      rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      linarith only [h U hU V hV]
    have hh := cut_linear T x (fun i => (∑ j ∈ V, a i j) - ρ*V.card + B) hx hM hw
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,mul_sum] at hh
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sum_comm]
    unfold X
    linarith only [hh]
  have hh := cut_linear T y (fun j => (∑ i ∈ T, x i*a i j) - ρ*X + B*M) hy hM h₁
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,mul_sum] at hh
  have he : (∑ j ∈ T, ∑ i ∈ T, y j*(x i*a i j)) =
      ∑ i ∈ T, x i*(∑ j ∈ T, a i j*y j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he] at hh
  unfold Y
  linarith only [hh]

end
end Transition
#print axioms Transition.cut_weighted
