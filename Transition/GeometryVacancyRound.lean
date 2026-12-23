import Transition.GeometryVacancyMoments

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {d : ℕ}

def rounded (d : ℕ) (x : ℝ) := (⌊x*d^3⌋₊:ℝ)/(d:ℝ)^3

theorem rounded_bounds (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rounded d x ∧ rounded d x ≤ x ∧ x-rounded d x ≤ 1/(d:ℝ)^3 := by
  have hp : (0:ℝ)<d := by positivity
  have hq : (0:ℝ)<(d:ℝ)^3 := by positivity
  unfold rounded
  refine ⟨by positivity,(div_le_iff₀ hq).mpr (Nat.floor_le (by positivity)),?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hq,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem rounded_factor (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.514) :
    1-x ≤ 1-rounded d x ∧ 1-rounded d x ≤ (1-x)*exp (3/(d:ℝ)^3) := by
  obtain ⟨_,h₁,h₂⟩ := rounded_bounds hd hx
  refine ⟨sub_le_sub le_rfl h₁,?_⟩
  have hm : 0 ≤ 1-x := by linarith
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3/(d:ℝ)^3)) hm
  simp only [div_eq_mul_inv] at h₂ ht ⊢
  linarith only [h₂,ht,(show 0 ≤ ((d:ℝ)^3)⁻¹ by positivity),mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ ((d:ℝ)^3)⁻¹)]

theorem rounded_products {I : Type} (S : Finset I) (w : I → ℝ) (hd : 0 < d)
    (hs : S.card ≤ d) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 0.514) :
    (∏ i ∈ S, (1-w i)) ≤ ∏ i ∈ S, (1-rounded d (w i)) ∧
    (∏ i ∈ S, (1-rounded d (w i))) ≤ (∏ i ∈ S, (1-w i))*exp (3/(d:ℝ)^2) := by
  have h₀ : ∀ i ∈ S, 0 ≤ 1-w i := fun i hi => by linarith [(hw i hi).2]
  have hf (i : I) (hi : i ∈ S) := rounded_factor hd (hw i hi).1 (hw i hi).2
  refine ⟨prod_le_prod h₀ (fun i hi => (hf i hi).1),?_⟩
  refine (prod_le_prod (fun i hi => (h₀ i hi).trans (hf i hi).1)
    (fun i hi => (hf i hi).2)).trans ?_
  rw [prod_mul_distrib,prod_const,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg h₀)
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (show 0 ≤ 3/(d:ℝ)^3 by positivity)).trans_eq ?_
  field_simp
  ring

theorem rounded_mass {I : Type} [Fintype I] [Nonempty I] (w : I → ℝ) (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ((d:ℝ)/Fintype.card I)*((∑ i, w i)-∑ i, rounded d (w i)) ∧
    ((d:ℝ)/Fintype.card I)*((∑ i, w i)-∑ i, rounded d (w i)) ≤ 1/(d:ℝ)^2 := by
  have h := fun i => (rounded_bounds hd (hw i)).2
  have h₀ : 0 ≤ (d:ℝ)/Fintype.card I := by positivity
  refine ⟨mul_nonneg h₀ (sub_nonneg.mpr (sum_le_sum (fun i _ => (h i).1))),?_⟩
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => (h i).2)) h₀).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

end
end Transition.Vacancy
#print axioms Transition.Vacancy.rounded_products
#print axioms Transition.Vacancy.rounded_mass
