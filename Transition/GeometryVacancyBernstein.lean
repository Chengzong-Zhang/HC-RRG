import Transition.GeometryVacancyMoments

namespace Transition.Vacancy
noncomputable section
open Real Finset Classical
variable {C K : Type} [Fintype C] [Fintype K] {M v δ : ℝ}

theorem bounded_mgf (p U : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hU : ∀ c, |U c| ≤ M) (hv : expectation p (fun c => U c^2) ≤ v)
    {t : ℝ} (ht : |t| * M ≤ 1) :
    (∑ c, p c*exp (t*U c)) ≤ exp (t*expectation p U+t^2*v) := by
  have hb (c : C) : p c*exp (t*U c) ≤
      p c + t*(p c*U c) + t^2*(p c*U c^2) := by
    have hm : |t*U c| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hU c) (abs_nonneg _)).trans ht
    refine (mul_le_mul_of_nonneg_left
      (show exp (t*U c) ≤ 1+t*U c+(t*U c)^2 by
        linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hm)).2]) (hp c)).trans_eq ?_
    ring
  refine (sum_le_sum (s:=univ) (fun c _ => hb c)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,hone,← mul_sum,← mul_sum]
  unfold expectation at hv ⊢
  linarith only [Real.add_one_le_exp (t*(∑ c, p c*U c)+t^2*v),
    mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

theorem product_mgf (p U : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hU : ∀ c, |U c| ≤ M) (hv : expectation p (fun c => U c^2) ≤ v)
    {t : ℝ} (ht : |t| * M ≤ 1) :
    (∑ x : K → C, colorWeight p x *
      exp (t*((∑ i, U (x i))-Fintype.card K*expectation p U))) ≤
        exp ((Fintype.card K:ℝ)*t^2*v) := by
  have hh (x : K → C) : colorWeight p x *
      exp (t*((∑ i, U (x i))-Fintype.card K*expectation p U)) =
      (∏ i, (p (x i)*exp (t*U (x i)))) / exp (t*(Fintype.card K*expectation p U)) := by
    rw [colorWeight,mul_sub,exp_sub,prod_mul_distrib,← Real.exp_sum,← mul_sum,mul_div_assoc]
  simp only [hh]
  rw [← sum_div,← Fintype.prod_sum (fun (_ : K) c => p c*exp (t*U c)),prod_const,card_univ]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (sum_nonneg fun c _ => mul_nonneg (hp c) (exp_nonneg _))
    (bounded_mgf p U hp hone hU hv ht) _) (exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_sub]
  congr 1
  ring

theorem product_bound (p U : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1)
    (hM : 0 < M) (hv₀ : 0 ≤ v) (hδ : 0 < δ)
    (hU : ∀ c, |U c| ≤ M) (hv : expectation p (fun c => U c^2) ≤ v) :
    (∑ x : K → C, if (Fintype.card K:ℝ)*δ ≤
        |(∑ i, U (x i))-Fintype.card K*expectation p U| then colorWeight p x else 0) ≤
      2*exp (-(Fintype.card K:ℝ)*δ^2/(4*(v+M*δ))) := by
  let t := δ/(2*(v+M*δ))
  let k := (Fintype.card K:ℝ)
  let X := fun x : K → C => (∑ i, U (x i))-k*expectation p U
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*M ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_one (by positivity : 0 < 2*(v+M*δ))]
    nlinarith only [hv₀,mul_pos hM hδ]
  have h₁ (x : K → C) : (if k*δ ≤ |X x| then colorWeight p x else 0) * exp (t*(k*δ)) ≤
      colorWeight p x * exp (t*X x) + colorWeight p x * exp (-t*X x) := by
    have h0 : 0 ≤ colorWeight p x := prod_nonneg (fun _ _ => hp _)
    split_ifs with h
    · rcases le_abs.mp h with h|h
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)) h0) (by positivity)
      · have hh := mul_le_mul_of_nonneg_left h ht.le
        rw [mul_neg,← neg_mul] at hh
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) h0)
    · rw [zero_mul]; positivity
  have h₂ := sum_le_sum (s:=univ) (fun x _ => h₁ x)
  rw [← sum_mul,sum_add_distrib] at h₂
  have h₃ := product_mgf (K:=K) p U hp hone hU hv (t:=t) (by rwa [abs_of_pos ht])
  have h₄ := product_mgf (K:=K) p U hp hone hU hv (t:=-t) (by rwa [abs_neg,abs_of_pos ht])
  rw [neg_sq] at h₄
  have h₅ : k*t^2*v-t*(k*δ) ≤ -k*δ^2/(4*(v+M*δ)) := by
    have h6 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ M*δ) :
      v ≤ v+M*δ) (show 0 ≤ k*t^2 by unfold k; positivity)
    refine (sub_le_sub h6 (le_refl (t*(k*δ)))).trans_eq ?_
    unfold t
    field_simp
    ring
  refine ((le_div_iff₀ (exp_pos (t*(k*δ)))).mpr (h₂.trans (add_le_add h₃ h₄))).trans ?_
  rw [← two_mul,mul_div_assoc,← exp_sub]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₅) (by norm_num)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.product_bound
