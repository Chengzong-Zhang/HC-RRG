import Transition.EscapeSlope

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {d : ℕ} {F c : ℝ}

theorem factorial_large (r : SharpDegree d) :
    exp (0.21*L d) ≤ ((K d).factorial:ℝ) := by
  let m := K d / 2
  have hm : 2*m ≤ K d := by unfold m; omega
  have hm' : K d ≤ 2*m+1 := by unfold m; omega
  have h₁ : 0.001*L d < (K d:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (K d:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast hm'
  have h₃ : exp 500 ≤ (m:ℝ) := by linarith [r.huge,exp_pos 500]
  have h₄ : 0.21*L d ≤ m*500 := by linarith [r.hL]
  have hp : m^m ≤ (K d).factorial := by
    calc
      _ ≤ m.factorial*(m+1)^m := (Nat.pow_le_pow_left (Nat.le_succ _) m).trans
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
      _ ≤ (m+m).factorial := Nat.factorial_mul_pow_le_factorial
      _ ≤ _ := Nat.factorial_le (by omega)
  refine (exp_le_exp.mpr h₄).trans ?_
  rw [exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_nonneg _) h₃ m).trans (by exact_mod_cast hp)

theorem exp_tail (r : SharpDegree d) (hp : 0 ≤ F) (hF : F ≤ 0.06) :
    exp F ≤ (∑ i ∈ range (K d), F^i/i.factorial) + 2*eps d := by
  have hu : F ≤ 1 := by linarith
  refine (exp_bound' hp hu r.ks.1).trans (add_le_add le_rfl ?_)
  have hk : (1:ℝ) ≤ K d := by exact_mod_cast r.ks.1
  have hf : 1 ≤ (K d).factorial := Nat.factorial_pos _
  have hr : 1 ≤ eps d*((K d).factorial:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (factorial_large r) (exp_nonneg (-0.202*L d)))
    rw [eps,← exp_add,one_le_exp_iff]
    linarith [r.hL]
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_one₀ hp hu (n:=K d))
    (show 0 ≤ (K d:ℝ)+1 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (K d)),hk]

theorem fact_step (i : ℕ) :
    ((i:ℝ)+1)*(c*(F^(i+1)/(i+1).factorial)) = F*(c*(F^i/i.factorial)) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  have hi : (0:ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  <;> ring

theorem series_lower (x : ℕ → ℝ) (h₀ : x 0 = c) (hp : 0 ≤ F) (hF : F ≤ 0.06)
    (h : ∀ i < K d, F*(x i-eps d) ≤ ((i:ℝ)+1)*x (i+1) + eps d) :
    ∀ i ≤ K d, c*(F^i/i.factorial)-2*eps d ≤ x i := by
  intro i
  have he : 0 ≤ eps d := exp_nonneg _
  induction i with
  | zero => intro _; simp [h₀,he]
  | succ i ih =>
    intro hi
    have h₁ := mul_le_mul_of_nonneg_left (ih (by omega)) hp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    rw [mul_sub,fact_step]
    linarith only [h₁,h i hi,he,mul_le_mul_of_nonneg_right hF he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) he]

theorem series_weighted (r : SharpDegree d) (x : ℕ → ℝ) (h₀ : x 0 = c)
    (hc : 0 ≤ c) (hc' : c ≤ 2*L d) (hp : 0 ≤ F) (hF : F ≤ 0.06)
    (h : ∀ i < K d, F*(x i-eps d) ≤ ((i:ℝ)+1)*x (i+1) + eps d) :
    c*(exp F-1)-6*L d*eps d ≤ F*∑ i ∈ range (K d), x i/((i:ℝ)+1) := by
  have he : 0 ≤ eps d := exp_nonneg _
  have hc₀ := mul_le_mul_of_nonneg_left (exp_tail r hp hF) hc
  have hc₁ := mul_le_mul_of_nonneg_right hc' he
  let f := fun i : ℕ => c*(F^i/i.factorial)
  have hs (i : ℕ) (hi : i ∈ range (K d)) :
      f (i+1) - 2*eps d ≤ F*(x i/((i:ℝ)+1)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    unfold f
    rw [mul_sub,fact_step,mul_left_comm ((i:ℝ)+1) F,mul_div_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (series_lower x h₀ hp hF h i
      (mem_range.mp hi).le) hp,he,mul_le_mul_of_nonneg_right hF he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) he]
  have hh := sum_le_sum hs
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  conv_rhs at hh => rw [← mul_sum]
  have heq : (∑ i ∈ range (K d), f i) + f (K d) =
      (∑ i ∈ range (K d), f (i+1)) + c := by
    rw [← sum_range_succ,sum_range_succ']
    simp [f]
  have hn : 0 ≤ f (K d) := by unfold f; positivity
  rw [mul_add,mul_sum] at hc₀
  linarith only [hc₀,hc₁,hh,heq,hn,mul_le_mul_of_nonneg_right r.ks.2 he]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.series_weighted
