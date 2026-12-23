import Transition.GeometryDiff

namespace Transition.Field
noncomputable section
open Real Finset Classical Filter
variable {x y : ℝ} {I : Type} [Fintype I]

theorem log_difference (hy : 0 < y) (h : y ≤ x) :
    2*(x-y) ≤ (x+y)*(log x-log y) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  let F (t : ℝ) := (t+y)*(log t-log y)-2*(t-y)
  let A (t : ℝ) := log t-log y+(t+y)/t-2
  have hd (t : ℝ) (ht : t ∈ Set.Icc y x) : HasDerivAt F (A t) t := by
    have hp : 0 < t := hy.trans_le ht.1
    have h₁ := ((hasDerivAt_id' t).add_const y).mul
      ((Real.hasDerivAt_log hp.ne').sub_const (log y))
    have h₂ := ((hasDerivAt_id' t).sub_const y).const_mul (2:ℝ)
    convert h₁.sub h₂ using 1
    unfold A
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F A h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  have hp := hy.trans ht.1
  have h₁ := log_le_sub_one_of_pos (div_pos hy hp)
  rw [log_div hy.ne' hp.ne'] at h₁
  have ha : 0 ≤ A t := by
    unfold A
    rw [add_div,div_self hp.ne']
    linarith
  unfold F at he
  simp only [sub_self,mul_zero,sub_zero] at he
  linarith only [he,mul_nonneg ha (sub_nonneg.mpr h.le)]

theorem entropy_gap_of_le (hy : 0 < y) (h : y ≤ x) :
    2*(x-y)^2/(x+y) ≤ (x-y)*(log x-log y) := by
  have hx := hy.trans_le h
  rw [div_le_iff₀ (by positivity : 0 < x+y)]
  linarith only [mul_le_mul_of_nonneg_left (log_difference hy h) (sub_nonneg.mpr h)]

theorem entropy_gap (hx : 0 < x) (hy : 0 < y) :
    2*(x-y)^2/(x+y) ≤ (x-y)*log (x/y) := by
  rw [log_div hx.ne' hy.ne']
  rcases le_total y x with h|h
  · exact entropy_gap_of_le hy h
  · have hh := entropy_gap_of_le hx h
    rw [add_comm y x,← neg_sub x y,neg_sq,← neg_sub (log x) (log y),neg_mul_neg] at hh
    exact hh

theorem weighted_jensen (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = ∑ i, q i) :
    (∑ i, q i*log (p i/q i)) ≤ 0 ∧ 0 ≤ ∑ i, p i*log (p i/q i) := by
  have h₁ (i : I) : q i*log (p i/q i) ≤ p i-q i := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hq i).le
    rwa [mul_sub,mul_div_cancel₀ _ (hq i).ne',mul_one] at hh
  have h₂ (i : I) : p i-q i ≤ p i*log (p i/q i) := by
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos (hp i) (hq i))) (hp i).le
    rwa [inv_div,mul_sub,mul_div_cancel₀ _ (hp i).ne',mul_one] at hh
  have he : (∑ i, (p i-q i)) = 0 := by rw [sum_sub_distrib,h,sub_self]
  exact ⟨(sum_le_sum fun i _ => h₁ i).trans_eq he,
    he.symm.le.trans (sum_le_sum fun i _ => h₂ i)⟩

theorem weighted_l1 (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = ∑ i, q i) :
    (∑ i, |p i-q i|)^2 ≤ (∑ i, q i)*(∑ i, (p i-q i)*log (p i/q i)) := by
  let a := ∑ i, |p i-q i|
  let b := ∑ i, q i
  have hb : 0 ≤ b := sum_nonneg (fun i _ => (hq i).le)
  by_cases hi : Nonempty I
  · have hb' : 0 < b := sum_pos (fun i _ => hq i) univ_nonempty
    have hh (i : I) : 4*a*b*|p i-q i| ≤ a^2*(p i+q i)+
        (2*b^2)*((p i-q i)*log (p i/q i)) := by
      have h₁ := entropy_gap (hp i) (hq i)
      have h₂ := sq_nonneg (a*(p i+q i)-2*b*|p i-q i|)
      have hv := add_pos (hp i) (hq i)
      rw [sub_sq,mul_pow _ |p i-q i|,sq_abs] at h₂
      rw [div_le_iff₀ hv] at h₁
      apply le_of_mul_le_mul_left _ hv
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)]
    have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,h] at hs
    change a^2 ≤ b*_
    apply le_of_mul_le_mul_left _ hb'
    change 4*a*b*a ≤ a^2*(b+b)+(2*b^2)*_ at hs
    linarith only [hs]
  · haveI : IsEmpty I := not_nonempty_iff.mp hi
    simp
end
end Transition.Field
#print axioms Transition.Field.weighted_l1

