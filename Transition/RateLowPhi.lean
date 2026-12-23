import Transition.GeometryVacancyFieldLocal
import Transition.RateHighSample

namespace Transition.Field
noncomputable section
open Real Finset Classical Filter
variable {d : ℕ} {s t B l D : ℝ} {I : Type}

theorem rate_phi_cost (hs : 0 ≤ s) (ht : 0 ≤ t) (hL : 0 < L d)
    (hst : 1/(2*L d) ≤ 1-s-t) :
    0 ≤ phi s t-phi 0 t ∧ phi s t-phi 0 t ≤ 2*L d*s*t := by
  have h₂ : 0 < 1-s-t := lt_of_lt_of_le (by positivity) hst
  have h : 0 < 1-s := by linarith
  have hh : 0 < 1-t/(1-s) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have h₁ : 0 < 1-t := by linarith
  have he : phi s t-phi 0 t = log (1+s*t/(1-s-t)) := by
    unfold phi
    rw [sub_zero,div_one,neg_sub_neg,← log_div h₁.ne' hh.ne']
    congr 1
    rw [show 1-t/(1-s)=(1-s-t)/(1-s) by field_simp]
    field_simp
    ring
  have hv : s*t/(1-s-t) ≤ 2*L d*s*t := by
    rw [div_le_iff₀ h₂]
    have h₀ := (div_le_iff₀ (by positivity : 0 < 2*L d)).mp hst
    linarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg hs ht)]
  rw [he]
  exact ⟨log_nonneg (le_add_of_nonneg_right (by positivity)),by
    linarith only [hv,log_le_sub_one_of_pos (by positivity : 0 < 1+s*t/(1-s-t))]⟩

theorem rate_phi_split (hs : 0 ≤ s) (ht : 0 ≤ t) (hL : 0 < L d)
    (hst : 1/(2*L d) ≤ 1-s-t) (hD : D ≤ 0.001) (a : Prop) (ha : ¬a → t ≤ D) :
    let w := if a then t else 0
    let m := if a then 0 else t
    0 ≤ phi s t + log (1-w)-m ∧
    phi s t + log (1-w)-m ≤ 2*L d*s*t + 2*D*m := by
  intro w m
  have h := rate_phi_cost hs ht hL hst
  simp only [phi,sub_zero,div_one] at h
  by_cases hh : a
  · simp only [w,m,if_pos hh,phi]; constructor <;> linarith
  · have h₁ := insertion_mean_log_bounds ht ((ha hh).trans hD) zero_le_one le_rfl
    simp only [one_mul] at h₁
    simp only [w,m,if_neg hh,phi,sub_zero,log_one]
    constructor <;> linarith only [h.1,h.2,h₁.1,h₁.2,mul_le_mul_of_nonneg_right (ha hh) ht]

theorem rate_branch (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hp : ∀ i, 0 < p i ∧ 1/(2*L d) ≤ 1-s-p i)
    (ha : ∀ i, ¬A i → p i ≤ D)
    (hs : 0 < s) (hD : D ≤ 0.001) (hL : 0 < L d) :
    let Z := ∑ j ∈ T, phi s (p j)
    let U := ∏ j ∈ T, (1-high A p j)
    let M := ∑ j ∈ T, low A p j
    0 < U ∧ 0 ≤ Z+log U-M ∧ Z+log U-M ≤ 2*L d*s*Z+2*D*M := by
  intro Z U M
  have he (j : I) : s+p j < 1 := by linarith [(hp j).2,show 0 < 1/(2*L d) by positivity]
  have h (j : I) : 0 < 1-high A p j := by
    unfold high
    split <;> linarith [he j]
  have hz : (∑ j ∈ T, p j) ≤ Z :=
    sum_le_sum (fun j _ => phi_lower hs.le (hp j).1.le (he j))
  have hk (j : I) := rate_phi_split hs.le (hp j).1.le hL (hp j).2 hD (A j) (ha j)
  refine ⟨prod_pos (fun j _ => h j),?_⟩
  unfold Z U M
  rw [log_prod T _ (fun j _ => (h j).ne'),← sum_add_distrib,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun j _ => (hk j).1),?_⟩
  refine le_trans (sum_le_sum (fun j _ => (hk j).2)) ?_
  simp only [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl

theorem rate_low_log_cost (hs : 0 < s) (hs' : s ≤ 1/L d^10)
    (hl : 0 < l) (hl' : l ≤ L d) (hL : 100 ≤ L d) :
    s*z l s ≤ 12*Real.log (L d)/L d^10 := by
  have hp : 0 < L d := by linarith
  have h₀ : 1 ≤ L d := by linarith
  have he : 1 ≤ log (L d) :=
    (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_d9])
  have hf : 1/L d^10 < 1 := (div_lt_one (by positivity)).mpr
    (lt_of_lt_of_le (by linarith : 1 < L d) (le_self_pow₀ h₀ (by decide)))
  have ht : 0 < 1-s := by linarith
  have hx := log_le_sub_one_of_pos (show 0 < 1/L d^10/s by positivity)
  rw [log_div (by positivity) hs.ne',log_div one_ne_zero (by positivity),log_one,log_pow] at hx
  rw [show (↑(10:ℕ):ℝ) = 10 by norm_num] at hx
  have hy := mul_le_mul_of_nonneg_left hx hs.le
  rw [mul_sub s (1/L d^10/s) 1,mul_div_cancel₀ _ hs.ne'] at hy
  unfold z
  rw [log_div (by positivity) hs.ne',log_mul hl.ne' ht.ne']
  have hm := mul_le_mul_of_nonneg_left
    (add_le_add (log_le_log hl hl') (log_nonpos ht.le (by linarith))) hs.le
  have hn := mul_le_mul_of_nonneg_left hs' (zero_le_one.trans he)
  have hh := div_le_div_of_nonneg_right he (pow_nonneg hp.le 10)
  simp only [div_eq_mul_inv] at hy hn hh ⊢
  linarith only [hm,hy,hn,hh,hs]

end
end Transition.Field
#print axioms Transition.Field.rate_branch
#print axioms Transition.Field.rate_low_log_cost
