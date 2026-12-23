import Transition.GeometryVacancyFineNearHigh
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


theorem logistic_inc : Monotone h := by
  intro a b hab
  rw [h,h,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [exp_le_exp.mpr hab]

theorem deficit_site (e : Supersolution G l p) {i : Fin n} (hi : i ∈ strong p) :
    0.22*z l (p i) ≤ l/(1+l)-p i := by
  have hz : 0 ≤ z l (p i) := le_trans (sum_nonneg fun j _ => (e.sites j).1.le) (e.row_le i)
  rcases hz.eq_or_lt with h0|h0
  · rw [← h0,mul_zero]
    exact sub_nonneg.mpr (e.sites i).2
  have hb : log l-z l (p i) < log l := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope h logisticD hb
    (fun t _ => (logistic_hasDeriv t).continuousAt.continuousWithinAt)
    (fun t _ => logistic_hasDeriv t)
  have hl : h (log l) = l/(1+l) := by rw [h,exp_log e.activity]
  have ha := logistic_inc hx.1.le
  have hc := logistic_inc hx.2.le
  rw [e.logistic] at ha
  rw [hl] at hc
  have hu : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by linarith [e.activity])).mpr
    (by linarith [e.bounded])
  have h₀ : 0.35 ≤ h x := (mem_filter.mp hi).2.le.trans ha
  have h₁ : 0.22 ≤ logisticD x := by
    unfold logisticD
    nlinarith [hc.trans hu]
  rw [eq_div_iff (sub_pos.mpr hb).ne',hl,e.logistic] at he
  linarith only [he,mul_le_mul_of_nonneg_right h₁ hz]

theorem row_high_bound (e : Supersolution G l p) (H : Finset (Fin n)) (i : Fin n) :
    row G (low (· ∈ H) p) i ≤ (1-p i)*z l (p i) := by
  have hs : 0 < 1-p i := by linarith [(e.range i).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.dominates i) hs.le)
  rw [branch,mul_sum]
  apply sum_le_sum
  intro j hj
  have h₁ : 0 < 1-p j/(1-p i) := sub_pos.mpr ((div_lt_one hs).mpr
    (by linarith only [e.edges i j (mem_filter.mp hj).2]))
  have h₂ : p j/(1-p i) ≤ phi (p i) (p j) := by
    unfold phi
    linarith only [log_le_sub_one_of_pos h₁]
  refine le_trans ?_ ((div_le_iff₀ hs).mp h₂ |>.trans_eq (mul_comm _ _))
  unfold low
  split
  · exact (e.sites j).1.le
  exact le_rfl

theorem charged (e : Supersolution G l p) (d : ℕ) (H : Finset (Fin n)) :
    0.22*(∑ i, (degreeInto G (top p) i:ℝ)*low (· ∈ H) p i)/N n d ≤
      deficit d (l/(1+l)) p := by
  rw [← row_symm,mul_sum,deficit]
  apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
  refine (sum_le_sum (g:=fun i => l/(1+l)-p i) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (top_sub p) (fun i _ _ => sub_nonneg.mpr (e.sites i).2))
  intro i hi
  have h₁ : 0 ≤ z l (p i) := le_trans (sum_nonneg fun j _ => (e.sites j).1.le) (e.row_le i)
  refine le_trans ?_ (deficit_site e (top_sub p hi))
  exact mul_le_mul_of_nonneg_left ((row_high_bound e H i).trans
    (mul_le_of_le_one_left h₁ (sub_le_self _ (e.sites i).1.le))) (by norm_num)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.row_high_bound
#print axioms Transition.Field.Fine.Refined.charged
