import Transition.GeometryVacancyTiny
import Transition.GeometryDiff

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {s b x B : ℝ} {d : ℕ} {β : ℝ}

def exterior (d : ℕ) (b B x : ℝ) := 0 < x ∧ x*exp x = exp b*d*exp (-B)

theorem exterior_exists (hd : 0 < d) (b B : ℝ) : ∃! x, exterior d b B x := by
  let K := exp b*d*exp (-B)
  have hk : 0 < K := by unfold K; positivity
  have hg : Continuous (fun x : ℝ => x*exp x) := continuous_id.mul continuous_exp
  obtain ⟨x,_,he⟩ := intermediate_value_Icc hk.le hg.continuousOn
    (show K ∈ Set.Icc (0*exp 0) (K*exp K) from
      ⟨by simpa using hk.le,le_mul_of_one_le_right hk.le (one_le_exp_iff.mpr hk.le)⟩)
  change x*exp x = K at he
  have hx : 0 < x := pos_of_mul_pos_left (he.symm ▸ hk : 0 < x*exp x) (exp_nonneg _)
  have hlt {y z : ℝ} (hy : 0 < y) (hyz : y < z) :
      y*exp y < z*exp z :=
    mul_lt_mul hyz (exp_le_exp.mpr hyz.le) (exp_pos _) (hy.trans hyz).le
  refine ⟨x,⟨hx,he⟩,fun y hy => ?_⟩
  rcases lt_trichotomy y x with h|h|h
  · exact False.elim ((hlt hy.1 h).ne (hy.2.trans he.symm))
  · exact h
  · exact False.elim ((hlt hx h).ne (he.trans hy.2.symm))

theorem exterior_log (hd : 0 < d) (hx : exterior d b B x) :
    B+x = L d+b-log x := by
  have h := congrArg Real.log hx.2
  rw [log_mul hx.1.ne' (exp_pos _).ne',log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (exp_pos _).ne'
      (Nat.cast_ne_zero.mpr hd.ne'),log_exp] at h
  unfold L
  linarith

theorem exterior_small (r : Vacancy.Ready d β) (hx : exterior d b B x)
    (hb : exp b ≤ 1.05) (hB : (1+β/5)*L d ≤ B) :
    x ≤ 1.05*power d (-β/5) := by
  refine (le_mul_of_one_le_right hx.1.le (one_le_exp_iff.mpr hx.1.le)).trans ?_
  rw [hx.2,mul_assoc]
  refine mul_le_mul hb ?_ (by positivity) (by norm_num)
  rw [power,rpow_def_of_pos r.hp]
  nth_rw 1 [← exp_log r.hp]
  rw [← exp_add,exp_le_exp]
  unfold L at hB
  linarith

theorem logistic_difference (b : ℝ) (hx : 0 < x) :
    h b - h (b-x) ≤ x := by
  have he : h b - h (b-x) = h b*(1-h (b-x))*(1-exp (-x)) := by
    unfold h
    rw [show b-x=b+(-x) by ring,exp_add]
    field_simp
    ring
  rw [he]
  have h₀ := h_bounds b
  have h₁ := h_bounds (b-x)
  have h₂ := one_sub_le_exp_neg x
  have h₃ : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  exact (mul_le_of_le_one_left h₃
    ((mul_le_of_le_one_right h₀.1.le (sub_le_self _ h₁.1.le)).trans h₀.2.le)).trans
    (by linarith)

theorem logistic_lower_activity (hb : 0.48 ≤ h b) : -0.09 ≤ b := by
  rw [h,le_div_iff₀ (by positivity)] at hb
  have he : (exp b)⁻¹ ≤ 1.09 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  have hl := one_sub_inv_le_log_of_pos (exp_pos b)
  rw [log_exp] at hl
  linarith

theorem exterior_profile {M : ℝ} (hd : 0 < d) (hx : exterior d b B x) (hs : 0 ≤ s)
    {δ : ℝ} (hb : B ≤ s*h b+δ) :
    slope d s x b ≤ δ+s*x ∧ |(B+M)-(L d+b-log x)| ≤ |M|+x := by
  have he := exterior_log hd hx
  refine ⟨?_,?_⟩
  · unfold slope
    linarith only [hb,he,mul_le_mul_of_nonneg_left (logistic_difference b hx.1) hs]
  · rw [← he,add_sub_add_left_eq_sub]
    simpa [abs_of_pos hx.1] using abs_sub M x
end
end Transition.Field
#print axioms Transition.Field.exterior_exists
#print axioms Transition.Field.exterior_profile
