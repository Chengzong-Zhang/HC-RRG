import Transition.GeometryVacancyFieldTailShift
import Transition.GeometryVacancyFineNear

namespace Transition.Band
noncomputable section
open Classical Finset Real

/-- The two consecutive pointwise inequalities on a good strong site in
the middle regime, including the shifted logistic argument. -/
def TailSiteShiftBound : Prop :=
  ∀ {d : ℕ} {l τ α C M δ : ℝ} {z : Star d},
    Aligned l z → 0 < l → l ≤ 1.05 → 1 ≤ C → τ ≤ α → jointSmall C ≤ α →
    α < z.1 → 0 ≤ M → δ ≤ 0.01 →
    (1-z.1)*(M-δ) ≤ ∑ j, lower τ (z.2 j) →
    let a := jointSmall C
    let k := ∑ j, tailIndicator (fun p => α < p) (z.2 j)
    let b := log l-M+δ
    h b ≤ 0.52 ∧ z.1 ≤ h (b-a*k) ∧ h (b-a*k) ≤ h b-a^2*k/3

theorem tail_site_shift_bound_proved : TailSiteShiftBound := by
  intro d l τ α C M δ z hz hl hl' hC hτα hα hp hM hδ hg a k b
  have harg : b ≤ 0.06 := by linarith only [log_le_sub_one_of_pos hl,hl',hM,hδ]
  have hmono : h b ≤ h 0.06 :=
    sub_nonpos.mp (Field.logistic_shift (by norm_num : (0:ℝ) ≤ 0) (sub_nonpos.mpr harg))
  have hθ := hmono.trans ((Field.Fine.Refined.logistic_upper
    (show (0:ℝ) ≤ 0.06 by norm_num)).trans (by norm_num : 1/2+0.06/4 ≤ (0.52:ℝ)))
  have hsite := (hz.shifted_tail_site (m:=M-δ) hl hl' hC hτα hα hp).2.2 hg |>.1
  have heq : log l-(M-δ)-a*k = b-a*k := by unfold b; ring
  have hsite' : z.1 ≤ h (b-a*k) := by
    change z.1 ≤ h (log l-(M-δ)-a*k) at hsite
    rwa [heq] at hsite
  have ha : 0 ≤ a := by unfold a jointSmall; positivity
  have hk : 0 ≤ k := sum_nonneg fun j _ => by unfold tailIndicator; split <;> norm_num
  have hlow : a ≤ h (b-a*k) := hα.trans (hp.le.trans hsite')
  have hgap : 1/3 ≤ 1-h b := by linarith only [hθ]
  have he : h b-h (b-a*k) = h (b-a*k)*(1-h b)*(exp (a*k)-1) := by
    unfold h
    rw [exp_sub]
    field_simp
    ring
  have hprod := mul_le_mul hlow hgap (by norm_num : (0:ℝ) ≤ 1/3) (ha.trans hlow)
  have hex : a*k ≤ exp (a*k)-1 := by linarith only [add_one_le_exp (a*k)]
  have hp' := mul_le_mul hprod hex (mul_nonneg ha hk)
    (mul_nonneg (ha.trans hlow) (by linarith only [hgap]))
  exact ⟨hθ,hsite',by linarith only [he,hp']⟩

end
end Transition.Band

#print axioms Transition.Band.tail_site_shift_bound_proved

