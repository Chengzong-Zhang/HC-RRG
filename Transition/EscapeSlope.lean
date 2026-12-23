import Transition.EscapeDegree
import Transition.GeometryMin

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter Set
variable {d : ℕ} {s β b F : ℝ}

structure SharpDegree (d : ℕ) : Prop extends BirthDegree d where
  huge : 4000*(exp 500+2) ≤ L d
  turn : 20*(1/L d+log (L d)/L d) ≤ 0.001

theorem sharp_degree : ∀ᶠ d in atTop, SharpDegree d := by
  have ht : Tendsto (fun d => 20*(1/L d + Real.log (L d)/L d)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=(20:ℝ))).mul (geom_inv.add geom_ll)
  filter_upwards [birth_degree,geom_log.eventually (eventually_ge_atTop (4000*(exp 500+2))),
    ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<0.001))] with d hd h₁ h₂
  exact ⟨hd,h₁,h₂⟩

theorem SharpDegree.tH (r : SharpDegree d) (hs : Scale d s) (hb : Turn d s β)
    (h : b ≤ β) : Transition.h b ≤ 0.501 := by
  have h₁ : b ≤ 0.001 := h.trans ((turn_bound r.hd r.hL hs hb).trans r.turn)
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-b)) (exp_pos b).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h₂
  unfold Transition.h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (exp_nonneg b)]

theorem SharpDegree.eps_small (r : SharpDegree d) : eps d ≤ 0.0001 := by
  unfold eps
  rw [show -0.202*L d = -(0.202*L d) by ring,exp_neg,inv_eq_one_div,
    div_le_iff₀ (exp_pos _)]
  linarith [r.hL,add_one_le_exp (0.202*L d)]

theorem SharpDegree.ks (r : SharpDegree d) : 0 < K d ∧ (K d:ℝ) ≤ L d := by
  have hl := r.hL
  unfold K
  exact ⟨Nat.floor_pos.mpr (by linarith),(Nat.floor_le (by linarith : 0 ≤ 0.001*L d)).trans
    (by linarith)⟩

theorem slope_at_turn (r : SharpDegree d) (hs : Scale d s) (hb : Turn d s β)
    (hx : 0 < F) (hu : F ≤ 0.06) : 0 ≤ slope d s F β := by
  have hl : 0 < L d := by linarith [r.hL]
  have h1 : 0 < 1/L d := by positivity
  have h4 : 1/L d ≤ 4/L d := div_le_div_of_nonneg_right (by norm_num) hl.le
  have h4' : 4/L d ≤ 0.09 := (div_le_iff₀ hl).mpr (by linarith [r.hL])
  obtain ⟨hl₀,hu₀,_⟩ := scale_sandwich r.hd r.hL hs
  rcases le_total F (1/L d) with hh | hh
  · exact (hb.2.2.1 _ ⟨le_rfl,h4⟩).trans
      (slope_left r.hL hs.1 hu₀ β ⟨hx,hh⟩ ⟨h1,le_rfl⟩ hh)
  rcases le_total F (4/L d) with ht | ht
  · exact hb.2.2.1 _ ⟨hh,ht⟩
  have ht' : β ≤ 0.1 := by linarith [hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  exact (hb.2.2.1 _ ⟨h4,le_rfl⟩).trans
    (slope_right r.hL hl₀ hb.1.le ht' ⟨le_rfl,h4'⟩ ⟨ht,by linarith⟩ ht)

theorem slope_lower (r : SharpDegree d) (hs : Scale d s) (hb : Turn d s β)
    (hlo : -0.1 ≤ b) (hhi : b ≤ β - power d (-0.2))
    (hx : 0 < F) (hu : F ≤ 0.06) :
    L d*power d (-0.2)/3 ≤ slope d s F b := by
  have hd := r.hd
  have hL := r.hL
  have h₀ := slope_at_turn r hs hb hx hu
  have hv : 0 < power d (-0.2) := by unfold power; positivity
  have h : 0 ≤ β-b := by linarith
  have he : exp (β-F) ≤ 1.05 :=
    (Real.exp_le_exp.mpr (show β-F ≤ Real.log 1.05 by linarith [hb.2.1])).trans_eq
      (Real.exp_log (by norm_num))
  have he' : exp (b-F) ≤ 1.05 := (Real.exp_le_exp.mpr (by linarith : b-F ≤ β-F)).trans he
  have ht : 0.84 ≤ exp (b-F) := by linarith [Real.add_one_le_exp (b-F)]
  have hdif := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β-b)) (exp_pos (b-F)).le
  rw [← Real.exp_add,show β-b+(b-F) = β-F by ring] at hdif
  have hδ : 0.19*(β-b) ≤ Transition.h (β-F) - Transition.h (b-F) := by
    unfold Transition.h
    rw [div_sub_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
    have hp := mul_le_mul (by linarith : 1 + exp (β-F) ≤ 2.05)
      (by linarith : 1 + exp (b-F) ≤ 2.05) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 0.19*(β-b)),
      mul_le_mul_of_nonneg_right ht h,hdif,h]
  have hh := (scale_sandwich hd hL hs).1
  unfold slope at h₀ ⊢
  linarith only [h₀,mul_le_mul_of_nonneg_left hδ hs.1.le,mul_le_mul_of_nonneg_right hh h,
    mul_le_mul_of_nonneg_right hL h,h,mul_le_mul_of_nonneg_left
      (show power d (-0.2) ≤ β-b by linarith) (by linarith : 0 ≤ L d)]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.slope_lower
#print axioms Transition.EscapeMarks.sharp_degree
