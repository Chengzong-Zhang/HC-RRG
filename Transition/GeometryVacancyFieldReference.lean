import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {a s t p₀ : ℝ}

theorem phi_mono (_hs : 0 ≤ s) (hst : s ≤ t) (ha : 0 ≤ a) (ht : t+a < 1) :
    phi s a ≤ phi t a := by
  have h : 0 < 1-t := by linarith
  have h₁ : 0 < 1-a/(1-t) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  exact neg_le_neg (log_le_log h₁ (sub_le_sub_left
    (div_le_div_of_nonneg_left ha h (by linarith : 1-t ≤ 1-s)) _))

theorem z_order (hl : 0 < l) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (t-s)/(t+s) ≤ z l s-z l t := by
  have hp := hs.trans_le hst
  have h₀ : 0 < 1-s := by linarith
  have h₁ : 0 < 1-t := by linarith
  have hh := one_sub_inv_le_log_of_pos (div_pos hp hs)
  rw [inv_div,log_div hp.ne' hs.ne'] at hh
  have h₂ : (t-s)/(t+s) ≤ (t-s)/t := div_le_div_of_nonneg_left
    (sub_nonneg.mpr hst) hp (by linarith)
  conv_rhs at h₂ => rw [sub_div,div_self hp.ne']
  rw [z,z,log_div (mul_pos hl h₀).ne' hs.ne',log_div (mul_pos hl h₁).ne' hp.ne']
  linarith only [hh,h₂,log_le_log (mul_pos hl h₁)
    (mul_le_mul_of_nonneg_left (by linarith : 1-t ≤ 1-s) hl.le)]

def Reference (d : ℕ) (l p₀ : ℝ) :=
  0 < p₀ ∧ p₀ < 1/2 ∧ z l p₀ = d*phi p₀ p₀

theorem reference_exists (hd : 0 < d) (hl : 0 < l) : ∃ p₀, Reference d l p₀ := by
  let F := fun s : ℝ => s-l*(1-s)*(1-s/(1-s))^d
  have h₀ : F 0 < 0 := by simp [F,hl]
  have h₁ : 0 < F (1/2) := by norm_num [F,zero_pow hd.ne']
  have hc : ContinuousOn F (Set.Icc (0:ℝ) (1/2)) := by
    intro s hs
    have h : 1-s ≠ 0 := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := assumption)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) hc
    (show 0 ∈ Set.Icc (F 0) (F (1/2)) from ⟨h₀.le,h₁.le⟩)
  have hp := hx.1.lt_of_ne (fun h => h₀.ne (h.symm ▸ he))
  have hq := hx.2.lt_of_ne (fun h => h₁.ne' (h ▸ he))
  refine ⟨x,hp,hq,?_⟩
  have h : 0 < 1-x := by linarith
  have hr : 0 < 1-x/(1-x) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have eq : l*(1-x)/x = ((1-x/(1-x))^d)⁻¹ := by
    rw [← one_div,div_eq_div_iff (by positivity) (by positivity),one_mul]
    exact (sub_eq_zero.mp he).symm
  rw [z,eq,log_inv,log_pow,phi]
  ring

end
end Transition.Field
#print axioms Transition.Field.reference_exists

