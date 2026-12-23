import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {a s t : ℝ}

theorem phi_order (ha : 0 ≤ a) (ha' : a ≤ 0.01)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.514) :
    t-s ≤ phi a t-phi a s ∧
    phi a t-phi a s ≤ (t-s)/(1-a-t) := by
  have h₀ : 0 < 1-a := by linarith
  have h₁ : 0 < 1-a-s := by linarith
  have h₂ : 0 < 1-a-t := by linarith
  have h₃ := sub_nonneg.mpr hst
  have he (x : ℝ) : 1-x/(1-a) = (1-a-x)/(1-a) := by field_simp
  have he' : phi a t-phi a s = log ((1-a-s)/(1-a-t)) := by
    unfold phi
    rw [he,he,neg_sub_neg,log_div h₁.ne' h₀.ne',log_div h₂.ne' h₀.ne',
      log_div h₁.ne' h₂.ne']
    ring
  rw [he']
  have h₄ := one_sub_inv_le_log_of_pos (div_pos h₁ h₂)
  have h₅ := log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [inv_div,show 1-(1-a-t)/(1-a-s)=(t-s)/(1-a-s) by field_simp] at h₄
  rw [show (1-a-s)/(1-a-t)-1=(t-s)/(1-a-t) by field_simp] at h₅
  exact ⟨(le_div_self h₃ h₁ (by linarith)).trans h₄,h₅⟩

theorem phi_close (ha : 0 ≤ a) (ha' : a ≤ 0.01)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.01) :
    t-s ≤ phi a t-phi a s ∧ phi a t-phi a s ≤ 2*(t-s) := by
  have h := phi_order ha ha' hs hst (ht.trans (by norm_num))
  refine ⟨h.1,h.2.trans ((div_le_iff₀ (by linarith : 0 < 1-a-t)).mpr ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-a-t by linarith) (sub_nonneg.mpr hst)]

theorem phi_diag (ha : 0 ≤ a) (ha' : a ≤ 0.01) :
    a ≤ phi a a ∧ phi a a ≤ a/(1-a-a) := by
  have h := phi_order ha ha' le_rfl ha (ha'.trans (by norm_num))
  simpa [phi] using h

end
end Transition.Field
#print axioms Transition.Field.phi_order
#print axioms Transition.Field.phi_diag

