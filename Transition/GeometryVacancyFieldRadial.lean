import Transition.GeometryVacancyFieldReference
import Transition.GeometryVacancyFieldPhiOrder
import Transition.GeometryVacancyFieldBandEnergy
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {a s t : ℝ}

theorem radial_pos (hl : 0 < l) (ha : 0 ≤ a) (ha' : a ≤ 0.01)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 0.01) :
    let u := phi a t-phi a s
    0 ≤ u ∧ t-s ≤ |u| ∧ |u| ≤ 2*(t-s) ∧
      u^2/(t+s) ≤ 2*|u| *(z l s-z l t) ∧ 0 ≤ z l s-z l t := by
  intro u
  obtain ⟨h₁,h₂⟩ := phi_close ha ha' hs.le hst ht
  have h₃ := z_order hl hs hst (by linarith)
  have h₄ : 0 ≤ u := (sub_nonneg.mpr hst).trans h₁
  have h₅ : 0 < t+s := by linarith
  rw [abs_of_nonneg h₄]
  refine ⟨h₄,h₁,h₂,?_,(div_nonneg (sub_nonneg.mpr hst) h₅.le).trans h₃⟩
  have h₆ : u ≤ 2*(t-s) := h₂
  rw [div_le_iff₀ h₅] at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₆ h₄,mul_le_mul_of_nonneg_left h₃ h₄]

theorem radial (hl : 0 < l) (ha : 0 < a) (ha' : a ≤ 0.01)
    (ht : 0 < t) (ht' : t ≤ 0.01) :
    let u := phi a t-phi a a
    |t-a| ≤ |u| ∧ |u| ≤ 2*(t+a) ∧
      u^2/(t+a) ≤ 2*|u| *|z l t-z l a| ∧
      |u| *|z l t-z l a| = -u*(z l t-z l a) := by
  intro u
  rcases le_total a t with h|h
  · obtain ⟨hu,h₁,h₂,h₃,h₄⟩ := radial_pos hl ha.le ha' ha h ht'
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (show z l t-z l a ≤ 0 by linarith only [h₄])]
    refine ⟨h₁,h₂.trans (by linarith),?_,?_⟩
    · rw [neg_sub]; exact h₃
    · rw [abs_of_nonneg (show 0 ≤ u from hu)]; ring
  · obtain ⟨hu,h₁,h₂,h₃,h₄⟩ := radial_pos hl ha.le ha' ht h ha'
    unfold u
    rw [← neg_sub (phi a a),neg_sq,abs_neg,abs_of_nonneg h₄,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub,add_comm t a]
    refine ⟨h₁,h₂.trans (by linarith),h₃,?_⟩
    rw [abs_of_nonneg hu,neg_neg]
end
end Transition.Field
#print axioms Transition.Field.radial
