import Transition.GeometryVacancyFieldSoloBudget
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

variable {β : ℝ}

theorem gamma_small (w : Wide d β) :
    0 < gamma d β ∧ gamma d β < 1 ∧ 1000000*L d*gamma d β ≤ 0.1 := by
  have h₁ := w.budget (show -β/4+β/1000 ≤ 0 by linarith [w.pos])
  rw [show power d 0 = 1 from rpow_zero _] at h₁
  have h₂ : 1000*L d ≤ L d^2 := by nlinarith [w.logbig]
  have h₃ : 1 ≤ L d^2 := one_le_pow₀ w.hL
  have hp : 0 < power d (-β/4) := rpow_pos_of_pos w.hp _
  refine ⟨hp,?_,?_⟩ <;> unfold gamma <;>
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp.le,mul_le_mul_of_nonneg_right h₃ hp.le]

theorem absorption (w : Wide d β) {E D A P : ℝ}
    (he : 0 ≤ E) (hd : E ≤ 2*D) (hp : 0 ≤ P)
    (ha : A ≤ 15*(4004*gamma d β*L d)*E+2*gamma d β*(7*L d*E+2*D))
    (hb : D ≤ A+10*L d*P) :
    E ≤ 100*L d*P := by
  obtain ⟨hγ,_,h₀⟩ := gamma_small w
  have h₁ := mul_le_mul_of_nonneg_right w.hL hγ.le
  have h₂ : 0 ≤ D := by linarith
  have h₃ : gamma d β ≤ 0.01 := by linarith
  linarith only [ha,hb,hd,mul_le_mul_of_nonneg_right h₀ he,
    mul_le_mul_of_nonneg_right h₃ h₂,
    mul_nonneg (by linarith [w.hL] : 0 ≤ L d) hp]
end
end Transition.Field
#print axioms Transition.Field.absorption
