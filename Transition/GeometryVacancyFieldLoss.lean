import Transition.GeometryVacancyFieldSoloTail
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open scoped Topology

def soloLoss (d : ℕ) (β : ℝ) :=
  √(soloError d β)+2*power d (-β)+6*L d*power d (-β)

theorem solo_loss_limit (hβ : 0 < β) :
    Tendsto (fun d => soloLoss d β) atTop (𝓝 0) := by
  have h := ((solo_rate hβ).add ((neg_power_limit hβ).const_mul (2:ℝ))).add
    ((log_power_small hβ).const_mul (6:ℝ))
  simpa only [soloLoss,mul_assoc,mul_zero,add_zero] using h

theorem ratio_lower {p₀ t θ ε : ℝ} (hl : 0 < l) (hp : 0 < p₀)
    (hp' : p₀ < 1) (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : θ < 1) (he : 0 ≤ ε)
    (hz : z l t ≤ z l p₀ + ε - log (1-θ)) :
    (1-θ-ε)*p₀ ≤ t := by
  rcases le_total p₀ t with h|h
  · exact (mul_le_of_le_one_left hp.le (by linarith)).trans h
  have h₁ : 0 < 1-θ := by linarith
  have h₂ : 0 < 1-t := by linarith
  have h₃ : 0 < 1-p₀ := by linarith
  have h₄ : log ((1-θ)*p₀/t) ≤ ε := by
    rw [z,z,log_div (mul_pos hl h₂).ne' ht.ne',log_div (mul_pos hl h₃).ne' hp.ne'] at hz
    rw [log_div (mul_pos h₁ hp).ne' ht.ne',log_mul h₁.ne' hp.ne']
    linarith only [hz,log_le_log (mul_pos hl h₃)
      (mul_le_mul_of_nonneg_left (by linarith : 1-p₀ ≤ 1-t) hl.le)]
  have h₅ := (one_sub_inv_le_log_of_pos (div_pos (mul_pos h₁ hp) ht)).trans h₄
  rw [inv_div] at h₅
  have h₆ := (le_div_iff₀ (mul_pos h₁ hp)).mp (show 1-ε ≤ t/((1-θ)*p₀) by linarith)
  linarith only [h₆,mul_nonneg (mul_nonneg he hθ) hp.le]
end
end Transition.Field
#print axioms Transition.Field.solo_loss_limit
#print axioms Transition.Field.ratio_lower
