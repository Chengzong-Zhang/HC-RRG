import Transition.GeometryVacancyFieldReferenceBounds
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}

theorem reference_lower (w : Wide d β) (hl : 0 < l) (hb : l ≤ 1.05)
    (h : Reference d l p₀) (hl' : power d (-β)/2 ≤ l) :
    (1-2*β)*L d ≤ d*p₀ := by
  have r := w.toReady
  have hL := r.hL
  have hL' : 0 < L d := by linarith
  have hp := h.1
  have hq := h.2.1
  have hd := r.hp
  obtain ⟨h₁,h₂,_⟩ := reference_scale w hl hb h
  have h₃ : 1 ≤ β*L d := by
    have hr : exp 1 ≤ power d β :=
      ((by linarith [exp_one_lt_d9] : exp 1 ≤ 100000).trans
        ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100000)
          (one_le_pow₀ hL : 1 ≤ L d^2)).trans r.margin.le))
    rw [power,rpow_def_of_pos hd,exp_le_exp] at hr
    unfold L
    linarith
  have h₄ : 8*L d ≤ power d (β/1000) := by nlinarith [w.extra]
  have h₅ : 0 < power d (β/1000) := rpow_pos_of_pos hd _
  have h₆ : power d (-β)*d/power d (β/1000) ≤ l*(1-p₀)/p₀ := by
    rw [div_le_div_iff₀ h₅ hp]
    have ht : 0 < power d (-β) := rpow_pos_of_pos hd _
    have hv : power d (-β)/4 ≤ l*(1-p₀) := by
      linarith only [hl',mul_le_mul_of_nonneg_left hq.le hl.le]
    linarith only [mul_le_mul_of_nonneg_right hv h₅.le,mul_le_mul_of_nonneg_left h₄ ht.le,
      mul_le_mul_of_nonneg_left h₁ ht.le,mul_pos ht hL']
  have ht : 0 < power d (-β) := rpow_pos_of_pos hd _
  have hh := log_le_log (by unfold power; positivity) h₆
  rw [log_div (by positivity) h₅.ne',log_mul ht.ne' hd.ne',power,power,
    log_rpow hd,log_rpow hd] at hh
  change -β*log d+log d-(β/1000)*log d ≤ z l p₀ at hh
  have hv : power d (-β) ≤ tiny d β := rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  have h₇ : p₀ ≤ 0.01 := by linarith only [h₂,hv,r.negligible]
  have h₈ := mul_le_mul_of_nonneg_left (phi_diag hp.le h₇).2 hd.le
  rw [← h.2.2,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 1-p₀-p₀)] at h₈
  have h₉ : 100000*L d^2*power d (-β) ≤ 1 := by
    rw [power,rpow_neg hd.le,← div_eq_mul_inv,div_le_one (rpow_pos_of_pos hd _)]
    exact r.margin.le
  have hz := (reference_scale w hl hb h).2.2
  change -β*L d+L d-(β/1000)*L d ≤ z l p₀ at hh
  linarith only [h₃,hh,h₈,h₉,mul_le_mul_of_nonneg_right hz hp.le,
    mul_le_mul_of_nonneg_left h₂ hL'.le,mul_le_mul_of_nonneg_right
    (show L d ≤ L d^2 by nlinarith) ht.le]

end
end Transition.Field
#print axioms Transition.Field.reference_lower


