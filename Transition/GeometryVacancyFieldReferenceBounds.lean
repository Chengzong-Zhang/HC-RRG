import Transition.GeometryVacancyFieldReference
import Transition.GeometryVacancyFieldPhiOrder
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}

theorem reference_scale (w : Wide d β) (hl : 0 < l) (hb : l ≤ 1.05)
    (h : Reference d l p₀) :
    d*p₀ ≤ 1.1*L d ∧ p₀ ≤ power d (-β)/2 ∧ z l p₀ ≤ 1.5*L d := by
  have r := w.toReady
  have hL := r.hL
  have hp := h.1
  have hq := h.2.1
  have hd := r.hp
  have h₁ : d*p₀ ≤ 1.1*L d := by
    by_contra! hlarge
    have hv := phi_lower hp.le hp.le (by linarith : p₀+p₀ < 1)
    have h₂ : d*p₀ ≤ z l p₀ := (mul_le_mul_of_nonneg_left hv hd.le).trans_eq h.2.2.symm
    have h₃ : l*(1-p₀)/p₀ ≤ 1.05*d := (div_le_iff₀ hp).mpr (by
      linarith only [hb,hlarge,hL,mul_pos hl hp])
    have h₄ := log_le_log (show 0 < l*(1-p₀)/p₀ from
      div_pos (mul_pos hl (by linarith)) hp) h₃
    rw [log_mul (by norm_num) hd.ne'] at h₄
    change z l p₀ ≤ log 1.05 + L d at h₄
    linarith only [h₄,h₂,hL,hlarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)]
  have h₂ : p₀ ≤ power d (-β)/2 := by
    have hw := w.budget (show 0+β/1000 ≤ -β+1 by linarith [r.small])
    rw [power,rpow_zero,mul_one,power,rpow_add hd,rpow_one] at hw
    apply le_of_mul_le_mul_left _ hd
    unfold power
    linarith only [hw,h₁,show L d ≤ L d^2 by nlinarith,show 0 < L d by linarith]
  have h₃ : p₀ ≤ 0.01 := by
    have hv : power d (-β) ≤ tiny d β := rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
    linarith only [h₂,hv,r.negligible]
  have h₄ : phi p₀ p₀ ≤ 1.1*p₀ := (phi_diag hp.le h₃).2.trans
    ((div_le_iff₀ (by linarith : 0 < 1-p₀-p₀)).mpr (by nlinarith))
  refine ⟨h₁,h₂,?_⟩
  rw [h.2.2]
  linarith only [mul_le_mul_of_nonneg_left h₄ hd.le,h₁,hL]

theorem reference_unique (w : Wide d β) (hl : 0 < l) (hb : l ≤ 1.05)
    {a b : ℝ} (ha : Reference d l a) (hb' : Reference d l b) : a = b := by
  have hle (x y : ℝ) (hx : Reference d l x) (hy : Reference d l y) : y ≤ x := by
    by_contra! h
    have ht : power d (-β) ≤ tiny d β :=
      rpow_le_rpow_of_exponent_le w.one (by linarith [w.pos])
    have h₀ : x ≤ 0.01 := by linarith only [(reference_scale w hl hb hx).2.1,ht,w.negligible]
    have h₁ := (phi_order hx.1.le h₀ hx.1.le h.le
      (by linarith [hy.2.1] : y ≤ 0.514)).1
    have h₂ := phi_mono hx.1.le h.le hy.1.le (by linarith [hy.2.1])
    have h₃ : phi x x ≤ phi y y := by linarith
    have h₄ := z_order hl hx.1 h.le (by linarith [hy.2.1] : y < 1)
    have h₅ := div_pos (sub_pos.mpr h) (add_pos hy.1 hx.1)
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₃ w.hp.le,hx.2.2,hy.2.2]
  exact le_antisymm (hle _ _ hb' ha) (hle _ _ ha hb')

end
end Transition.Field
#print axioms Transition.Field.reference_scale
#print axioms Transition.Field.reference_unique
