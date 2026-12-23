import Transition.GeometryVacancyFineNearBand
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {c f : ℝ}

structure Levels (d : ℕ) (a b c f : ℝ) : Prop where
  ha : Holds d 0.105 a
  hb : Holds d 0.180 b
  hc : Holds d 0.225 c
  hf : Holds d 0.245 f

namespace Levels
variable (h : Levels d a b c f) (q : Degree d)
include h q

theorem order : a ≤ 0.00001 ∧ b ≤ a ∧ c ≤ b ∧ f ≤ c := by
  exact ⟨h.ha.2.trans ((width q (by norm_num : (0.0001:ℝ) ≤ 0.105)).trans (by norm_num)),
    nested q h.hb h.ha (by norm_num),nested q h.hc h.hb (by norm_num),nested q h.hf h.hc (by norm_num)⟩

theorem bounds (hs : Scale d s) (e : Supersolution G l p) (hθ : l/(1+l) ≤ 0.5001)
    (h₀ : Close d s (l/(1+l)) p) (hg : Rate.Event d n G) :
    let z := max 0 (s-size d (top p))
    size d (band 0.00001 0.35 p) ≤ 2*power d (-0.241)+1.337*max 0 (s-size d (strong p)) ∧
    size d (band a 0.00001 p) ≤ 2*power d (-0.241)+5.1*z ∧
    size d (band b a p) ≤ 2*power d (-0.136)+17*z ∧
    size d (band c b p) ≤ 2*power d (-0.061)+56*z ∧
    size d (band f c p) ≤ 2*power d (-0.016)+84*z := by
  obtain ⟨ha,hb,hc,_⟩ := h.order q
  exact ⟨band_first q hs e hθ h₀ hg,
    band_other q hs e hθ h₀ hg.2.1 Rate.good_08 (γ:=0.105) (by norm_num) h.ha.1 (by norm_num),
    band_other q hs e hθ h₀ hg.2.2.1 Rate.good_13 (γ:=0.180) (by norm_num) h.hb.1 (by linarith),
    band_other q hs e hθ h₀ hg.2.2.2.1 Rate.good_16 (γ:=0.225) (by norm_num) h.hc.1 (by linarith),
    band_other q hs e hθ h₀ hg.2.2.2.2 Rate.good_18 (γ:=0.245) (by norm_num) h.hf.1 (by linarith)⟩

end Levels

theorem charge {x y k ζ γ : ℝ} (r : Degree d) (ha : Holds d γ a) (hγ : 0.0001 ≤ γ)
    (h : γ+ζ = 0.241) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hx' : x ≤ 2*power d (-ζ)+k*y) :
    a*x ≤ 2*power d (-0.241)+k*0.0000001*y := by
  have h₁ : power d (-γ) ≤ 0.0000001 := by
    have h₂ := r.grow (by decide : 0 ≤ 22) hγ
    rw [pow_zero,mul_one] at h₂
    unfold power at h₂ ⊢
    rw [rpow_neg r.hp.le,inv_le_iff_one_le_mul₀ (rpow_pos_of_pos r.hp _)]
    linarith only [h₂]
  have h₂ : power d (-γ)*power d (-ζ) = power d (-0.241) := by
    unfold power
    rw [← rpow_add r.hp,← neg_add,h]
  refine (mul_le_mul ha.2 hx' hx (rpow_nonneg r.hp.le _)).trans ?_
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hk hy)]

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.Levels.bounds
#print axioms Transition.Field.Fine.Refined.charge
