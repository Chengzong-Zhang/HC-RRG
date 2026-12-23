import Transition.GeometryVacancyFineHitRates
import Transition.GeometryVacancyInternal
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}


def err (d : ℕ) := power d (-0.5)

namespace Large
variable (r : Large d)
include r
theorem small : 0 < err d ∧ err d ≤ 0.00001 := by
  have h := r.grow (by decide : 0 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.5)
  rw [pow_zero,mul_one] at h
  refine ⟨rpow_pos_of_pos r.hp _,?_⟩
  unfold err power
  rw [rpow_neg r.hp.le,inv_le_iff_one_le_mul₀ (rpow_pos_of_pos r.hp _)]
  unfold power at h
  linarith

theorem budget : 1000000000*L d^22 ≤ d*err d := by
  have h := r.grow (le_refl 22) (by norm_num : (0.0001:ℝ) ≤ 0.5)
  refine h.trans_eq ?_
  unfold err power
  rw [show (0.5:ℝ)=1+-0.5 by norm_num,rpow_add r.hp,rpow_one,show -(1+-0.5:ℝ) = -0.5 by norm_num]

theorem size (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) :
    (H.card:ℝ) ≤ cap d 0.0004*n ∧ (H.card:ℝ) ≤ 0.01*n ∧
    (H.card:ℝ)*4*L d ≤ n*err d := by
  have hp : 0 ≤ N n d := by unfold N; positivity
  have hL : 0 ≤ L d := zero_le_one.trans r.hl
  have h₁ := r.grow (by decide : 3 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.0004)
  have h₂ : cap d 0.0004*n = 10*N n d*L d*power d 0.0004 := by
    unfold cap N power
    rw [rpow_add r.hp,rpow_neg r.hp.le,rpow_one]
    ring
  have h₃ : (H.card:ℝ) ≤ cap d 0.0004*n := by
    rw [h₂]
    linarith only [hs,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hL),
      mul_nonneg hp (pow_nonneg hL 4)]
  have h₄ := mul_le_mul_of_nonneg_left r.budget hp
  rw [← mul_assoc (N n d) (d:ℝ),show N n d*d = (n:ℝ) from div_mul_cancel₀ _ r.hp.ne'] at h₄
  have h₅ : (H.card:ℝ)*4*L d ≤ n*err d := by
    linarith only [h₄,mul_le_mul_of_nonneg_right hs hL,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.hl (by decide : 5 ≤ 22)) hp,
      mul_nonneg hp (pow_nonneg hL 22)]
  exact ⟨h₃,by linarith only [h₅,mul_le_mul_of_nonneg_left r.small.2 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left r.hl (Nat.cast_nonneg H.card),Nat.cast_nonneg (α:=ℝ) n],h₅⟩

theorem internal (hn : 0 < n) (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) :
    cutCount G H H ≤ n*err d := by
  have hd := r.pos
  have hl : 0 ≤ L d := zero_le_one.trans r.hl
  have h := (abs_le.mp (hc H H)).2
  have hp : 0 < N n d := by unfold N; positivity
  have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hp.le
  have he : (2*N n d*L d^4)^2/N n d = 4*N n d*L d^8 := by field_simp; ring
  rw [he,sq (H.card:ℝ)] at hh
  rw [show (1/2:ℝ)*H.card*H.card/N n d = (H.card:ℝ)*H.card/N n d/2 by ring,
    show (1/2:ℝ)⁻¹ = 2 by norm_num] at h
  have hm := mul_le_mul_of_nonneg_left r.budget hp.le
  rw [← mul_assoc (N n d) (d:ℝ),show N n d*d = (n:ℝ) from div_mul_cancel₀ _ r.hp.ne'] at hm
  linarith only [h,hh,mul_le_mul_of_nonneg_left hs hl,hm,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.hl (by decide : 5 ≤ 22)) hp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.hl (by decide : 8 ≤ 22)) hp.le,
    mul_nonneg hp.le (pow_nonneg hl 22)]

end Large
end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.Large.internal

