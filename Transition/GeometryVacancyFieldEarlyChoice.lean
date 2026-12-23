import Transition.GeometryVacancyFieldChoice
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem early_internal (w : Wide d β) (hn : 0 < n)
    (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d*power d β) :
    cutCount G H H ≤ (y d β*N n d)*(0.1*d) := by
  have r := w.toReady
  have h := (abs_le.mp (hc H H)).2
  have hd := r.hp
  have hL : 0 < L d := by linarith [r.hL]
  have hp : 0 < N n d := by unfold N; positivity
  have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hp.le
  have he : (5*N n d*L d*power d β)^2/N n d =
      25*N n d*L d^2*power d (β+β) := by
    rw [show power d (β+β) = power d β*power d β from rpow_add hd _ _]
    field_simp
    ring
  rw [he,sq (H.card:ℝ)] at hh
  rw [show (1/2:ℝ)*H.card*H.card/N n d = (H.card:ℝ)*H.card/N n d/2 by ring,
    show (1/2:ℝ)⁻¹ = 2 by norm_num] at h
  have h₁ := w.budget (show β+β+β/1000 ≤ 0.5 by linarith [r.small])
  have h₂ := w.budget (show 0.5+β/1000 ≤ -(β/100)+1 by linarith [r.small])
  rw [show power d (-(β/100)+1) = y d β*d by unfold y power; rw [rpow_add hd,rpow_one]] at h₂
  have h₃ : power d β ≤ power d (β+β) := rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  have h₄ : 0 ≤ power d 0.5 := rpow_nonneg hd.le _
  have h₅ : 1 ≤ L d^2 := one_le_pow₀ r.hL
  linarith only [h,hh,mul_le_mul_of_nonneg_left hs hL.le,
    mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp.le (sq_nonneg (L d))),
    mul_le_mul_of_nonneg_right h₅ (mul_nonneg hp.le h₄),mul_nonneg hp.le h₄]

theorem early_selection (w : Wide d β) (hn : 0 < n)
    (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d*power d β) (hh : 2*(y d β*N n d) < H.card) :
    ∃ Y ⊆ H, Y.card = ⌊y d β*N n d⌋₊ ∧
      ∀ i ∈ Y, 0.9*d ≤ (d:ℝ)-degreeInto G H i := by
  have h₁ := early_internal w hn hc hs
  rw [expand_cut_sum] at h₁
  have hp : 0 < y d β := rpow_pos_of_pos w.hp _
  have hd := w.hp
  obtain ⟨Y,hY,hcard,hdeg⟩ := select_hits (by positivity) (by unfold N; positivity)
    (fun i => Nat.cast_nonneg (degreeInto G H i)) h₁ (Subset.refl H) hh
  exact ⟨Y,hY,hcard,fun i hi => by linarith only [hdeg i hi]⟩
end
end Transition.Field
#print axioms Transition.Field.early_selection
