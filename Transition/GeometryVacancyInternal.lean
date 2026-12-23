import Transition.GeometryVacancyRange
import Transition.GeometryVacancyRates
import Transition.GeometryCritical

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem internal_cut (hd : 0 < d) (hn : 0 < n) (hL : 0 ≤ L d)
    (hc : CriticalCut 1000 (1/2) d G) (hs : (H.card:ℝ) ≤ 10*N n d*L d) :
    cutCount G H H ≤ n*(41000*L d^2/d) := by
  have h := (abs_le.mp (hc H H)).2
  have hp : 0 < N n d := by unfold N; positivity
  have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hp.le
  have he : (10*N n d*L d)^2/N n d = 100*N n d*L d^2 := by field_simp; ring
  rw [he,sq (H.card:ℝ)] at hh
  rw [show (n:ℝ)*(41000*L d^2/d) = 41000*N n d*L d^2 by unfold N; ring]
  rw [show (1/2:ℝ)*H.card*H.card/N n d = (H.card:ℝ)*H.card/N n d/2 by ring,
    show (1/2:ℝ)⁻¹ = 2 by norm_num] at h
  linarith only [h,hh,mul_le_mul_of_nonneg_left hs hL,mul_nonneg hp.le (sq_nonneg (L d))]

theorem mass_loss (hd : 0 < d) (hL : 1 ≤ L d) (hc : CriticalCut 1000 (1/2) d G)
    (hH : H.card < n) (hs : (H.card:ℝ) ≤ 10*N n d*L d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hx : 0 ≤ slotMass G d H w) :
    mass d w - 42000*L d^2/d ≤ d*slotMass G d H w := by
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have h₁ := internal_cut hd hn (by linarith) hc hs
  have h₂ := (slot_bounds (G:=G) hd hH hw hsw).1
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₃ : 1/(d:ℝ)^2 ≤ L d^2/d := by
    refine (one_div_le_one_div_of_le (by positivity : (0:ℝ)<d)
      (le_self_pow₀ hd' (by decide : (2:ℕ) ≠ 0))).trans ?_
    exact div_le_div_of_nonneg_right (one_le_pow₀ hL) (Nat.cast_nonneg _)
  rw [show 41000*L d^2/d = 41000*(L d^2/d) by ring] at h₁
  rw [show 42000*L d^2/d = 42000*(L d^2/d) by ring]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hp.le,
    (by positivity : 0 ≤ (H.card:ℝ)*(d*slotMass G d H w)),
    (by positivity : 0 ≤ (n:ℝ)*(L d^2/d))]

theorem high_moment (hd : 0 < d) (hL : 1 ≤ L d) {x : ℝ}
    (hx : 0.98*L d ≤ d*x) :
    exp (-(1.486*d*x)) ≤ power d (-1.45) := by
  rw [power,rpow_def_of_pos (by positivity),exp_le_exp]
  unfold L at *
  linarith

theorem rare_moment (hd : 0 < d) (hu : β ≤ 0.001) :
    power d (-1.45)/(trunc d β)^2 ≤ power d (-1.4) := by
  have hp : 0 < (d:ℝ) := by positivity
  unfold trunc power
  rw [sq,← rpow_add hp,← rpow_sub hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)

theorem bias_small (hd : 0 < d) (hu : β ≤ 0.001) :
    power d (-1.45)/trunc d β ≤ error d β := by
  have hp : 0 < (d:ℝ) := by positivity
  unfold error trunc power
  rw [← rpow_sub hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.mass_loss

