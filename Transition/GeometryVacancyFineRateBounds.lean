import Transition.GeometryVacancyFineRateUnion
import Transition.GeometryScale
namespace Transition.Field.Fine.Rate
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {r a t u e c k ζ : ℝ}

def Good (r a ζ c k : ℝ) :=
  0 < r ∧ r ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧ 0.01 ≤ c ∧
  1.999*(1-r)-a*log (1/r)-1-ζ ≥ c+0.00001 ∧ 1.0001 ≤ c*k

theorem bound (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (h : Good r a ζ c k) (ht : 1.999*L d ≤ t) (he : e ≤ a*L d*u)
    (hj : Joint r d t u e) :
    u ≤ 2*power d (-ζ) + k*max 0 (s-t) := by
  obtain ⟨hr,hr',_,hζ,hζ',hc,hc',hk⟩ := h
  have hp : 0 < L d := by linarith
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (d:ℝ) := by positivity
  have hD : 0 < power d (-ζ) := rpow_pos_of_pos hp' _
  have h₀ : 0 < k := by
    by_contra! h₀
    linarith only [hk,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ c) h₀]
  have h₁ : 0 ≤ max 0 (s-t) := le_max_left _ _
  rcases le_total u (power d (-ζ)) with hu|hu
  · linarith only [hu,hD,mul_nonneg h₀.le h₁]
  have hu₀ := hD.trans_le hu
  have hu₁ : log (exp 1*d/u) ≤ 1+(1+ζ)*L d := by
    have hl := log_le_log hD hu
    rw [power,log_rpow hp'] at hl
    rw [log_div (by positivity) hu₀.ne',log_mul (exp_pos _).ne' hp'.ne',log_exp,L]
    linarith only [hl]
  have h₂ : (1-r)*t-log (1/r)*(a*L d)-log (exp 1*d/u) ≥ c*L d := by
    linarith only [hu₁,hL,mul_le_mul_of_nonneg_right hc' hp.le,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr')]
  have h₃ : c*L d*u ≤ (1+s/2)*max 0 (s-t)+1/d := by
    unfold Joint at hj
    linarith only [hj,joint_tangent hd hs (by linarith : 0 < t),
      mul_le_mul_of_nonneg_left he (log_nonneg ((one_le_div hr).mpr hr')),
      mul_le_mul_of_nonneg_right h₂ hu₀.le,
      mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (s-t)) (by linarith [hs.1] : 0 ≤ 1+s/2)]
  have h₄ : 1+s/2 ≤ c*L d*k := by
    linarith only [(scale_sandwich hd hL hs).2.1,hL,mul_le_mul_of_nonneg_right hk hp.le]
  have h₅ : 1/(d:ℝ) ≤ power d (-ζ) := by
    rw [one_div,← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hd' (by linarith)
  have h₆ : 1 ≤ c*L d := by linarith only [hL,mul_le_mul_of_nonneg_right hc hp.le]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h₆)
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_right h₄ h₁,mul_le_mul_of_nonneg_right h₆ hD.le,hD]

end
end Transition.Field.Fine.Rate
#print axioms Transition.Field.Fine.Rate.bound
