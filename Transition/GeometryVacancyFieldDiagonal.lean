import Transition.GeometryVacancyFieldRobust
import Transition.GeometryVacancyFieldProfileLimit
import Transition.GeometryVacancyFieldSlope
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open scoped Topology

variable {N₀ : ℕ → ℕ} {F : ∀ k, Graph (N₀ k)}
variable {u : ∀ k, Fin (N₀ k) → ℝ} {q s κ V m b₁ : ℝ}

def squareAverage (u : Fin n → ℝ) (q : ℝ) := (∑ i, (u i-q)^2)/(n:ℝ)

/-- R2 §6 profile for an actual diagonal sequence of graph fields.
Its only equation hypothesis is convergence of the mean absolute branch
residual to zero. The mean and second moment are taken over the full graph. -/
theorem diagonal (hs : Scale d s) (hq : Reference d l q) (hκ : 0 < κ)
    (hG : ∀ᶠ k in atTop, Robust d (N₀ k) (F k))
    (he : ∀ᶠ k in atTop, LocalData (F k) l (u k))
    (hgap : ∀ᶠ k in atTop, ∀ i j, (F k).Adj i j → κ ≤ 1-u k i-u k j)
    (hT : Tendsto (fun k => totalMismatch (F k) l (u k)/(N₀ k:ℝ)) atTop (𝓝 0))
    (hm : Tendsto (fun k => Vacancy.mass d (u k)) atTop (𝓝 m))
    (hV : Tendsto (fun k => squareAverage (u k) q) atTop (𝓝 V)) :
    V = 0 ∨ HasProfile d s (log l) m (power d (-2*(jointKappa 1000/10))) := by
  have h₀ : 0 ≤ V := ge_of_tendsto' hV fun k => by unfold squareAverage; positivity
  rcases h₀.eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  have h₁ := hT.const_mul (coeff d κ)
  have h₂ := hT.const_mul (d:ℝ)
  rw [mul_zero] at h₁ h₂
  refine profile_closed hm h₂ ?_
  filter_upwards [hG,he,hgap,h₁.eventually_lt hV h] with k hg ha hk hv
  rcases hg s hs l (u k) ha κ hκ hk q hq with hq'|⟨x,hx,hb,hs',hm'⟩
  · have hv' := div_le_div_of_nonneg_right hq' (Nat.cast_nonneg (α:=ℝ) (N₀ k))
    rw [mul_div_assoc] at hv'
    exact False.elim (not_le.mpr hv hv')
  · refine ⟨x,hx,hb,hs',?_⟩
    rw [div_mul_eq_mul_div,mul_div_assoc] at hm'
    exact hm'

theorem diagonal_rigidity (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) (ht : Turn d s b₁) (hq : Reference d l q) (hκ : 0 < κ)
    (hl' : l ≤ exp (b₁-power d (-(jointKappa 1000/10))))
    (hG : ∀ᶠ k in atTop, Robust d (N₀ k) (F k))
    (he : ∀ᶠ k in atTop, LocalData (F k) l (u k))
    (hgap : ∀ᶠ k in atTop, ∀ i j, (F k).Adj i j → κ ≤ 1-u k i-u k j)
    (hT : Tendsto (fun k => totalMismatch (F k) l (u k)/(N₀ k:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => squareAverage (u k) q) atTop (𝓝 0) := by
  have hc : 0 < jointKappa 1000/10 :=
    div_pos (jointKappa_range (by norm_num : (1:ℝ) ≤ 1000)).1 (by norm_num)
  have h₁ := hT.const_mul (coeff d κ)
  rw [mul_zero] at h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
  · exact Eventually.of_forall fun _ => by unfold squareAverage; positivity
  filter_upwards [hG,he,hgap] with k hg ha hk
  rcases hg s hs l (u k) ha κ hκ hk q hq with hq'|⟨x,hx,hb,hs',_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hq' (Nat.cast_nonneg _)
  · exact False.elim (not_le.mpr
      (excludes hd hl hs ht hc ((log_le_iff_le_exp ha.activity).mpr hl') hx.1 hb) hs')

end
end Transition.Field
#print axioms Transition.Field.diagonal
#print axioms Transition.Field.diagonal_rigidity
