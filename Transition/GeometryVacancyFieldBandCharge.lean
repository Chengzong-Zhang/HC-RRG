import Transition.GeometryVacancyFieldBandTotal
import Transition.GeometryVacancyFieldAbsorb
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

variable {β : ℝ}

theorem fee_limit (w : Wide d β) (hv : (∑ i, v i)/N n d ≤ 4*L d) :
    fee d (gamma d β) (2*power d (-β)) v ≤ 4004*gamma d β*L d := by
  have hγ := (gamma_small w).1
  have hk : power d (-β) = (gamma d β)^4 := by
    unfold gamma power
    rw [← rpow_mul_natCast w.hp.le]
    congr 1
    norm_num

  unfold fee
  rw [hk,mul_div_assoc]
  have he : 2000*L d*(gamma d β)⁻¹*(2*gamma d β^4)/(gamma d β*gamma d β) =
      4000*gamma d β*L d := by field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hv hγ.le]

theorem energy_bound (w : Wide d β) (hc : CriticalCut 1000 (gamma d β) d G)
    (c : Control u v (2*power d (-β)))
    (hv : (∑ i, v i)/N n d ≤ 4*L d)
    (Δ : Fin n → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (hr : ∀ i, row G v i ≤ 3*L d+Δ i)
    (he : ∀ i, price u v i ≤ 2*|u i| *Δ i)
    {P : ℝ} (hp : 0 ≤ P)
    (hdef : ∑ i, |u i| *Δ i ≤ -(∑ i, u i*row G u i)+10*L d*P) :
    ∑ i, price u v i ≤ 100*L d*P := by
  have hL : 0 < L d := by linarith [w.hL]
  obtain ⟨hγ,hγ',_⟩ := gamma_small w
  have h₀ := centered_error hL.le (by unfold power; positivity) hγ hγ' hc c
  have h₁ : ∑ i, farFee d G (gamma d β) u v i ≤
      gamma d β*(7*L d*(∑ i, price u v i)+2*(∑ i, |u i| *Δ i)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold farFee
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hγ.le
    have hh := c.price_pos i
    have hh' : price u v i ≤ 2*|u i| := by
      rw [c.price_eq,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (c.size_bounds i).2 (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (hr i) hh,mul_le_mul_of_nonneg_left hv hh,
      mul_le_mul_of_nonneg_right hh' (hΔ i)]
  have h₂ := sum_nonneg (s:=univ) fun i _ => c.price_pos i
  have h₃ : ∑ i, price u v i ≤ 2*(∑ i, |u i| *Δ i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [← mul_assoc]; exact he i
  refine absorption w h₂ h₃ hp ?_ hdef
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_right (fee_limit w hv) h₂]
end
end Transition.Field
#print axioms Transition.Field.energy_bound

