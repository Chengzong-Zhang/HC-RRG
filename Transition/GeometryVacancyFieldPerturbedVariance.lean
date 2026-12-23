import Transition.GeometryVacancyFieldPerturbedSmall
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a

theorem variance_control (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (hg : CriticalCut 1000 (gamma d β) d G)
    (hx : UniqueExpansion (β/100) d n G) (hH : (H.card:ℝ) ≤ 2*(y d β*N n d))
    (he : √(soloError d β) ≤ 0.1) (hl : soloLoss d β ≤ 0.1) :
    ∑ i, (p i-p₀)^2 ≤ 200*L d*totalMismatch G l p := by
  let u := residualLow H p p₀
  let v := weightLow H p p₀
  have h (i : Fin n) : (p i-p₀)^2 ≤ price u v i + if i ∈ H then (1:ℝ) else 0 := by
    by_cases hi : i ∈ H
    · rw [if_pos hi]
      have h₁ : |p i-p₀| ≤ 1 := abs_le.mpr ⟨by linarith [a.tiny_ref,(a.eqs.sites i).1],
        by linarith [a.ref.1,(a.eqs.range i).2]⟩
      rw [← sq_abs]
      exact (pow_le_one₀ (abs_nonneg _) h₁).trans (le_add_of_nonneg_left (a.control.price_pos i))
    rw [if_neg hi,add_zero,← sq_abs]
    have h₀ : |p i-p₀| ≤ |u i| := by
      simp only [u,residualLow,low,if_neg hi]
      exact (radial a.eqs.activity a.ref.1 a.tiny_ref (a.eqs.sites i).1
        ((a.out i hi).trans a.small_power)).1
    have h₁ : 0 < v i := by simpa [v,weightLow,low,hi] using add_pos (a.eqs.sites i).1 a.ref.1
    have h₂ : v i ≤ 1 := (a.control.wt i).2.trans (by linarith [a.small_power])
    refine (pow_le_pow_left₀ (abs_nonneg _) h₀ 2).trans ?_
    rw [sq_abs]
    exact le_div_self (sq_nonneg _) h₁ h₂
  have h₀ := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,← sum_filter,show univ.filter (· ∈ H) = H by ext; simp,
    sum_const,nsmul_eq_mul,mul_one] at h₀
  have hL := a.wide.hL
  have h₁ := a.small_bound hm hc hg hx hH he hl
  have h₂ := a.energy hm hc hg
  have h₃ : 0 ≤ totalMismatch G l p := sum_nonneg fun _ _ => abs_nonneg _
  unfold u v at h₀
  linarith only [h₀,h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ L d),
    mul_le_mul_of_nonneg_right hL h₃]

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.variance_control
