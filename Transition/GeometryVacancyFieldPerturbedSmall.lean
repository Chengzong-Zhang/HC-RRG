import Transition.GeometryVacancyFieldHits
import Transition.GeometryVacancyFieldPerturbedEnergy
import Transition.GeometryVacancyFieldPerturbedSite
import Transition.GeometryVacancyFieldApproxEarly
import Transition.GeometryVacancyFieldReferenceLower
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a

theorem controlled_weight :
    let U := controlled d β G H (residualLow H p p₀)
    (U.card:ℝ)*((1-l/(1+l)-soloLoss d β)*p₀) ≤
      (H.card:ℝ)*(β*L d+log 2.1)+3*totalMismatch G l p := by
  intro U
  have h₁ := sum_le_sum (s:=H) fun i hi => approx_early_row (H:=H) a.wide.toReady a.eqs (a.hin i hi)
  rw [row_symm,sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have ht : 0 ≤ power d (-β) := rpow_nonneg a.wide.hp.le _
  have hn (i) : 0 ≤ (degreeInto G H i:ℝ)*low (· ∈ H) p i :=
    mul_nonneg (Nat.cast_nonneg _) (low_range (A:=(· ∈ H)) a.eqs.range a.out ht i).1
  have h₂ := sum_le_sum (s:=U) fun i hi => a.solo_site hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₂
  have h₃ : ∑ i ∈ U, p i ≤ ∑ i, (degreeInto G H i:ℝ)*low (· ∈ H) p i := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ U) (fun i _ _ => hn i))
    intro i hi
    obtain ⟨hh,hdeg⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [hdeg,Nat.cast_one,one_mul,low,if_neg hh]
  linarith only [h₁,h₂,h₃,total_for G l p H,total_for G l p U]

theorem small_bound (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (hg : CriticalCut 1000 (gamma d β) d G)
    (hx : UniqueExpansion (β/100) d n G) (hH : (H.card:ℝ) ≤ 2*(y d β*N n d))
    (he : √(soloError d β) ≤ 0.1) (hl : soloLoss d β ≤ 0.1) :
    (H.card:ℝ) ≤ 2*totalMismatch G l p := by
  by_contra! hbad
  have hm₀ : 0 ≤ totalMismatch G l p := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < (H.card:ℝ) := by linarith
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  have h₀ : power d (-β)/2 ≤ l := (a.hin i hi).trans
    ((a.eqs.sites i).2.trans (div_le_self a.eqs.activity.le (by linarith [a.eqs.activity])))
  have h₁ := reference_lower a.wide a.eqs.activity a.eqs.bounded a.ref h₀
  have hL : 0 < L d := by linarith [a.wide.hL]
  have h₂ : 0.9*L d ≤ d*p₀ := by
    linarith only [h₁,mul_le_mul_of_nonneg_right a.wide.small hL.le,hL]
  let U := controlled d β G H (residualLow H p p₀)
  have h₃ : 0.8*d*H.card ≤ (U.card:ℝ) := by
    have h := a.controlled_count hm hc hg hx hH (by linarith)
    change _ ≤ (U.card:ℝ) at h
    linarith only [h,mul_le_mul_of_nonneg_right he (mul_nonneg a.wide.hp.le hp.le)]
  have h₄ : 0.3 ≤ 1-l/(1+l)-soloLoss d β := by linarith [a.theta_bounds.2]
  have h₅ : β*L d+log 2.1 + 2 ≤ 0.01*L d := by
    linarith only [mul_le_mul_of_nonneg_right a.wide.small hL.le,a.wide.logbig,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.1)]
  have h₆ := a.controlled_weight
  change (U.card:ℝ)*((1-l/(1+l)-soloLoss d β)*p₀) ≤ _ at h₆
  linarith only [hbad,h₆,mul_le_mul_of_nonneg_right h₃ a.ref.1.le,
    mul_le_mul_of_nonneg_right h₂ hp.le,mul_le_mul_of_nonneg_right h₅ hp.le,
    mul_le_mul_of_nonneg_right h₄ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) a.ref.1.le),
    mul_pos hL hp,hp]

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.small_bound

