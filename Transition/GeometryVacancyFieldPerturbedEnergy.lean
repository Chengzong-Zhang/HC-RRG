import Transition.GeometryVacancyFieldPerturbedDefect
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a


theorem energy (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (hg : CriticalCut 1000 (gamma d β) d G) :
    ∑ i, price (residualLow H p p₀) (weightLow H p p₀) i ≤
      100*L d*(0.4*H.card+totalMismatch G l p) := by
  have hp : 0 ≤ totalMismatch G l p := sum_nonneg fun i _ => abs_nonneg _
  refine energy_bound a.wide hg a.control (a.weight_sum hm hc)
    (fun i => delta l p p₀ i+mismatch G l p i)
    (fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)) a.weight_row
    (fun i => ?_) (by positivity) a.defect_bound
  exact (a.radial_estimates i).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show 0 ≤ mismatch G l p i from abs_nonneg _)) (by positivity))

theorem controlled_count (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (hg : CriticalCut 1000 (gamma d β) d G)
    (hx : UniqueExpansion (β/100) d n G) (hH : (H.card:ℝ) ≤ 2*(y d β*N n d))
    (herr : totalMismatch G l p ≤ 0.5*H.card) :
    (0.9-√(soloError d β))*d*H.card ≤
      ((controlled d β G H (residualLow H p p₀)).card:ℝ) := by
  refine solo_tail a.wide a.hn a.reg hg hx hH a.ref.1.le (by linarith [a.scale.1,a.wide.hL])
    (v:=weightLow H p p₀)
    (fun i => ⟨(a.radial_estimates i).1,(a.radial_estimates i).2.1⟩)
    a.control.cap (fun i => (a.control.wt i).2) ?_
  exact (a.energy hm hc hg).trans (mul_le_mul_of_nonneg_left
    (by linarith only [herr,Nat.cast_nonneg (α:=ℝ) H.card])
    (by linarith [a.wide.hL]))

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.energy
#print axioms Transition.Field.Perturbed.controlled_count
