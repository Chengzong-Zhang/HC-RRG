import Transition.GeometryVacancyFineEntry
import Transition.GeometryVacancyFineSaturated
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}

def Focus (d n : ℕ) (G : Graph n) :=
  ∀ l p, Supersolution G l p → (d:ℝ)/n*totalMismatch G l p ≤ 1 →
    ∀ q, Reference d l q → 200*L d*totalMismatch G l p < ∑ i, (p i-q)^2 →
    ∀ H : Finset (Fin n), (∀ i ∈ H, power d (-β)/2 ≤ p i) →
      (∀ i ∉ H, p i ≤ power d (-β)) →
      L d-0.1 ≤ B d H p ∧
      (0.4995 ≤ l/(1+l) → l/(1+l) ≤ 0.5001 → Saturated d (l/(1+l)) H p)

theorem focus_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (Focus d) := by
  let α := jointSmall 1000/10000
  have hα : α ≤ β := by norm_num [α,jointSmall,β]
  filter_upwards [entry_whp,saturated_whp,stable_whp,large_degree] with d h₁ h₂ h₃ hd
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  refine whp_pair (joint_event h₁ h₂) h₃ ?_
  rintro n _ G ⟨h₁',h₂'⟩ h₃'
  intro l p e hm q hq hv H hin hout
  let A := univ.filter fun i => power d (-α) < p i
  have ha (i) (hi : i ∈ A) : power d (-α)/2 ≤ p i := by
    linarith only [(e.sites i).1,(mem_filter.mp hi).2]
  have hb (i) (hi : i ∉ A) : p i ≤ power d (-α) :=
    le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hA : A ⊆ H := by
    intro i hi
    by_contra h
    exact not_le.mpr (mem_filter.mp hi).2 ((hout i h).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.1 : (1:ℝ) ≤ d) (neg_le_neg hα)))
  have hB : B d A p ≤ B d H p := by
    rw [mass_eq,mass_eq]
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hA
      (fun i _ _ => (e.sites i).1.le)) (by unfold N; positivity)
  rcases h₁' s hs l p e hm A ha hb with h|h
  · exact False.elim (not_le.mpr hv (h₃' l p e.toLocalData q hq A ha hb h hm).2)
  exact ⟨h.trans hB,fun hθ hu => h₂' l p e hθ hu H hin hout (by linarith only [h,hB,hd.2])⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.focus_whp
