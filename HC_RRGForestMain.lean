import HC_RRGForestInduction
import HC_RRGForestSiteTree
import HC_RRGForestSplitPoincare

namespace Transition.Green
open Classical Finset P8Hardcore Local
open scoped Compat
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2400000

/-- Degree-independent heterogeneous hard-core Poincaré inequality on all forests. -/
theorem forest_site_poincare :
    ∃ A : ℝ, 0 < A ∧ ∀ (V : Type) [Fintype V], ∀ G : SimpleGraph V, G.IsAcyclic →
      ∀ z : V → ℝ, (∀ i, 0 < z i ∧ z i ≤ (21 / 20 : ℝ)) →
      ∀ f : State G → ℝ, variance (hardCore G z) f ≤ A * birthEnergy G z f := by
  obtain ⟨A, hA, htree⟩ := TreeField.siteTree_poincare_uniform
  refine ⟨A, hA, ?_⟩
  intro V _ G hG
  let P : ∀ (T : Type) [Fintype T], SimpleGraph T → Prop := fun T _ H =>
    ∀ z : T → ℝ, (∀ i, 0 < z i ∧ z i ≤ (21 / 20 : ℝ)) →
      ∀ f : State H → ℝ, variance (hardCore H z) f ≤ A * birthEnergy H z f
  apply forest_component_induction G hG P
  · intro T _ H hT z hz f
    letI : IsEmpty T := hT
    have he (X : State H) : X = emptyState H := by
      apply Subtype.ext
      exact eq_empty_iff_forall_not_mem.mpr (fun i _ => isEmptyElim i)
    have hv := Small.variance_compare (hc_prob H z (fun i => (hz i).1.le)) f (f (emptyState H))
    have hm : mean (hardCore H z) (fun X => (f X - f (emptyState H))^2) = 0 := by
      unfold mean
      apply sum_eq_zero
      intro X _
      rw [he X]
      simp
    rw [hm] at hv
    exact hv.trans (mul_nonneg hA.le (birthEnergy_nonneg H z (fun i => (hz i).1) f))
  · intro T _ H ht z hz f
    let o : T := Classical.choice ht.1.nonempty
    exact htree T H ht o z hz f
  · intro T _ H B C hs hB hC z hz f
    exact forest_split_poincare hs z (fun i => (hz i).1) hA.le
      (hB (z ∘ Subtype.val) (fun i => hz i.val))
      (hC (z ∘ Subtype.val) (fun i => hz i.val)) f

end
end Transition.Green

