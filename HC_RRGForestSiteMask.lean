import Transition.TreeFieldPinning

namespace Transition.TreeField

open Classical Finset P8Hardcore
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- A site-dependent field after an occupied mask is pinned. -/
def siteMaskField (X : State G) (u : V → ℝ) (i : V) : ℝ :=
  if Available G X i then u i else 0

/-- A residual configuration has its original product weight when compatible
with the pinned mask, and vanishes otherwise. -/
theorem siteMaskField_weight (X R : State G) (u : V → ℝ) :
    weight G (siteMaskField G X u) R =
      if maskResidual G X R then weight G u R else 0 := by
  by_cases h : maskResidual G X R
  · simp only [h, if_true, weight]
    exact prod_congr rfl fun i hi => if_pos (h i hi)
  · rw [if_neg h]
    unfold maskResidual at h
    push_neg at h
    obtain ⟨i, hi, hni⟩ := h
    unfold weight siteMaskField
    exact prod_eq_zero hi (if_neg hni)

/-- Scalar thinning preserves nonnegativity and the prescribed upper bound
at every unpinned site. -/
theorem siteMaskField_thin_bounds (X : State G) (u : V → ℝ) {a cap : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hcap : 0 ≤ cap)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ cap) :
    ∀ i, 0 ≤ siteMaskField G X (fun j => a * u j) i ∧
      siteMaskField G X (fun j => a * u j) i ≤ cap := by
  intro i
  unfold siteMaskField
  split
  · exact ⟨mul_nonneg ha (hu i).1,
      (mul_le_of_le_one_left (hu i).1 ha1).trans (hu i).2⟩
  · exact ⟨le_rfl, hcap⟩

end
end Transition.TreeField
