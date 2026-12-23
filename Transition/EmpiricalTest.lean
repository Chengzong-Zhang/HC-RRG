import Transition.SmallActivityClose
import Transition.SmallActivityCoupling

namespace Transition.Empirical
open P8Hardcore Finset Part Small
noncomputable section
open Classical

/-- A rooted test only reads occupations inside the specified graph ball. -/
def IsLocalTest {n : ℕ} (G : Graph n) (k : ℕ) (ψ : Fin n → State G → ℝ) : Prop :=
  ∀ j X Y, Agree G X.val Y.val k j → ψ j X = ψ j Y

theorem available_after_clear {V : Type*} (J : SimpleGraph V) (X : State J) (i : V) :
    Available J (eraseState J X i) i ↔ ∀ j, J.Adj i j → j ∉ X.val := by
  rw [available_iff_neighbors]
  constructor
  · intro h j hj hX
    have hne : j ≠ i := fun h' => J.loopless i (h' ▸ hj)
    exact h.2 j ((eraseState_mem_of_ne J X hne).mpr hX) hj
  · intro h
    exact ⟨by simp [eraseState], fun j hj hadj => h j hadj (mem_of_mem_erase hj)⟩

end
end Transition.Empirical
