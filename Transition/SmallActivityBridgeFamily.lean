import Transition.BranchHeap

namespace Transition.BranchHeap
open Classical MeasureTheory
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω]

def emptyLabels (Ω : Type) : Labels Ω := ⟨⊥⟩

structure Family (b : ℕ) (l q : ℝ) (μ : Measure Ω) (M : Labels Ω)
    (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ) : Prop
    extends Law b l q μ M spin T where
  split : Function.Bijective (fun p : Fin b × Option ℕ => p.2.elim p.1.val (e p.1))
  child : ∀ (i j : Fin b), e i j.val = b*(i.val+1)+j.val
  nested : ∀ (i : Fin b) (u : ℕ) (j : Fin b), e i (b*(u+1)+j.val) = b*(e i u+1)+j.val
  first : ∀ (i : Fin b) (S : Set Ω), MeasurableSet S →
    (∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ S ↔ x ∈ S) → S ⊆ {x | spin x i.val = false} →
    Law b l q (μ.restrict S) (emptyLabels Ω) (fun x v => spin x (e i v)) (fun v => T (e i v))
  second : ∀ (i : Fin b) (S : Set Ω), MeasurableSet S →
    (∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ S ↔ x ∈ S) → S ⊆ {x | spin x i.val = false} →
    ∀ (j : Fin b) (D : Set Ω), MeasurableSet D →
    (∀ v, ∀ᵐ x ∂μ.restrict S, T (e i (e j v)) x ∈ D ↔ x ∈ D) →
    D ⊆ {x | spin x (e i j.val) = false} →
    Law b l q ((μ.restrict S).restrict D) (emptyLabels Ω)
      (fun x v => spin x (e i (e j v))) (fun v => T (e i (e j v)))
end
end Transition.BranchHeap