import Transition.SmallActivityBridgeFamily
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube
open scoped ENNReal
noncomputable section

def FamilyTrace : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 < l → l ≤ 1.05 →
    0 < q → q < 1 → l*(1-q)^(b+1) = q →
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (M : Labels Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ),
    Family b l q μ M spin T e → ∀ f : Ω → ℝ, Measurable f → MemLp f 2 μ →
      AEStronglyMeasurable[revealed M spin] f μ →
      (∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0) →
      (∫⁻ x in {x | packet b spin 0 x = fun _ => false}, ENNReal.ofReal ((f x)^2) ∂μ) ≤
        ENNReal.ofReal (if l < 1/(Real.log (b+1))^2 then 4 else (1+ε)/Real.log (b+1)) *
          dirichlet μ spin T f

end
end Transition.BranchHeap