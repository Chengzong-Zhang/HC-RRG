import Transition.BranchCubeSharp
namespace Transition.BranchHeap
noncomputable section

def traceStep (r q a l δ R : ℝ) :=
  (1+δ)*r*((1+δ)+2*(1+1/δ)*(4*q+l*R))+4*(1+1/δ)*a

def TraceAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 < l → l ≤ 1.05 →
    0 < q → q < 1 → l*(1-q)^(b+1) = q → 1/Real.log (b+1)^2 ≤ l →
      let r := BranchCube.reciprocal b q 0
      let a := (1-q)^b
      ∃ δ : ℝ, 0 < δ ∧ traceStep r q a l δ (traceStep r q a l 1 4) ≤ (1+ε)/Real.log (b+1)

end
end Transition.BranchHeap
