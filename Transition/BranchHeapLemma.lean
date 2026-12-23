import Transition.BranchHeapSharp
import Transition.BranchHeapTraceAsymptotic
namespace Transition.BranchHeap

/-- Uniform sharp estimate for the product beyond a vacant parent.
Invariant auxiliary randomness is allowed, with conditional centering. -/
def Lemma131 : Prop := FamilyTrace

theorem lemma131_proved : Lemma131 :=
  family_trace_of_numeric trace_asymptotic

end Transition.BranchHeap
#print axioms Transition.BranchHeap.lemma131_proved
