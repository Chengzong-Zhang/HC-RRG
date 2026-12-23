import Transition.FastCompactRegular
import Transition.FineBarrierAssembly
import Transition.GeometryVacancyFineNearLowWhp
import Transition.EscapeSemantic

namespace Transition

open Filter
noncomputable section

/-- The shared remaining marked-tree obstruction for the two mixing regimes.
This implication connects both routes to the original root specification. -/
theorem rootSpec_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) : RootSpec := by
  have h12 := theorem12_of_no_badLimit h
  have he : ExclusionEvent :=
    Field.Fine.Refined.exclusion_of_gradient (Table.gradient_of_no_bad h)
  have h20 := theorem201_of_exclusion he
  exact ⟨fixed_of_fast_and_compact h12 h20, h12, theorem13_of_exclusion he,
    theorem192_of_exclusion he, h20, EscapeMarks.escape_proved, original_of_window h12⟩

end
end Transition

#print axioms Transition.rootSpec_of_no_badLimit
