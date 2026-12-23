import Transition.RootFromTableLimit
import Transition.Lemma191
import Transition.Lemma191Semantic
import Transition.Lemma191Uniform
import Transition.Proposition141
import Transition.Proposition141Semantic
import Transition.SmallActivityBridgeExcludes
import Transition.FixedActivitySemantic
import Transition.SmallActivitySemantic12
import Transition.SmallActivitySemantic142
import Transition.SlowSemantic13
import Transition.BarrierSemantic192
import Transition.CompactRateSemantic201

namespace Transition

theorem rootSpec_proved : RootSpec :=
  rootSpec_of_no_badLimit Table.no_badLimit

theorem theorem11_proved : Theorem11 := rootSpec_proved.1
theorem theorem12_proved : Theorem12 := rootSpec_proved.2.1
theorem theorem13_proved : Theorem13 := rootSpec_proved.2.2.1
theorem theorem192_proved : Theorem192 := rootSpec_proved.2.2.2.1
theorem theorem201_proved : Theorem201 := rootSpec_proved.2.2.2.2.1

theorem lemma191_proved : Lemma191 :=
  lemma191_of_no_badLimit Table.no_badLimit

theorem proposition141_proved : Proposition141 :=
  proposition141_of_markedTree Table.excludes_marked_tree

theorem theorem142_proved : Bridge.FastCoercivity :=
  theorem142_of_no_badLimit Table.no_badLimit

theorem theorem11_semantic_proved : Theorem11Semantic :=
  theorem11_semantic_of theorem11_proved

theorem theorem12_semantic_proved : Theorem12Semantic :=
  theorem12_semantic_of theorem12_proved

theorem theorem13_semantic_proved : Theorem13Semantic :=
  theorem13_semantic_of theorem13_proved

theorem theorem192_semantic_proved : Theorem192Semantic :=
  theorem192_semantic_of theorem192_proved

theorem theorem201_semantic_proved : Theorem201Semantic :=
  theorem201_semantic_of theorem201_proved

theorem theorem142_semantic_proved : Theorem142Semantic :=
  theorem142_semantic_of theorem142_proved

theorem proposition141_semantic_proved : Proposition141Semantic :=
  proposition141_semantic_of proposition141_proved

theorem lemma191_semantic_proved : Lemma191Semantic :=
  lemma191_semantic_of lemma191_proved

theorem lemma191_uniform_proved : Lemma191Uniform :=
  lemma191_uniform_of lemma191_proved

def RootSpecSemantic : Prop :=
  Theorem11Semantic ∧ Theorem12Semantic ∧ Theorem13Semantic ∧ Theorem192Semantic ∧
    Theorem201Semantic ∧ EscapeMarks.EscapeSemantic ∧ P8PositiveSemantic

theorem rootSpec_semantic_of (h : RootSpec) : RootSpecSemantic := by
  obtain ⟨h11,h12,h13,h192,h201,hEscape,hP8⟩ := h
  exact ⟨theorem11_semantic_of h11, theorem12_semantic_of h12, theorem13_semantic_of h13,
    theorem192_semantic_of h192, theorem201_semantic_of h201, EscapeMarks.escape_semantic_of hEscape,
    p8Positive_semantic_of hP8⟩

theorem rootSpec_semantic_proved : RootSpecSemantic :=
  rootSpec_semantic_of rootSpec_proved

end Transition

#print axioms Transition.rootSpec_proved
#print axioms Transition.lemma191_proved
#print axioms Transition.lemma191_semantic_proved
#print axioms Transition.lemma191_uniform_proved
#print axioms Transition.proposition141_proved
#print axioms Transition.theorem142_proved
#print axioms Transition.rootSpec_semantic_proved
