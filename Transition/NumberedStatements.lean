import Transition.PaperProof
import Transition.RelaxedSemantic31
import Transition.LayerProfileProved
import Transition.RelaxedLemma
import Transition.RelaxedSemantic51
import Transition.FineSemantic
import Transition.CoarseSectionSemantic
import Transition.GeometryLemma
import Transition.GeometryVacancyLemma
import Transition.GeometryVacancyFineNearTheorem
import Transition.GeometryVacancyFineHitLemma
import Transition.SmallActivitySemantic81
import Transition.SmallActivitySemantic91
import Transition.SmallActivitySemantic101
import Transition.BranchHeapSpinSemantic
import Transition.SmallActivityBridgeEnvUniform
import Transition.SmallActivitySemantic151
import Transition.SmallActivityLemma161
import Transition.SmallActivityLemma171
import Transition.Lemma191Support
import Transition.RateBandRoot
import Transition.EscapeSemantic
import Transition.EscapeMarksSemantic

namespace Transition

/-- Independent semantic statements for the 31 numbered results of the frozen R2 manuscript.
Fields occur in the order of `references/LeanTargets.tsv`. -/
structure NumberedStatements : Prop where
  /-- 1.1 -/
  fixedActivities : Theorem11Semantic
  /-- 1.2 -/
  fastWindow : Theorem12Semantic
  /-- 1.3 -/
  slowWindow : Theorem13Semantic
  /-- 3.1 -/
  twoAnchors : Relaxed.Lemma31Semantic
  /-- 4.1 -/
  anchorProfile : Relaxed.Profile41Semantic
  /-- 4.2 -/
  orderedCoupling : Lemma42Semantic
  /-- 5.1 -/
  turningPoints : Relaxed.Theorem51Semantic
  /-- 5.2 -/
  fineLayers : Relaxed.Lemma52Semantic
  /-- 5.3 -/
  fineStrip : Relaxed.Corollary53Semantic
  /-- 6.1 -/
  criticalRigidity : Theorem61Semantic
  /-- 6.2 -/
  criticalProfile : Lemma62Semantic
  /-- 6.3 -/
  jointCounts : Lemma63Semantic
  /-- 6.4 -/
  vacancyProducts : Lemma64Semantic
  /-- 7.1 -/
  refinedOccupancy : Theorem71Semantic
  /-- 7.2 -/
  rareHits : Lemma72Semantic
  /-- 8.1 -/
  sparseSupport : Theorem81Semantic
  /-- 9.1 -/
  localBounds : Lemma91Semantic
  /-- 10.1 -/
  localPartition : Lemma101Semantic
  /-- 13.1 -/
  branchTrace : BranchHeap.Lemma131SpinSemantic
  /-- 13.2 -/
  treeCoercivity : Table.Env.Uniform132
  /-- 14.1 -/
  fieldCompactness : Proposition141Semantic
  /-- 14.2 -/
  finiteCoercivity : Theorem142Semantic
  /-- 15.1 -/
  relativeGradients : Lemma151Semantic
  /-- 16.1 -/
  entropySmoothing : Lemma161Semantic
  /-- 17.1 -/
  markedMoments : Lemma171Semantic
  /-- 19.1 -/
  gradientTilt : Lemma191Realized
  /-- 19.2 -/
  barrierRates : Theorem192Semantic
  /-- 20.1 -/
  compactRates : Theorem201Semantic
  /-- 20.2 -/
  criticalBand : Band.CriticalBandSemantic
  /-- A.1 -/
  anchorEscape : EscapeMarks.EscapeSemantic
  /-- A.2 -/
  escapeMarks : EscapeMarks.EscapeMarksSemantic

theorem numberedStatements_proved : NumberedStatements where
  fixedActivities := theorem11_semantic_proved
  fastWindow := theorem12_semantic_proved
  slowWindow := theorem13_semantic_proved
  twoAnchors := Relaxed.lemma31_semantic_proved
  anchorProfile := Relaxed.profile41_semantic_proved
  orderedCoupling := lemma42_semantic_proved
  turningPoints := Relaxed.theorem51_semantic_proved
  fineLayers := Relaxed.lemma52_semantic_proved
  fineStrip := Relaxed.corollary53_semantic_proved
  criticalRigidity := theorem61_semantic_proved
  criticalProfile := lemma62_semantic_proved
  jointCounts := lemma63_semantic_proved
  vacancyProducts := lemma64_semantic_proved
  refinedOccupancy := theorem71_semantic_proved
  rareHits := lemma72_semantic_proved
  sparseSupport := theorem81_semantic_proved
  localBounds := lemma91_semantic_proved
  localPartition := lemma101_semantic_proved
  branchTrace := BranchHeap.lemma131_spin_semantic_proved
  treeCoercivity := Table.Env.theorem132_uniform
  fieldCompactness := proposition141_semantic_proved
  finiteCoercivity := theorem142_semantic_proved
  relativeGradients := lemma151_semantic_proved
  entropySmoothing := lemma161_semantic_proved
  markedMoments := lemma171_semantic_proved
  gradientTilt := lemma191_realized_proved
  barrierRates := theorem192_semantic_proved
  compactRates := theorem201_semantic_proved
  criticalBand := Band.critical_band_semantic_proved
  anchorEscape := EscapeMarks.escape_semantic_proved
  escapeMarks := EscapeMarks.escape_marks_semantic_proved

end Transition

#print axioms Transition.numberedStatements_proved

