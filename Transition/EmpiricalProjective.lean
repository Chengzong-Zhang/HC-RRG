import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.Compact

namespace Transition.Empirical
open MeasureTheory Set
open scoped ENNReal
noncomputable section
open Classical

variable {ι : Type*} {A : ι → Type*}
  [∀ i, Finite (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
  [∀ i, MeasurableSpace (A i)]

private theorem finite_cylinder_clopen {s : Set (∀ i, A i)}
    (hs : s ∈ measurableCylinders A) : IsClopen s := by
  obtain ⟨J,T,_,rfl⟩ := (mem_measurableCylinders s).mp hs
  exact ⟨(isClosed_discrete T).preimage (Finset.continuous_restrict J),
    (isOpen_discrete T).preimage (Finset.continuous_restrict J)⟩

theorem finite_projective_subadditive {P : ∀ J : Finset ι, Measure (∀ i : J, A i)}
    (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  intro f hf hU
  obtain ⟨J,hJ⟩ := (finite_cylinder_clopen hU).1.isCompact.elim_finite_subcover f
    (fun j => (finite_cylinder_clopen (hf j)).2) le_rfl
  have hj : (⋃ j ∈ J, f j) ∈ measurableCylinders A :=
    isSetAlgebra_measurableCylinders.biUnion_mem J (fun j _ => hf j)
  exact (projectiveFamilyContent_mono hP hU hj hJ).trans
    ((addContent_biUnion_le isSetRing_measurableCylinders (m := projectiveFamilyContent hP)
      (fun j _ => hf j)).trans (ENNReal.sum_le_tsum J))

/-- Extension of the finite-dimensional laws to a measure on the entire
spin space. Compact clopen cylinders give countable subadditivity. -/
theorem finite_projective_limit {P : ∀ J : Finset ι, Measure (∀ i : J, A i)}
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, A i), IsProjectiveLimit μ P := by
  let C := projectiveFamilyContent hP
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ i, A i)) =
      MeasurableSpace.generateFrom (measurableCylinders A) :=
    generateFrom_measurableCylinders.symm
  let μ := C.measure isSetSemiring_measurableCylinders hgen.le (finite_projective_subadditive hP)
  refine ⟨μ, fun J => ?_⟩
  apply Measure.ext
  intro T hT
  have hm : Measurable (J.restrict (π := A)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  rw [Measure.map_apply hm hT]
  change μ (cylinder J T) = P J T
  rw [AddContent.measure_eq C isSetSemiring_measurableCylinders hgen
    (finite_projective_subadditive hP) ((mem_measurableCylinders _).mpr ⟨J,T,hT,rfl⟩)]
  exact projectiveFamilyContent_cylinder hP hT

end
end Transition.Empirical

#print axioms Transition.Empirical.finite_projective_limit
