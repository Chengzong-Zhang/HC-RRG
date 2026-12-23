import Transition.SmallActivityBridgeLimitDB
import Transition.SmallActivityBridgeMeasureExt
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory
variable {d : ℕ} {N : V → Fin d → V} {o : V} {ν : Measure (Record V)} {l : ℝ}

def occupiedSet (o : V) := {x : Record V | x.1 o [] = true}
def freeSet (N : V → Fin d → V) (o : V) := {x : Record V | legal N o x}

theorem free_measurable [Countable V] (N : V → Fin d → V) (o : V) :
    MeasurableSet (freeSet N o) := by
  have he : freeSet N o = freeIndicator N o ⁻¹' {1} := by
    ext x
    by_cases h : legal N o x <;> simp [freeSet,freeIndicator,h]
  rw [he]
  exact (free_continuous N o).measurable (measurableSet_singleton _)

theorem occupied_measurable [Countable V] (o : V) : MeasurableSet (occupiedSet o) := by
  have hm : Continuous (fun x : Record V => x.1 o []) := by fun_prop
  exact hm.measurable (measurableSet_singleton true)

def MeasureDB (N : V → Fin d → V) (o : V) (ν : Measure (Record V)) (l : ℝ) :=
  ν.restrict (occupiedSet o) =
    ENNReal.ofReal l • (ν.restrict (freeSet N o)).map (shift o)

variable [Countable V]

theorem measure_db_iff (hl : 0 ≤ l) (f : Record V → ℝ) (hf : Measurable f) :
    ((∫ x, occupied o f x ∂ν) = l * ∫ x, birthTest N o f x ∂ν) ↔
    ((∫ x, f x ∂ν.restrict (occupiedSet o)) =
      ∫ x, f x ∂(ENNReal.ofReal l • (ν.restrict (freeSet N o)).map (shift o))) := by
  rw [integral_smul_measure,integral_map (shift_continuous o).measurable.aemeasurable
      hf.aestronglyMeasurable,ENNReal.toReal_ofReal hl,smul_eq_mul,
    ← integral_indicator (occupied_measurable o),← integral_indicator (free_measurable N o)]
  have he : (occupiedSet o).indicator f = occupied o f := by
    funext x
    by_cases h : x.1 o [] = true <;> simp [Set.indicator,occupiedSet,occupied,h]
  have he' : (freeSet N o).indicator (fun x => f (shift o x)) = birthTest N o f := by
    funext x
    by_cases h : legal N o x <;> simp [Set.indicator,freeSet,birthTest,h]
  rw [he,he']

theorem ContinuousDB.measure [IsProbabilityMeasure ν] (h : ContinuousDB N o ν l) (hl : 0 ≤ l) :
    MeasureDB N o ν l := by
  letI := Measure.smul_finite ((ν.restrict (freeSet N o)).map (shift o))
    (show ENNReal.ofReal l ≠ ⊤ from ENNReal.ofReal_ne_top)
  exact unit_integral_ext fun f hf hb => (measure_db_iff hl f hf.measurable).mp (h f hf hb)

theorem MeasureDB.integral (h : MeasureDB N o ν l) (hl : 0 ≤ l)
    (f : Record V → ℝ) (hf : Measurable f) :
    (∫ x, occupied o f x ∂ν) = l * ∫ x, birthTest N o f x ∂ν := by
  apply (measure_db_iff hl f hf).mpr
  exact congrArg (fun ρ : Measure (Record V) => ∫ x, f x ∂ρ) h
end
end Transition.Table
#print axioms Transition.Table.ContinuousDB.measure
#print axioms Transition.Table.MeasureDB.integral