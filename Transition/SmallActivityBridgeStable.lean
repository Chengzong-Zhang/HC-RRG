import Transition.SmallActivityBridgeTreeModel
import Transition.SmallActivityBridgeMarginal
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
variable [Countable V]

def Stable (ν : Measure (Record V)) (D : Set V) (A : Set (Record V)) :=
  MeasurableSet A ∧ ∀ i ∈ D, ∀ᵐ t ∂ν, shift i t ∈ A ↔ t ∈ A

def bit (v : V) (c : Bool) : Set (Record V) := {t | t.1 v [] = c}

theorem bit_measurable (v : V) (c : Bool) : MeasurableSet (bit v c) :=
  ((measurable_pi_apply v).comp spins_continuous.measurable) (measurableSet_singleton c)

theorem Stable.inter {D : Set V} {A B : Set (Record V)} (ha : Stable ν D A)
    (hb : Stable ν D B) : Stable ν D (A ∩ B) := by
  refine ⟨ha.1.inter hb.1,fun i hi => ?_⟩
  filter_upwards [ha.2 i hi,hb.2 i hi] with t h₁ h₂
  exact and_congr h₁ h₂

theorem Stable.mono {D E : Set V} {A : Set (Record V)} (ha : Stable ν D A)
    (hs : E ⊆ D) : Stable ν E A :=
  ⟨ha.1,fun i hi => ha.2 i (hs hi)⟩

theorem stable_bit (hr : Reversible N ν l) {D : Set V} {v : V} (hv : v ∉ D) (c : Bool) :
    Stable ν D (bit v c) := by
  refine ⟨bit_measurable _ _,fun i hi => ?_⟩
  filter_upwards [hr.consistent] with t ht
  have he : (shift i t).1 v [] = t.1 v [] := ht.fixed [] i v (by rintro rfl;exact hv hi)
  simp only [bit,Set.mem_setOf_eq,he]

theorem stable_db (hr : Reversible N ν l) {A : Set (Record V)}
    {D : Set V} (ha : Stable ν D A) {v : V} (hv : v ∈ D) :
    ν.real (A ∩ bit v true) = l * ν.real (A ∩ freeSet N v) := by
  have he : (shift v ⁻¹' A) =ᵐ[ν] A := (ha.2 v hv).mono fun _ h => propext h
  have hh := hr.db v
  unfold MeasureDB at hh
  have hf := congrArg (fun μ : Measure (Record V) => μ A) hh
  dsimp only at hf
  rw [Measure.restrict_apply ha.1,Measure.smul_apply,
    Measure.map_apply (shift_continuous v).measurable ha.1,
    measure_congr (ae_restrict_of_ae he),Measure.restrict_apply ha.1] at hf
  rw [measureReal_def,measureReal_def,show bit v true = occupiedSet v from rfl,
    hf,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.positive.le]

theorem Stable.split [IsFiniteMeasure ν] {D : Set V} {A : Set (Record V)}
    (ha : Stable ν D A) (v : V) :
    ν.real A = ν.real (A ∩ bit v false) + ν.real (A ∩ bit v true) := by
  rw [← measureReal_union]
  · apply congrArg ν.real
    ext t
    cases h : t.1 v [] <;> simp [bit,h]
  · exact Set.disjoint_left.mpr fun _ h k => Bool.false_ne_true (h.2.symm.trans k.2)
  exact ha.1.inter (bit_measurable _ _)
end
end Transition.Table
#print axioms Transition.Table.stable_db