import Transition.SmallActivityBridgeGenMass
import Transition.SmallActivityBridgeStable
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
variable [Countable V] [IsProbabilityMeasure ν]

def fiber (a : Forward N) (k : ℕ) (v : V) (i : Fin d) (w : Generation (d-1) k) :=
  spins ⁻¹' genEvent a k v i w

theorem fiber_measurable (a : Forward N) (k : ℕ) (v : V) (i : Fin d) (w : Generation (d-1) k) :
    MeasurableSet (fiber a k v i w) :=
  spins_continuous.measurable (generation_pattern _ _ _ _ _).measurable

theorem fiber_split {A : Set (Record V)} (hA : MeasurableSet A)
    (a : Forward N) (k : ℕ) (v : V) (i : Fin d) :
    ν.real A = ∑ w, ν.real (A ∩ fiber a k v i w) := by
  have he : (⋃ w, A ∩ fiber a k v i w) = A := by
    ext t
    exact ⟨fun h => (Set.mem_iUnion.mp h).elim fun _ hw => hw.1,fun h =>
      Set.mem_iUnion.mpr ⟨generation a (spins t) k v i,h,rfl⟩⟩
  refine (congrArg ν.real he.symm).trans (measureReal_iUnion_fintype ?_ (fun w =>
    hA.inter (fiber_measurable _ _ _ _ _)))
  intro w z h
  exact Set.disjoint_left.mpr fun t hw hz => h (hw.2.symm.trans hz.2)

theorem fiber_stable (hr : Reversible N ν l) (hs : TreeShape a)
    (k : ℕ) (v : V) (i : Fin d) (w : Generation (d-1) k) :
    Stable ν ↑(a.sites k v i) (fiber a k v i w) := by
  refine ⟨fiber_measurable _ _ _ _ _,fun u hu => ?_⟩
  filter_upwards [hr.consistent] with t ht
  have he : generation a (spins (shift u t)) k v i = generation a (spins t) k v i := by
    apply (generation_eq a _ _ _ _ _).mpr
    intro z hz
    apply ht.fixed [] u z
    rintro rfl
    apply disjoint_left.mp (hs.rim v k i) hz
    rw [hs.ball]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hu⟩)
  exact iff_of_eq (congrArg (· = w) he)

theorem Markov.fiber_le (hm : Markov T N a (ν.map spins) l p q) (k : ℕ) (v : V)
    (i : Fin d) {A : Set (Record V)} (hv : A ⊆ bit v false) (w : Generation (d-1) k) :
    ν.real (A ∩ fiber a k v i w) ≤ (generationPosterior (d-1) l q k).1 w := by
  let E := {s : V → Bool | s v = false}
  have ho : Outside E (Side a v i) :=
    Outside.bit (parent_out (treeShape_of_isAcyclic hm.ports a hm.tree.2) v i) false
  letI := hm.prob
  have he := hm.gen k v i false E ho (fun _ h => h) w
  have hn : 0 ≤ genMass (d-1) l q k false w :=
    (generation_invariants (d-1) hm.activity.le hm.pos.le hm.lt hm.fix k).1.1 w
  have h' := he.le.trans (mul_le_of_le_one_left hn (measureReal_le_one
    (μ:=ν.map spins) (s:=E)))
  have hE : MeasurableSet E := (bit_pattern v false).measurable
  have hG : MeasurableSet (genEvent a k v i w) := (generation_pattern _ _ _ _ _).measurable
  rw [measureReal_def,Measure.map_apply spins_continuous.measurable (hE.inter hG)] at h'
  exact (measureReal_mono (μ:=ν) (show A ∩ fiber a k v i w ⊆ spins ⁻¹' (E ∩ genEvent a k v i w)
    from fun _ t => ⟨hv t.1,t.2⟩)).trans h'
end
end Transition.Table
#print axioms Transition.Table.Markov.fiber_le