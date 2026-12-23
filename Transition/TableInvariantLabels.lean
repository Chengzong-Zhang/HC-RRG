import Transition.SmallActivityBridgeStable
import Transition.BranchHeap
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}


def invariantLabels (μ : Measure (Record V)) (D : Set V) : Labels (Record V) where
  sets := {
    MeasurableSet' := Stable μ D
    measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩
    measurableSet_compl := fun _ h => ⟨h.1.compl, fun i hi =>
      (h.2 i hi).mono fun _ he => not_congr he⟩
    measurableSet_iUnion := by
      intro f hf
      refine ⟨MeasurableSet.iUnion fun i => (hf i).1,fun i hi => ?_⟩
      filter_upwards [ae_all_iff.mpr (fun j => (hf j).2 i hi)] with t ht
      simp only [Set.mem_iUnion]
      exact exists_congr ht
  }

theorem invariant_sub : (invariantLabels μ D).sets ≤ (inferInstance : MeasurableSpace (Record V)) :=
  fun _ h => (show Stable μ D _ from h).1

theorem invariant_measurable {f : Record V → ℝ} (hf : Measurable f)
    (hs : ∀ i ∈ D, ∀ᵐ t ∂μ, f (shift i t) = f t) :
    Measurable[(invariantLabels μ D).sets] f := by
  intro A hA
  exact ⟨hf hA,fun i hi => (hs i hi).mono fun t ht => iff_of_eq (congrArg (· ∈ A) ht)⟩

def listedSpin (φ : ℕ ↪ V) (t : Record V) (n : ℕ) := t.1 (φ n) []

end
end Transition.Table

#print axioms Transition.Table.invariant_measurable
