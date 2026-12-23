import Transition.BranchHeap
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Transition.BranchHeap
open Classical MeasureTheory MeasurableSpace
noncomputable section

variable {Ω : Type} {M : Labels Ω} {spin : Ω → ℕ → Bool}

/-- A single observable uses only countably many labels even if the
full invariant sigma algebra is not countably generated. -/
def withCountable (M : Labels Ω) (spin : Ω → ℕ → Bool) : MeasurableSpace Ω where
  MeasurableSet' t := ∃ A : Set (Set Ω), A.Countable ∧ (∀ s ∈ A, MeasurableSet[M.sets] s) ∧
    ∀ (m' : MeasurableSpace Ω), Measurable[m'] spin →
      (∀ s ∈ A, MeasurableSet[m'] s) → MeasurableSet[m'] t
  measurableSet_empty := ⟨∅,Set.countable_empty,by simp,fun _ _ _ => MeasurableSet.empty⟩
  measurableSet_compl := by
    rintro t ⟨A,hA,hM,ht⟩
    exact ⟨A,hA,hM,fun m h h' => (ht m h h').compl⟩
  measurableSet_iUnion := by
    intro t ht
    choose A hA hM h using ht
    refine ⟨⋃ i, A i,Set.countable_iUnion hA,?_,?_⟩
    · intro s hs
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
      exact hM i s hi
    intro m h' hh
    exact MeasurableSet.iUnion fun i => h i m h' (fun s hs => hh s (Set.mem_iUnion.mpr ⟨i,hs⟩))

theorem countable_labels {f : Ω → ℝ} (hf : Measurable[revealed M spin] f) :
    ∃ t : ℕ → Set Ω, (∀ n, MeasurableSet[M.sets] (t n)) ∧
      ∀ (m' : MeasurableSpace Ω), Measurable[m'] spin →
        (∀ n, MeasurableSet[m'] (t n)) → Measurable[m'] f := by
  have hle : revealed M spin ≤ withCountable M spin := by
    apply sup_le
    · intro s hs
      exact ⟨{s},Set.countable_singleton s,by simpa,fun _ _ h => h s (Set.mem_singleton _)⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨∅,Set.countable_empty,by simp,fun _ h _ => h hs⟩
  let g := natGeneratingSequence ℝ
  have ht (i : ℕ) : MeasurableSet[withCountable M spin] (f ⁻¹' g i) :=
    hle _ (hf (measurableSet_natGeneratingSequence (α:=ℝ) i))
  change ∀ i, ∃ A : Set (Set Ω), A.Countable ∧ (∀ s ∈ A, MeasurableSet[M.sets] s) ∧
    ∀ (m' : MeasurableSpace Ω), Measurable[m'] spin →
      (∀ s ∈ A, MeasurableSet[m'] s) → MeasurableSet[m'] (f ⁻¹' g i) at ht
  choose A hA hM h using ht
  obtain ⟨t,he⟩ := ((Set.countable_iUnion hA).insert (∅ : Set Ω)).exists_eq_range
    (Set.insert_nonempty _ _)
  refine ⟨t,?_,?_⟩
  · intro n
    have hn := Set.mem_range_self (f:=t) n
    rw [← he] at hn
    rcases Set.mem_insert_iff.mp hn with hn|hn
    · rw [hn]; exact @MeasurableSet.empty Ω M.sets
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
    exact hM i _ hi
  intro m' hs hv
  rw [← generateFrom_natGeneratingSequence ℝ]
  apply measurable_generateFrom
  rintro _ ⟨i,rfl⟩
  apply h i m' hs
  intro s hsi
  have ht' : s ∈ Set.range t := by
    rw [← he]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,hsi⟩)
  obtain ⟨j,rfl⟩ := ht'
  exact hv j

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.countable_labels
