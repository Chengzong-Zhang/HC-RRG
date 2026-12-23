import Transition.SmallActivityBridgeAtomic
import Transition.SmallActivityBridgeRecord
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory

def Weak {W : ℕ → Type} [∀ i, Fintype (W i)]
    (p : ∀ i, W i → ℝ) (x : ∀ i, W i → Record V)
    (φ : ℕ → ℕ) (ν : Measure (Record V)) :=
  ∀ f : Record V → ℝ, Continuous f →
    Tendsto (fun i => mean (p (φ i)) (fun w => f (x (φ i) w))) atTop (𝓝 (∫ t, f t ∂ν))

/-- Weak compactness for all table entries, including the empty list.
Though the codomain is real, the laws are concentrated on a single compact
box, so the statement allows every continuous real-valued test. -/
theorem marked_subseq [Countable V] {W : ℕ → Type} [∀ i, Fintype (W i)]
    (p : ∀ i, W i → ℝ) (hp : ∀ i, IsProbability (p i))
    (x : ∀ i, W i → Record V) (hB : 0 ≤ B) (hx : ∀ i w, Bounded B (x i w)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (Record V), IsProbabilityMeasure ν ∧
      (∀ᵐ y ∂ν, Bounded B y) ∧ Weak p x φ ν := by
  obtain ⟨φ,hφ,μ,hμ,h⟩ := finite_subseq p hp (fun i w => pack B (x i w))
  letI := hμ
  have hm := unpack_continuous (V:=V) B
  have hm' := hm.measurable.aemeasurable (μ:=μ)
  refine ⟨φ,hφ,μ.map (unpack B),isProbabilityMeasure_map hm',?_,?_⟩
  · have hc : IsCompact (Set.range (unpack (V:=V) B)) := isCompact_range hm
    filter_upwards [ae_map_mem_range (unpack B) hc.isClosed.measurableSet μ] with y hy
    obtain ⟨s,rfl⟩ := hy
    exact unpack_bound hB s
  intro f hf
  rw [integral_map hm' hf.measurable.aestronglyMeasurable]
  refine (h _ (hf.comp hm)).congr fun i => ?_
  exact sum_congr rfl fun w _ => by simp only [Function.comp_apply,unpack_pack (hx _ _)]
end
end Transition.Table
#print axioms Transition.Table.marked_subseq