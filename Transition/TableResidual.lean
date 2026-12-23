import Transition.TableEliminate
import Transition.SmallActivityBridgeResidual
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}



variable {a : Forward N} {p q : ℝ} {v : V}
theorem Mixing.residual [Countable V] [IsProbabilityMeasure ν] (h : Mixing T N a ν l p q)
    (hd : 3 ≤ d) (hreg : ∀ v, (T.neighborSet v).ncard = d) (hl' : l ≤ 1.05)
    {r : ℝ} (hr : TraceAt (d-1) l q r)
    (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v))
    (hr' : 0 ≤ r) (i : Fin d) :
    l * (∫ t in freeSet N v ∩ freeSet N (N v i), (fluct ν (Frond a v i) v t)^2 ∂ν) ≤
      r * bill T a ν l v i := by
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  let H := Heap.build a v i (by omega)
  refine H.residual hs h hr hb ht ?_ hr'
  have hf (n : ℕ) : v ≠ H.embedding hs n ∧ ¬ T.Adj v (H.embedding hs n) := by
    have he := frond_far hs ((H.range_embedding hs).le (Set.mem_range_self n))
    refine ⟨he.1.symm,fun hh => ?_⟩
    obtain ⟨j,hj⟩ := h.markov.ports.complete _ _ hh
    exact he.2 j hj.symm
  rw [← H.range_embedding hs]
  exact eliminate h.rev hb ht h.markov.tree h.markov.ports hd hreg hl' (H.embedding hs) hf
    (ν (freeSet N v))⁻¹
end
end Transition.Table


#print axioms Transition.Table.Mixing.residual
