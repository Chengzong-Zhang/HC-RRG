import Transition.SmallActivityBridgeCoefficients
import Transition.TableCompactAssembly
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

theorem Coefficients.excludes {ε : ℝ} (h : Coefficients d ε) (hε : ε ≤ 1/100) :
    ExcludesMarkedTree d := by
  intro V hV hI T N o ν B y hT hN hreg hc hl hl' _ hg hbal
  letI := hc.probability
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := h.1;omega)
  have hp : 0 < y 0 := lt_of_lt_of_le (by positivity) hl
  have hr : Reversible N ν (y 0) := ⟨hp,hc.consistent,hc.db⟩
  have hs := hc.toLimitData.global_lower hT.1 hN hp
  have h₁ := h.marked hT hN hreg hl' hr hg hc.bounded (v:=o) hc.summable hbal hs
  have h₂ := edge_quarter hp.le hl' (tableEnergy_nn hp.le ν o) (tableH_nn T N ν (y 0) o) hε
  linarith only [h₁,h₂,tableH_nn T N ν (y 0) o,hc.violation]

theorem excludes_marked_tree : ∀ᶠ d in atTop, ExcludesMarkedTree d := by
  filter_upwards [coefficients (1/100) (by norm_num)] with d hd
  exact hd.excludes le_rfl

theorem no_badLimit : ∀ᶠ d in atTop, ¬ BadLimit d :=
  excludes_marked_tree.mono fun _ h => no_badLimit_of_markedTree h
end
end Transition.Table
#print axioms Transition.Table.excludes_marked_tree
#print axioms Transition.Table.no_badLimit
