import Transition.SmallActivityBridgeEnvTheorem
import Transition.BranchHeapSpinSemantic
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
variable {e : T ≃g T} {w z : V}

namespace Env
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {σ : Measure (V → Bool)}
variable {F : V → World Ω V → ℝ} {x : World Ω V} {s : V → Bool}


theorem uniform_rate {P : ℕ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/100 → ∀ᶠ d in atTop, P d ε) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ d, 0 < r d ∧ r d ≤ 1/100) ∧
      ∀ᶠ d in atTop, P d (r d) := by
  let x (k : ℕ) : ℝ := (1/((k:ℝ)+1))/100
  have hx (k : ℕ) : 0 < x k ∧ x k ≤ 1/100 := by
    unfold x
    exact ⟨by positivity,div_le_div_of_nonneg_right
      ((div_le_iff₀ (by positivity : (0:ℝ)<k+1)).mpr (by simp)) (by norm_num)⟩
  have h0 : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (100:ℝ))
  choose f hf using fun k => eventually_atTop.mp (h (x k) (hx k).1 (hx k).2)
  let a (m : ℕ) := Nat.findGreatest (fun k => f k ≤ m) m
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (f k)] with m hm hf'
    exact Nat.le_findGreatest hm (show (fun i => f i ≤ m) k from hf')
  refine ⟨x ∘ a,h0.comp ha,fun d => hx (a d),?_⟩
  filter_upwards [eventually_ge_atTop (f 0)] with m hm
  have h₁ : f (a m) ≤ m := Nat.findGreatest_spec (P:=fun k => f k ≤ m) (Nat.zero_le m)
    (show (fun i => f i ≤ m) 0 from hm)
  exact hf (a m) m h₁

theorem theorem132_rate :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ d, 0 < r d ∧ r d ≤ 1/100) ∧
      ∀ᶠ d in atTop, CoerciveAt d (r d) :=
  uniform_rate (P:=CoerciveAt) theorem132_proved

theorem ports_and_countable (hT : T.IsTree) (hd : 0 < d)
    (hreg : ∀ v, (T.neighborSet v).ncard = d) :
    Countable V ∧ ∃ N : V → Fin d → V, TreePorts T N := by
  obtain ⟨N,hN⟩ := regular_tree_ports hd hreg
  exact ⟨ports_countable hN hT.1,N,hN⟩
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.theorem132_rate
#print axioms Transition.Table.Env.ports_and_countable