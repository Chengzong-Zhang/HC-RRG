import Transition.SmallActivityBridgeFiniteProj
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}
variable [Countable V]

def Invariant (x : Vector ν) := ∀ j, ∀ᵐ t ∂ν, x (shift j t) = x t

def Projects (x m : Vector ν) :=
  Invariant m ∧ ∀ z : Vector ν, Invariant z → ⟪m,z⟫_ℝ = ⟪x,z⟫_ℝ

theorem Reversible.projects (h : Reversible N ν l) (ht : T.Connected) (hN : TreePorts T N)
    {x : V → Vector ν} (hx : x ∈ core N ν) :
    ∃ m : V → Vector ν, m ∈ Approx N ν ∧ ∀ i, Projects (x i) (m i) := by
  choose m hm hm' h' using fun i => h.finiteProj_converges i (x i)
  refine ⟨m,?_,fun i => ⟨(h.all_fixed ht hN i (m i)).mp (hm' i),fun z hz =>
    h' i z ((h.all_fixed ht hN i z).mpr hz)⟩⟩
  have ht' : Tendsto (fun k i => h.finiteProj k i (x i)) atTop (𝓝 m) :=
    tendsto_pi_nhds.mpr hm
  exact isClosed_closure.mem_of_tendsto ht' (Eventually.of_forall fun k => h.finiteProj_approx k hx)

def mark (i : V) (t : Record V) := t.2 i []

omit [Countable V] in
theorem mark_scalar (N : V → Fin d → V) : ScalarTest N mark := by
  refine ⟨fun i => by unfold mark;fun_prop,?_⟩
  intro m J g R W _ π _
  exact ⟨fun X i => Spread.z J g R i X,fun _ _ => rfl⟩

theorem LimitData.projected (h : LimitData T N o ν C B y) (ht : T.Connected)
    (hN : TreePorts T N) (hl : 0 < y 0) :
    ∃ x m : V → Vector ν, Realizes ν mark x ∧ m ∈ Approx N ν ∧
      (∀ i, Projects (x i) (m i)) ∧
      -(C * ⟪m o,m o⟫_ℝ) ≤ ∑ j, ⟪m o,m (N o j)⟫_ℝ := by
  letI := h.probability
  have hx (i : V) : MemLp (mark i) 2 ν := by
    apply MemLp.of_bound ((mark_scalar N).1 i).measurable.aestronglyMeasurable B
    filter_upwards [h.bounded] with t ht'
    rw [Real.norm_eq_abs]
    exact ht' i []
  let x := fun i => (hx i).toLp (mark i)
  have hx' : Realizes ν mark x := fun i => (hx i).coeFn_toLp
  have hr : Reversible N ν (y 0) := ⟨hl,h.consistent,h.db⟩
  obtain ⟨m,hm,hm'⟩ := hr.projects ht hN (x:=x) ⟨mark,mark_scalar N,hx'⟩
  exact ⟨x,m,hx',hm,hm',h.lower_L2 m hm⟩
end
end Transition.Table
#print axioms Transition.Table.LimitData.projected