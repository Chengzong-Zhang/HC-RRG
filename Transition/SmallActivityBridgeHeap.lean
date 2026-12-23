import Transition.SmallActivityBridgeGeneration
import Transition.BranchRevealOrder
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

structure Heap (a : Forward N) (v : V) (i : Fin d) where
  pos : 0 < d-1
  prev : ℕ → V
  port : ℕ → Fin d
  start : prev 0 = v
  first : port 0 = i
  step : ∀ n j, prev (child (d-1) n j) = N (prev n) (port n)
  next : ∀ n j, port (child (d-1) n j) = a.next (prev n) (port n) j

namespace Heap

def loc (a : Forward N) (v : V) (i : Fin d) (hb : 0 < d-1) : ℕ → V × Fin d
  | 0 => (v,i)
  | n+1 =>
    let x := loc a v i hb (n/(d-1))
    (N x.1 x.2, a.next x.1 x.2 ⟨n%(d-1),Nat.mod_lt _ hb⟩)
  termination_by n => n
  decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem loc_child (a : Forward N) (v : V) (i : Fin d) (hb : 0 < d-1)
    (n : ℕ) (j : Fin (d-1)) :
    loc a v i hb (child (d-1) n j) =
      let x := loc a v i hb n
      (N x.1 x.2,a.next x.1 x.2 j) := by
  have hn : 0 < child (d-1) n j := by unfold child;omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := (siblings_are_a_partition hb (show 0 < z+1 by omega)).unique
    (y₁:=(n,j)) (y₂:=(z/(d-1),⟨z%(d-1),Nat.mod_lt _ hb⟩))
    hz (by simpa [parentOf] using child_parent hb (show 0 < z+1 by omega))
  have h₁ : n = z/(d-1) := congrArg Prod.fst he
  have h₂ : j = (⟨z%(d-1),Nat.mod_lt _ hb⟩ : Fin (d-1)) := congrArg Prod.snd he
  rw [hz,loc,h₁,h₂]

def build (a : Forward N) (v : V) (i : Fin d) (hb : 0 < d-1) : Heap a v i where
  pos := hb
  prev n := (loc a v i hb n).1
  port n := (loc a v i hb n).2
  start := by rw [loc]
  first := by rw [loc]
  step n j := by rw [loc_child]
  next n j := by rw [loc_child]

variable (H : Heap a v i)
def vertex (n : ℕ) := N (H.prev n) (H.port n)
def sector (n : ℕ) := Side a (H.prev n) (H.port n)
def slot (n : ℕ) := H.vertex (n+1)

theorem vertex_zero : H.vertex 0 = N v i := by rw [vertex,H.start,H.first]
theorem sector_zero : H.sector 0 = Side a v i := by rw [sector,H.start,H.first]
theorem vertex_in (n : ℕ) : H.vertex n ∈ H.sector n := child_in _ _ _

theorem sector_child (n : ℕ) (j : Fin (d-1)) : H.sector (child (d-1) n j) ⊆ H.sector n := by
  rw [sector,H.step,H.next];exact sub_side _ _ _ _

theorem vertex_child (n : ℕ) (j : Fin (d-1)) :
    H.vertex (child (d-1) n j) = N (H.vertex n) (a.next (H.prev n) (H.port n) j) := by
  rw [vertex,H.step,H.next];rfl

theorem siblings (hs : TreeShape a) (n : ℕ) {j k : Fin (d-1)} (hne : j ≠ k) :
    Disjoint (H.sector (child (d-1) n j)) (H.sector (child (d-1) n k)) := by
  simp only [sector,H.step,H.next]
  exact side_disjoint hs _ (fun he => hne (a.inj _ _ he))

theorem previous (hs : TreeShape a) (n : ℕ) (j : Fin (d-1)) :
    H.vertex n ∉ H.sector (child (d-1) n j) := by
  rw [sector,H.step];exact parent_out hs _ _
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.build