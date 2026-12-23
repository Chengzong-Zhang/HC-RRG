import Transition.BranchRevealFiltration
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace Transition.BranchFiltration
open Classical Filter MeasureTheory Finset
open scoped Topology
noncomputable section

/-- Breadth-first indexing of the b children of vertex v. -/
def child (b v : ℕ) (j : Fin b) := b*v+1+j.val

def parentOf (b v : ℕ) := (v-1)/b

theorem child_parent {b : ℕ} (hb : 0 < b) {v : ℕ} (hv : 0 < v) :
    child b (parentOf b v) ⟨(v-1)%b,Nat.mod_lt _ hb⟩ = v := by
  simp only [child,parentOf]
  have h := Nat.mod_add_div (v-1) b
  omega

theorem parent_child {b : ℕ} (hb : 0 < b) (v : ℕ) (j : Fin b) :
    parentOf b (child b v j) = v := by
  unfold parentOf child
  rw [show b*v+1+j.val-1 = j.val+b*v by omega,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt j.isLt,zero_add]

theorem siblings_are_a_partition {b : ℕ} (hb : 0 < b) {v : ℕ} (hv : 0 < v) :
    ∃! pj : ℕ × Fin b, child b pj.1 pj.2 = v := by
  refine ⟨⟨parentOf b v,⟨(v-1)%b,Nat.mod_lt _ hb⟩⟩,child_parent hb hv,?_⟩
  intro pj hp
  have hparent := congrArg (parentOf b) hp
  rw [parent_child hb] at hparent
  apply Prod.ext hparent
  apply Fin.ext
  have hj := child_parent hb hv
  simp only [child] at hp hj ⊢
  change pj.1 = parentOf b v at hparent
  rw [hparent] at hp
  omega

/-- The number of coordinates read after the first k sibling groups,
including the root as its own group. -/
def frontier (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b*k+1

theorem frontier_mono (b : ℕ) : Monotone (frontier b) := by
  intro i j h
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simpa only [frontier] using Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.le_of_succ_le_succ h)) 1

theorem group_bounds {b : ℕ} (hb : 0 < b) (v : ℕ) (j : Fin b) :
    v < frontier b (v+1) ∧ frontier b (v+1) ≤ child b v j ∧
      child b v j < frontier b (v+2) := by
  simp only [frontier,child]
  have hv := Nat.le_mul_of_pos_left v hb
  have hj := j.isLt
  rw [Nat.mul_succ]
  omega

private def prefixSpace (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ i : Fin k, MeasurableSpace.comap (fun x : ℕ → Bool => x i.val) inferInstance

def heapFiltration (b : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq := fun k => prefixSpace (frontier b k)
  mono' := by
    intro i j h
    apply iSup_le
    intro k
    exact le_iSup (fun t : Fin (frontier b j) =>
      MeasurableSpace.comap (fun x : ℕ → Bool => x t.val) inferInstance)
      ⟨k.val,k.isLt.trans_le (frontier_mono b h)⟩
  le' := by
    intro k
    apply iSup_le
    intro i
    exact (show Measurable (fun x : ℕ → Bool => x i.val) from measurable_pi_apply i.val).comap_le

theorem heap_zero (b : ℕ) : heapFiltration b 0 = ⊥ := by
  change prefixSpace 0 = ⊥
  simp [prefixSpace]

theorem heap_total {b : ℕ} (hb : 0 < b) :
    (⨆ k, heapFiltration b k) = (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  apply le_antisymm (iSup_le fun k => (heapFiltration b).le k)
  change (⨆ i : ℕ, MeasurableSpace.comap (fun x : ℕ → Bool => x i) inferInstance) ≤ _
  apply iSup_le
  intro i
  have hi : i < frontier b (i+1) := by
    change i < b*i+1
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left i hb)
  have he : MeasurableSpace.comap (fun x : ℕ → Bool => x i) inferInstance ≤
      heapFiltration b (i+1) := by
    exact le_iSup (fun j : Fin (frontier b (i+1)) =>
      MeasurableSpace.comap (fun x : ℕ → Bool => x j.val) inferInstance) ⟨i,hi⟩
  exact he.trans (le_iSup (heapFiltration b) (i+1))

end
end Transition.BranchFiltration

#print axioms Transition.BranchFiltration.heap_total
