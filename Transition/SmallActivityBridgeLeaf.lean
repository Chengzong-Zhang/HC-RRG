import Transition.SmallActivityBridgeSpinApprox
namespace Transition.TreeLaw
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {l : ℝ}
  {μ ν : Measure (V → Bool)}

theorem joined {u v w : V} (ht : T.IsTree) (p : T.Walk u v) (q : T.Walk u w)
    (hp : p.IsPath) (hq : q.IsPath) (hn : p.getVert 1 ≠ q.getVert 1) :
    ∃ r : T.Walk v w, r.IsPath ∧ r.length = p.length + q.length := by
  induction p with
  | nil => exact ⟨q,hq,by simp⟩
  | @cons x y z h p ih =>
    obtain ⟨hp',hx⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hn' : q.getVert 1 ≠ y := by
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero] at hn
      exact Ne.symm hn
    have hpath := Band.prepend_path ht.2 h.symm q hq hn'
    have hh : p.getVert 1 ≠ (Walk.cons h.symm q).getVert 1 := by
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero]
      intro he
      exact hx (he ▸ p.getVert_mem_support 1)
    obtain ⟨r,hr,he⟩ := ih (Walk.cons h.symm q) hp' hpath hh
    exact ⟨r,hr,by rw [he,Walk.length_cons,Walk.length_cons];omega⟩

def depth (ht : T.IsTree) (o u : V) := (ht.existsUnique_path u o).exists.choose.length

theorem depth_eq {o u : V} (ht : T.IsTree) {p : T.Walk u o} (hp : p.IsPath) :
    depth ht o u = p.length :=
  congrArg Walk.length ((ht.existsUnique_path u o).unique
    (ht.existsUnique_path u o).exists.choose_spec hp)

theorem leaf_side (ht : T.IsTree) (o u : V) (hn : u ≠ o) :
    ∃ w, ∃ h : T.Adj w u, depth ht o w < depth ht o u ∧
      ∀ z : V, z ≠ u → depth ht o z ≤ depth ht o u →
        ∀ p : T.Walk u z, ¬(Walk.cons h p).IsPath := by
  obtain ⟨q,hq,_⟩ := ht.existsUnique_path u o
  cases q with
  | nil => contradiction
  | @cons u w o h q =>
    obtain ⟨hq',hu⟩ := (Walk.cons_isPath_iff _ _).mp hq
    refine ⟨w,h.symm,?_,?_⟩
    · rw [depth_eq ht hq',depth_eq ht hq,Walk.length_cons]
      omega
    intro z hne hz p hp
    have hn' : q.getVert 1 ≠ (Walk.cons h.symm p).getVert 1 := by
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero]
      intro he
      exact hu (he ▸ q.getVert_mem_support 1)
    obtain ⟨r,hr,he⟩ := joined ht q _ hq' hp hn'
    rw [depth_eq ht hr.reverse,depth_eq ht hq,Walk.length_reverse,he,
      Walk.length_cons,Walk.length_cons] at hz
    cases p with
    | nil => contradiction
    | cons => rw [Walk.length_cons] at hz;omega

end
end Transition.TreeLaw
#print axioms Transition.TreeLaw.leaf_side