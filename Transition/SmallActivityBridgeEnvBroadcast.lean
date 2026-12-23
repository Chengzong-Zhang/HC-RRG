import Transition.RateTreeGeometryPaths
import Transition.GeometryVacancyFieldSpecs
namespace Transition.Table.Env.Broadcast
noncomputable section
open Classical Finset Filter MeasureTheory SimpleGraph Function Band
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {o u v w : V}
  {p q l : ℝ} {s : V → Bool}

def trace (s : V → Bool) : ∀ {o v : V}, T.Walk o v → Bool → Bool
  | _,_,.nil,b => b
  | _,_,@Walk.cons _ _ _ v _ _ P,b => trace s P (s v && !b)

def spin (ht : T.IsTree) (o : V) (b : Bool) (s : V → Bool) (v : V) :=
  trace s (ht.existsUnique_path o v).exists.choose b

theorem spin_path (ht : T.IsTree) {P : T.Walk o v} (hp : P.IsPath) (s : V → Bool) (b : Bool) :
    spin ht o b s v = trace s P b := by
  unfold spin
  rw [(ht.existsUnique_path o v).unique (ht.existsUnique_path o v).exists.choose_spec hp]

@[simp] theorem spin_root (ht : T.IsTree) (o : V) (b : Bool) (s : V → Bool) :
    spin ht o b s o = b :=
  spin_path ht (Walk.IsPath.nil : (Walk.nil : T.Walk o o).IsPath) s b

theorem spin_edge (ht : T.IsTree) (h : T.Adj o u) (s : V → Bool) (b : Bool) :
    spin ht o b s u = (s u && !b) := by
  have hp : (Walk.cons h Walk.nil).IsPath := by rw [Walk.cons_isPath_iff];simp [h.ne]
  rw [spin_path ht hp,trace,trace]

theorem trace_meas (P : T.Walk o v) {b : (V → Bool) → Bool} (hb : Measurable b) :
    Measurable fun s => trace s P (b s) := by
  induction P generalizing b with
  | nil => exact hb
  | @cons x y z h P ih =>
    simp only [trace]
    exact ih ((measurable_of_countable (fun p : Bool × Bool => p.1 && !p.2)).comp
      ((measurable_pi_apply y).prodMk hb))

theorem spin_meas (ht : T.IsTree) (o : V) (b : Bool) : Measurable (spin ht o b) :=
  measurable_pi_lambda _ fun v => trace_meas _ measurable_const

theorem trace_off (P : T.Walk o v) (hu : u ∉ P.support) (s : V → Bool) (c b : Bool) :
    trace (update s u c) P b = trace s P b := by
  induction P generalizing b with
  | nil => rfl
  | @cons x y z h P ih =>
    have hn : u ∉ P.support := fun h' => hu (by simp [h'])
    have hy : y ≠ u := fun he => hn (he ▸ P.start_mem_support)
    rw [trace,trace,update_of_ne hy,ih hn]

theorem root_free (ht : T.IsTree) (o : V) (s : V → Bool) (c b : Bool) :
    spin ht o b (update s o c) = spin ht o b s := by
  funext z
  obtain ⟨P,hp,_⟩ := ht.existsUnique_path o z
  rw [spin_path ht hp,spin_path ht hp]
  cases P with
  | nil => rfl
  | @cons x y z h P =>
    rw [trace,trace,update_of_ne h.ne.symm,trace_off P ((Walk.cons_isPath_iff _ _).mp hp).2]

theorem side_free (ht : T.IsTree) (h : T.Adj o u)
    (hs : ∀ P : T.Walk u v, ¬(Walk.cons h P).IsPath)
    (s : V → Bool) (c b : Bool) :
    spin ht o b (update s u c) v = spin ht o b s v := by
  obtain ⟨P,hp,_⟩ := ht.existsUnique_path o v
  have hn : P.getVert 1 ≠ u := by
    intro he
    cases P with
    | nil => exact h.ne he
    | @cons x y z hy P =>
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero] at he
      subst y
      exact hs P hp
  exact (spin_path ht hp _ _).trans ((trace_off P
    ((Walk.cons_isPath_iff _ _).mp (prepend_path ht.2 h.symm P hp hn)).2 _ _ _).trans
    (spin_path ht hp _ _).symm)

theorem reroot (ht : T.IsTree) (h : T.Adj o u) (s : V → Bool) {b c : Bool}
    (hb : (s o && !c) = b) (hc : (s u && !b) = c) :
    spin ht o b s = spin ht u c s := by
  funext v
  obtain ⟨P,hp,_⟩ := ht.existsUnique_path o v
  by_cases he : P.getVert 1 = u
  · cases P with
    | nil => exact (h.ne he).elim
    | @cons x y z hy P =>
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero] at he
      subst y
      rw [spin_path ht hp,trace,hc,spin_path ht ((Walk.cons_isPath_iff _ _).mp hp).1]
  rw [spin_path ht hp,spin_path ht (prepend_path ht.2 h.symm P hp he),trace,hb]

theorem edge_pair (ht : T.IsTree) (h : T.Adj o u) (s : V → Bool) {b c : Bool}
    (hb : (b && !c) = b) (hc : (c && !b) = c) :
    spin ht o b (update s u c) = spin ht u c (update s o b) := by
  rw [← root_free ht o _ b b,reroot ht h _ (c:=c) (by simp [hb])
    (by rw [update_of_ne h.ne.symm,update_self,hc]),update_comm h.ne.symm,root_free]

end
end Transition.Table.Env.Broadcast
#print axioms Transition.Table.Env.Broadcast.edge_pair