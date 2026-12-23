import Transition.SmallActivityBridgeEnvUniform
namespace Transition.Table.Env
noncomputable section
open Classical P8Hardcore Band SimpleGraph
set_option maxHeartbeats 1200000

variable {n d : ℕ} {V : Type} {T : SimpleGraph V} {G : Graph n} {N : V → Fin d → V}
  {π τ : V → Fin n} {v w o : V}

def nextVertex (T : SimpleGraph V) (τ : V → Fin n) (u : V) (i : Fin n) :=
  if h : ∃ z, T.Adj u z ∧ τ z = i then Classical.choose h else u

theorem nextVertex_spec (hN : TreePorts T N) (hτ : Covers N G τ)
    {u : V} {i : Fin n} (hi : G.Adj (τ u) i) :
    T.Adj u (nextVertex T τ u i) ∧ τ (nextVertex T τ u i) = i := by
  obtain ⟨j,hj⟩ := hτ.onto u i hi
  have h : ∃ z, T.Adj u z ∧ τ z = i := ⟨_,hN.adj _ _,hj⟩
  rw [nextVertex,dif_pos h]
  exact Classical.choose_spec h

def liftBack (π τ : V → Fin n) (w : V) : ∀ {u o : V}, T.Walk u o → V
  | _,_,.nil => w
  | u,_,.cons _ p => nextVertex T τ (liftBack π τ w p) (π u)

theorem liftBack_image (hN : TreePorts T N) (hπ : Covers N G π) (hτ : Covers N G τ)
    (p : T.Walk v o) (he : π o = τ w) : τ (liftBack π τ w p) = π v := by
  induction p with
  | nil => exact he.symm
  | @cons x y z h p ih =>
    obtain ⟨j,hj⟩ := hN.complete _ _ h.symm
    rw [liftBack]
    exact (nextVertex_spec hN hτ (show G.Adj (τ (liftBack π τ w p)) (π x) from by
      rw [ih he,← hj]
      exact hπ.adj _ _)).2

def rootLift (ht : T.IsTree) (π τ : V → Fin n) (o w v : V) :=
  liftBack π τ w (ht.existsUnique_path v o).exists.choose

theorem rootLift_eq (ht : T.IsTree) {p : T.Walk v o} (hp : p.IsPath) :
    rootLift ht π τ o w v = liftBack π τ w p := by
  unfold rootLift
  rw [(ht.existsUnique_path v o).unique (ht.existsUnique_path v o).exists.choose_spec hp]

theorem rootLift_base (ht : T.IsTree) : rootLift ht π τ o w o = w :=
  rootLift_eq ht (Walk.IsPath.nil : (Walk.nil : T.Walk o o).IsPath)

theorem rootLift_image (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ w) (i : V) :
    τ (rootLift ht π τ o w i) = π i :=
  liftBack_image hN hπ hτ _ he

theorem rootLift_cons (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ w)
    {i j : V} {h : T.Adj i j} {p : T.Walk j o} (hp : (Walk.cons h p).IsPath) :
    T.Adj (rootLift ht π τ o w i) (rootLift ht π τ o w j) := by
  have hp' := ((Walk.cons_isPath_iff _ _).mp hp).1
  obtain ⟨k,hk⟩ := hN.complete _ _ h.symm
  rw [rootLift_eq ht hp,rootLift_eq ht hp',liftBack]
  refine (nextVertex_spec hN hτ (show G.Adj (τ (liftBack π τ w p)) (π i) from ?_)).1.symm
  rw [liftBack_image hN hπ hτ p he,← hk]
  exact hπ.adj _ _

theorem rootLift_adj (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ w)
    {i j : V} (h : T.Adj i j) :
    T.Adj (rootLift ht π τ o w i) (rootLift ht π τ o w j) := by
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path j o
  by_cases hx : p.getVert 1 = i
  · cases p with
    | nil =>
      exact (h.ne hx.symm).elim
    | @cons j u z hj p =>
      simp only [Walk.getVert_cons_succ,Walk.getVert_zero] at hx
      subst u
      exact (rootLift_cons ht hN hπ hτ he hp).symm
  exact rootLift_cons ht hN hπ hτ he (prepend_path ht.2 h p hp hx)

theorem lift_identity (hN : TreePorts T N) (hπ : Covers N G π) {f : V → V}
    (hf : ∀ i j, T.Adj i j → T.Adj (f i) (f j)) (he : ∀ v, π (f v) = π v)
    (p : T.Walk v o) (ho : f o = o) : f v = v := by
  induction p with
  | nil => exact ho
  | @cons x y z h p ih =>
    have hd := hf y x h.symm
    rw [ih ho] at hd
    obtain ⟨i,hi⟩ := hN.complete _ _ hd
    obtain ⟨j,hj⟩ := hN.complete _ _ h.symm
    have hij : i = j := hπ.simple y (by simp only [hi,hj,he])
    exact hi.symm.trans ((congrArg _ hij).trans hj)

theorem lift_inverse (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ w) (i : V) :
    rootLift ht τ π w o (rootLift ht π τ o w i) = i := by
  refine lift_identity (f:=rootLift ht τ π w o ∘ rootLift ht π τ o w) hN hπ
    (fun _ _ h => rootLift_adj ht hN hτ hπ he.symm (rootLift_adj ht hN hπ hτ he h))
    (fun z => (rootLift_image ht hN hτ hπ he.symm _).trans
      (rootLift_image ht hN hπ hτ he z)) (ht.1 i o).some ?_
  simp only [Function.comp_apply,rootLift_base]

/-- Two covers of the same graph with matching root images differ by a tree
automorphism transporting every lifted vertex, including repeated fibers. -/
theorem cover_conjugacy (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ w) :
    ∃ e : T ≃g T, e o = w ∧ ∀ i, τ (e i) = π i := by
  let e : V ≃ V := ⟨rootLift ht π τ o w,rootLift ht τ π w o,
    lift_inverse ht hN hπ hτ he,lift_inverse ht hN hτ hπ he.symm⟩
  have ha {i j} : T.Adj (e i) (e j) ↔ T.Adj i j := by
    refine ⟨fun h => ?_,rootLift_adj ht hN hπ hτ he⟩
    have hh : T.Adj (e.symm (e i)) (e.symm (e j)) := rootLift_adj ht hN hτ hπ he.symm h
    simpa only [Equiv.symm_apply_apply] using hh
  exact ⟨⟨e,fun {_ _} => ha⟩,rootLift_base ht,rootLift_image ht hN hπ hτ he⟩

theorem rooted_cover_conjugacy (ht : T.IsTree) (hN : TreePorts T N)
    (hπ : Covers N G π) (hτ : Covers N G τ) (he : π o = τ o) :
    ∃ e : T ≃g T, e o = o ∧ ∀ i, τ (e i) = π i :=
  cover_conjugacy ht hN hπ hτ he

open Spread Local Empirical

theorem run_conjugacy (e : T ≃g T) (he : ∀ i, τ (e i) = π i)
    (X : State G) (L : List V) :
    Table.run G π X (L.map e.symm) = Table.run G τ X L := by
  induction L generalizing X with
  | nil => rfl
  | cons i L ih =>
    have hi : π (e.symm i) = τ i := by rw [← he,e.apply_symm_apply]
    simp only [Table.run,List.map_cons,List.foldl_cons,hi]
    exact ih _

theorem record_conjugacy (e : T ≃g T) (he : ∀ i, τ (e i) = π i)
    (g : Field G) (R : State G → ℝ) (X : State G) :
    act e (record G g R π X) = record G g R τ X := by
  have hi (i : V) : π (e.symm i) = τ i := by rw [← he,e.apply_symm_apply]
  apply Prod.ext <;> funext i L <;>
    simp only [act,record,run_conjugacy e he,hi]

theorem equivariant_scalar_test (ht : T.IsTree) (hN : TreePorts T N)
    {F : V → Record V → ℝ} (hc : ∀ i, Continuous (F i))
    (he : ∀ (e : T ≃g T) i t, F (e i) (act e t) = F i t) :
    ScalarTest N F := by
  refine ⟨hc,?_⟩
  intro m G g R W _ σ hσ
  have hy (X : State G) (i : Fin m) :
      ∃ y : ℝ, ∀ (u : W) j, σ u j = i → F j (record G g R (σ u) X) = y := by
    by_cases h : ∃ u : W, ∃ j : V, σ u j = i
    · obtain ⟨u,j,hj⟩ := h
      refine ⟨F j (record G g R (σ u) X),fun v k hk => ?_⟩
      obtain ⟨e,ho,hπ⟩ := cover_conjugacy ht hN (hσ u) (hσ v) (hj.trans hk.symm)
      have hh := he e j (record G g R (σ u) X)
      rwa [ho,record_conjugacy e hπ] at hh
    exact ⟨0,fun u j hj => False.elim (h ⟨u,j,hj⟩)⟩
  choose Y hY using hy
  exact ⟨Y,fun s j => hY s.1 _ s.2 j rfl⟩

end
end Transition.Table.Env
#print axioms Transition.Table.Env.rooted_cover_conjugacy
#print axioms Transition.Table.Env.equivariant_scalar_test