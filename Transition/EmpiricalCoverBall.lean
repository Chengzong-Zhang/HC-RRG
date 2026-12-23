import Transition.RateTreeGeometryPaths
import Transition.EmpiricalBallTree

namespace Transition.Empirical
open Classical Finset SimpleGraph Part Local Band P8Hardcore
noncomputable section

variable {V U : Type} {T : SimpleGraph V} {G : SimpleGraph U} (f : T →g G)
variable {S : Set U}

private def mapInto : {v w : V} → (p : T.Walk v w) →
    (h : ∀ x ∈ p.support, f x ∈ S) →
    (G.induce S).Walk ⟨f v,h v p.start_mem_support⟩ ⟨f w,h w p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons e p, h => by
    refine .cons ?_ (mapInto p (fun x hx => h x (by simp [hx])))
    exact f.map_rel e

private theorem mapInto_length {v w : V} (p : T.Walk v w)
    (h : ∀ x ∈ p.support, f x ∈ S) : (mapInto f p h).length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [mapInto,ih]

private theorem mapInto_getVert {v w : V} (p : T.Walk v w)
    (h : ∀ x ∈ p.support, f x ∈ S) (j : ℕ) :
    ((mapInto f p h).getVert j).val = f (p.getVert j) := by
  induction p generalizing j with
  | nil => rfl
  | cons e p ih => cases j <;> simp [mapInto,Walk.getVert_cons_succ,ih]

variable (hf : ∀ v, Set.InjOn f (T.neighborSet v))

include hf in
private theorem mapInto_isPath (hS : (G.induce S).IsAcyclic) {v w : V} (p : T.Walk v w)
    (hp : p.IsPath) (h : ∀ x ∈ p.support, f x ∈ S) : (mapInto f p h).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons v u w e p ih =>
    obtain ⟨hq,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
    let hi : ∀ x ∈ p.support, f x ∈ S := fun x hx => h x (by simp [hx])
    have hn' : (mapInto f p hi).getVert 1 ≠ ⟨f v,h v (Walk.cons e p).start_mem_support⟩ := by
      intro he
      have he' : f (p.getVert 1) = f v := (mapInto_getVert f p hi 1).symm.trans
        (congrArg Subtype.val he)
      by_cases hnil : p.Nil
      · have hu : p.getVert 1 = u := by cases p <;> simp_all [Walk.nil_iff_length_eq]
        rw [hu] at he'
        exact (f.map_rel e).ne he'.symm
      · have hv := hf u (Walk.adj_snd hnil) e.symm he'
        exact hn (Eq.mp (congrArg (fun x => x ∈ p.support) hv) (p.getVert_mem_support 1))
    let e' : (G.induce S).Adj
        ⟨f v,h v (Walk.cons e p).start_mem_support⟩ ⟨f u,hi u p.start_mem_support⟩ := f.map_rel e
    exact prepend_path hS e' _ (ih hq hi) hn'

include hf in
private theorem equal_vertices_of_image {o x y : V} (p : T.Walk o x) (q : T.Walk o y)
    (h : p.length = q.length) (hv : ∀ j, f (p.getVert j) = f (q.getVert j)) : x = y := by
  have he (j : ℕ) (hj : j ≤ p.length) : p.getVert j = q.getVert j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp' := p.adj_getVert_succ (show j < p.length by omega)
      have hq' := q.adj_getVert_succ (show j < q.length by omega)
      rw [← ih (by omega)] at hq'
      exact hf (p.getVert j) hp' hq' (hv (j+1))
  have he' := he p.length le_rfl
  rw [Walk.getVert_length,h,Walk.getVert_length] at he'
  exact he'

include hf in
theorem injective_cover_ball {o x y : V} (p : T.Walk o x) (q : T.Walk o y)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ j ∈ p.support, f j ∈ S) (hqS : ∀ j ∈ q.support, f j ∈ S)
    (hS : (G.induce S).IsAcyclic) (he : f x = f y) : x = y := by
  let p' := mapInto f p hpS
  let q' := mapInto f q hqS
  have ht : (⟨f x,hpS x p.end_mem_support⟩ : S) = ⟨f y,hqS y q.end_mem_support⟩ := Subtype.ext he
  have hpp := mapInto_isPath f hf hS p hp hpS
  have hqq : (q'.copy rfl ht.symm).IsPath := by simpa using mapInto_isPath f hf hS q hq hqS
  have h := congrArg Subtype.val (hS.path_unique ⟨p',hpp⟩ ⟨q'.copy rfl ht.symm,hqq⟩)
  change p' = q'.copy rfl ht.symm at h
  refine equal_vertices_of_image f hf p q ?_ ?_
  · simpa only [p',q',Walk.length_copy,mapInto_length] using congrArg Walk.length h
  · intro j
    simpa only [p',q',Walk.getVert_copy,mapInto_getVert] using
      congrArg (fun w : (G.induce S).Walk _ _ => (w.getVert j).val) h

variable {n d : ℕ} {J : Graph n} {N : V → Fin d → V} {π : V → Fin n}

def coverHom (hN : TreePorts T N) (hπ : Covers N J π) : T →g J where
  toFun := π
  map_rel' := fun {x y} hxy => by
    obtain ⟨i,rfl⟩ := hN.complete x y hxy
    exact hπ.adj x i

theorem cover_path_close (hN : TreePorts T N) (hπ : Covers N J π) {o x : V}
    {r : ℕ} (p : T.Walk o x) (hp : p.length ≤ r) : Close J r (π o) (π x) :=
  ⟨p.map (coverHom hN hπ),by simpa using hp⟩

theorem cover_ball_inj (hN : TreePorts T N) (hπ : Covers N J π) (o : V) (r : ℕ)
    (ht : (J.induce (↑(ball J r (π o)) : Set (Fin n))).IsAcyclic) :
    Set.InjOn π {x | ∃ p : T.Walk o x, p.length ≤ r} := by
  intro x hx y hy he
  obtain ⟨px,hx⟩ := hx
  obtain ⟨py,hy⟩ := hy
  have hs {z : V} (p : T.Walk o z) (hp : p.length ≤ r) (j : V) (hj : j ∈ p.bypass.support) :
      π j ∈ ball J r (π o) :=
    mem_filter.mpr ⟨mem_univ _,cover_path_close hN hπ (p.bypass.takeUntil j hj)
      ((p.bypass.length_takeUntil_le hj).trans (p.length_bypass_le.trans hp))⟩
  have hl (v : V) : Set.InjOn (coverHom hN hπ) (T.neighborSet v) := by
    intro u hu w hw he'
    obtain ⟨i,rfl⟩ := hN.complete v u hu
    obtain ⟨j,rfl⟩ := hN.complete v w hw
    exact congrArg (N v) (hπ.simple v he')
  exact injective_cover_ball (coverHom hN hπ) hl px.bypass py.bypass px.bypass_isPath
    py.bypass_isPath (hs px hx) (hs py hy) ht he

end
end Transition.Empirical

#print axioms Transition.Empirical.injective_cover_ball
#print axioms Transition.Empirical.cover_ball_inj
