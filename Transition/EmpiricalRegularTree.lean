import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Data.Countable.Basic

namespace Transition.Empirical
open Classical SimpleGraph Finset
noncomputable section

/-- Addresses in a rooted tree of degree `q + 1`. The tail of an address
records its forward steps in reverse order. -/
inductive Address (q : ℕ) where
  | root
  | branch (i : Fin (q+1)) (steps : List (Fin q))

namespace Address
variable {q : ℕ}

instance : Countable (Address q) := by
  let encode : Address q → Option (Fin (q+1) × List (Fin q))
    | root => none
    | branch i L => some (i,L)
  exact Function.Injective.countable (f := encode)
    (fun x y h => by cases x <;> cases y <;> simp_all [encode])

def depth : Address q → ℕ
  | root => 0
  | branch _ L => L.length+1

def parent : Address q → Option (Address q)
  | root => none
  | branch _ [] => some root
  | branch i (_ :: L) => some (branch i L)

theorem parent_depth {x y : Address q} (h : parent x = some y) : depth x = depth y+1 := by
  cases x with
  | root => simp [parent] at h
  | branch i L =>
    cases L <;> simp only [parent, Option.some.injEq] at h <;> subst y <;> simp [depth]

def tree (q : ℕ) : SimpleGraph (Address q) where
  Adj x y := parent x = some y ∨ parent y = some x
  symm _ _ := Or.symm
  loopless x h := by
    have he := parent_depth (h.elim id id)
    omega

private theorem reachable_root (i : Fin (q+1)) (L : List (Fin q)) :
    (tree q).Reachable root (branch i L) := by
  induction L with
  | nil => exact Adj.reachable (Or.inr rfl)
  | cons j L ih => exact ih.trans (Adj.reachable (Or.inr rfl))

theorem isTree (q : ℕ) : (tree q).IsTree := by
  constructor
  · refine (connected_iff_exists_forall_reachable (tree q)).mpr ⟨root,fun x => ?_⟩
    cases x with
    | root => exact Reachable.rfl
    | branch i L => exact reachable_root i L
  · intro x c hc
    have hmax : ∃ y ∈ c.support, ∀ z ∈ c.support, depth z ≤ depth y := by
      simpa only [List.mem_toFinset] using
        exists_max_image c.support.toFinset depth ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨y,hy,hm⟩ := hmax
    let w := c.rotate hy
    have hw : w.IsCycle := hc.rotate hy
    have hm' (z : Address q) (hz : z ∈ w.support) (hne : z ≠ y) : depth z ≤ depth y := by
      have htail := w.cons_support_tail hw.not_nil
      rw [← htail] at hz
      have hz' : z ∈ w.support.tail := by
        rw [← htail, List.tail_cons]
        simpa [hne] using hz
      exact hm z (List.mem_of_mem_tail ((c.support_rotate hy).mem_iff.mp hz'))
    have hparent (z : Address q) (h : (tree q).Adj y z) (hz : depth z ≤ depth y) :
        parent y = some z := by
      rcases h with h|h
      · exact h
      · have := parent_depth h
        omega
    have h₁ := hparent w.snd (Walk.adj_snd hw.not_nil)
      (hm' _ (Walk.getVert_mem_support _ _) (Walk.adj_snd hw.not_nil).ne.symm)
    have h₂ := hparent w.penultimate (Walk.adj_penultimate hw.not_nil).symm
      (hm' _ (Walk.getVert_mem_support _ _) (Walk.adj_penultimate hw.not_nil).ne)
    exact hw.snd_ne_penultimate (Option.some.inj (h₁.symm.trans h₂))

def neighbor : Address q → Fin (q+1) → Address q
  | root => fun i => branch i []
  | branch i [] => Fin.cases root (fun j => branch i [j])
  | branch i (j :: L) => Fin.cases (branch i L) (fun k => branch i (k :: j :: L))

theorem neighbor_adj (v : Address q) (j : Fin (q+1)) : (tree q).Adj v (neighbor v j) := by
  cases v with
  | root => exact Or.inr rfl
  | branch i L =>
    cases L <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      first | exact Or.inl rfl | exact Or.inr rfl

theorem neighbor_injective (v : Address q) : Function.Injective (neighbor v) := by
  intro j k he
  cases v with
  | root => simpa [neighbor] using he
  | branch i L =>
    cases L with
    | nil =>
      refine Fin.cases ?_ (fun j => ?_) j he <;> refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [neighbor,Fin.cases_zero,Fin.cases_succ]
    | cons a L =>
      refine Fin.cases ?_ (fun j => ?_) j he <;> refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · intro h
        have hh := congrArg depth h
        simp [neighbor, depth] at hh <;> omega
      · intro h
        have hh := congrArg depth h
        simp [neighbor, depth] at hh <;> omega
      · simp [neighbor]

theorem neighbor_onto (v w : Address q) (h : (tree q).Adj v w) : ∃ j, neighbor v j = w := by
  rcases h with h|h
  · cases v with
    | root => simp [parent] at h
    | branch i L =>
      cases L <;> simp only [parent,Option.some.injEq] at h <;> subst w <;> exact ⟨0,rfl⟩
  · cases w with
    | root => simp [parent] at h
    | branch i L =>
      cases L with
      | nil =>
        simp only [parent,Option.some.injEq] at h
        subst v
        exact ⟨i,rfl⟩
      | cons j L =>
        simp only [parent,Option.some.injEq] at h
        subst v
        cases L <;> exact ⟨j.succ,rfl⟩

theorem regular (v : Address q) : ((tree q).neighborSet v).ncard = q+1 := by
  let e : Fin (q+1) ≃ (tree q).neighborSet v := Equiv.ofBijective
    (fun j => ⟨neighbor v j,neighbor_adj v j⟩)
    ⟨fun _ _ h => neighbor_injective v (congrArg Subtype.val h),fun w => by
      obtain ⟨j,h⟩ := neighbor_onto v w.val w.property
      exact ⟨j,Subtype.ext h⟩⟩
  rw [← Set.Nat.card_coe_set_eq,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

end Address
end
end Transition.Empirical

#print axioms Transition.Empirical.Address.isTree
#print axioms Transition.Empirical.Address.regular
