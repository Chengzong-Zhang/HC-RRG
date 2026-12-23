import Transition.RateCover
import Transition.RateProduct

namespace Transition.Band
noncomputable section
open Finset Classical
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {l : ℝ}

/-- Enumeration of all the forward ports after moving from v via i. -/
structure Forward (N : V → Fin d → V) where
  rev : ∀ v i, ∃ j, N (N v i) j = v
  next : V → Fin d → Fin (d-1) → Fin d
  inj : ∀ v i, Function.Injective (next v i)
  away : ∀ v i j, N (N v i) (next v i j) ≠ v
  onto : ∀ v i k, N (N v i) k ≠ v → ∃ j, next v i j = k

theorem Forward.step (a : Forward N) (s : V → Bool) (l : ℝ) (k : ℕ) (v : V) (i : Fin d) :
    treeMsg N s l (k+1) (N v i) v = bp l (fun j =>
      treeMsg N s l k (N (N v i) (a.next v i j)) (N v i)) := by
  let f := fun j => treeMsg N s l k (N (N v i) j) (N v i)
  have he : (∏ j, (1-(if N (N v i) j = v then 0 else f j))) =
      ∏ j, (1-f (a.next v i j)) := by
    have hh (j) : 1-(if N (N v i) j = v then 0 else f j) =
        if N (N v i) j ≠ v then 1-f j else 1 := by split <;> simp [*]
    simp_rw [hh]
    rw [← prod_filter]
    symm
    apply prod_bij (fun j _ => a.next v i j)
    · exact fun j _ => mem_filter.mpr ⟨mem_univ _,a.away _ _ _⟩
    · exact fun _ _ _ _ h => a.inj _ _ h
    · intro j hj
      obtain ⟨k,hk⟩ := a.onto v i j (mem_filter.mp hj).2
      exact ⟨k,mem_univ _,hk⟩
    · exact fun _ _ => rfl
  unfold f at he
  rw [treeMsg,bp,bp,he]

def leaf (x : Bool) : Branch Unit where
  weight := fun _ => 1
  occupied := fun _ => x
  nonneg := fun _ => zero_le_one
  pos := by simp

theorem leaf_p (x : Bool) : (leaf x).p = if x then 1 else 0 := by
  simp [leaf,Branch.p,Branch.occ,Branch.Z]

def depthType (d : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Bool × (Fin (d-1) → depthType d k)

instance depthFinite (d : ℕ) : ∀ k, Fintype (depthType d k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := depthFinite d k
    inferInstanceAs (Fintype (Bool × (Fin (d-1) → depthType d k)))

def Forward.branch (a : Forward N) (hl : 0 ≤ l) (s : V → Bool) :
    ∀ k, V → Fin d → Branch (depthType d k)
  | 0, v, i => leaf (s (N v i))
  | k+1, v, i => joinBranch l hl (fun j => Forward.branch a hl s k (N v i) (a.next v i j))

def Forward.observed (a : Forward N) (s : V → Bool) : ∀ k, V → Fin d → depthType d k
  | 0, _, _ => ()
  | k+1, v, i => (s (N v i),fun j => Forward.observed a s k (N v i) (a.next v i j))

theorem Forward.branch_p (a : Forward N) (hl : 0 ≤ l) (s : V → Bool) (k : ℕ)
    (v : V) (i : Fin d) : (a.branch hl s k v i).p = treeMsg N s l k (N v i) v := by
  induction k generalizing v i with
  | zero => exact leaf_p _
  | succ k ih =>
    rw [a.step]
    change (joinBranch l hl (fun j => a.branch hl s k (N v i) (a.next v i j))).p = _
    rw [attach_root]
    simp_rw [ih]

end
end Transition.Band
#print axioms Transition.Band.Forward.branch_p
