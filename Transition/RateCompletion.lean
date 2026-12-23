import Transition.RateTreeShape
import Transition.RateLegal

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ}

theorem TreeShape.edge (h : TreeShape a) (hl : 0 ≤ l) (s t : V → Bool) (k : ℕ)
    (v : V) (i : Fin d) (ht : ∀ x ∈ a.front k v i, s x = t x) :
    edgeMass (a.branch hl s k v i) (t v) (a.observed t k v i) =
      compatible (t v) (t (N v i)) * ∏ x ∈ a.sites k v i, factor N l t x := by
  induction k generalizing v i with
  | zero =>
    have he := ht (N v i) (by simp [Forward.front])
    rw [edge_weight]
    change compatible (t v) (s (N v i))*1 = _
    simp [Forward.sites,he]
  | succ k ih =>
    let u := N v i
    let z := a.next v i
    have hi (j : Fin (d-1)) : edgeMass (a.branch hl s k u (z j)) (t u)
        (a.observed t k u (z j)) = compatible (t u) (t (N u (z j))) *
          ∏ x ∈ a.sites k u (z j), factor N l t x := by
      apply ih
      intro x hx
      apply ht
      rw [Forward.front]
      exact mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
    rw [edge_weight]
    change compatible (t v) (t u) * attach l (fun j => a.branch hl s k u (z j))
      (t u,fun j => a.observed t k u (z j)) = _
    rw [attach_edge]
    simp_rw [hi]
    rw [prod_mul_distrib,Forward.sites,prod_insert (h.child v i k).1,
      prod_biUnion (h.child v i k).2]
    have he : compatible (t v) (t u) * ((if t u then l else 1) *
        (∏ j, compatible (t u) (t (N u (z j))))) = compatible (t v) (t u)*factor N l t u := by
      unfold factor
      have hh : compatible (t v) (t u) * (∏ j, compatible (t u) (t (N u (z j)))) =
          compatible (t v) (t u) * (∏ j, compatible (t u) (t (N u j))) := a.compat t v i
      rw [mul_left_comm,hh,mul_left_comm]
    rw [← mul_assoc (if t u then l else 1),← mul_assoc,he,mul_assoc]

theorem TreeShape.attach_weight (h : TreeShape a) (hl : 0 ≤ l) (v : V) (k : ℕ) (s t : V → Bool)
    (ht : ∀ x ∉ radius N (k+2) v, s x = t x) :
    attach l (childBranch l hl (a.ball hl v k s)) (a.obs v k t) =
      legalWeight N l (radius N (k+2) v) t := by
  have hi (i : Fin d) := h.edge hl s t (k+2) v i
    (fun x hx => ht x (disjoint_left.mp (h.rim v (k+2) i) hx))
  change attach l (fun i => a.branch hl s (k+2) v i)
    (t v,fun i => a.observed t (k+2) v i) = _
  rw [attach_edge]
  simp_rw [hi]
  rw [prod_mul_distrib,legal_factor,h.ball,prod_insert (h.root v _).1,
    prod_biUnion (h.root v _).2,← mul_assoc]
  rfl

theorem TreeShape.weight (h : TreeShape a) (hl : 0 ≤ l) (v : V) (k : ℕ) (s : V → Bool)
    (x : ↑(radius N (k+2) v) → Bool) :
    attach l (childBranch l hl (a.ball hl v k s)) (h.encode v k x) =
      legalWeight N l (radius N (k+2) v) (plug _ s x) := by
  have he : readSpin (radius N (k+2) v) (plug _ s x) = x := by
    funext i
    simp [readSpin,plug,i.property]
  have hu := h.encode_read v k (plug _ s x)
  rw [he] at hu
  rw [hu]
  exact h.attach_weight hl v k s _ (fun i hi => by simp [plug,hi])

theorem TreeShape.law (h : TreeShape a) (hl : 0 ≤ l) (v : V) (k : ℕ) (s : V → Bool)
    (x : ↑(radius N (k+2) v) → Bool) :
    ballLaw l hl (a.ball hl v k s) (h.encode v k x) =
      spec N l (radius N (k+2) v) s x := by
  unfold ballLaw attachZ spec
  rw [← Equiv.sum_comp (h.encode v k)]
  simp_rw [h.weight hl]

end
end Transition.Band
#print axioms Transition.Band.TreeShape.law
