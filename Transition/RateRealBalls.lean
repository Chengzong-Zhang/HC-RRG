import Transition.RateForward
import Transition.RateSupport
import Transition.RateBalls

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {l : ℝ} {hl : 0 ≤ l}

def Forward.ball (a : Forward N) (hl : 0 ≤ l) (v : V) (k : ℕ) (s : V → Bool) :
    Ball d (depthType d k) := fun i j t =>
  a.branch hl s k (N (N v i) (a.next v i j)) (a.next (N v i) (a.next v i j) t)

def Forward.obs (a : Forward N) (v : V) (k : ℕ) (s : V → Bool) :
    BallState d (depthType d k) :=
  (s v,fun i => (s (N v i),fun j => (s (N (N v i) (a.next v i j)),
    fun t => a.observed s k (N (N v i) (a.next v i j)) (a.next (N v i) (a.next v i j) t))))

theorem Forward.root (a : Forward N) (hl : 0 ≤ l) (v : V) (k : ℕ) (s : V → Bool) :
    coord (ballStar l hl (a.ball hl v k s)) none = rootMsg N s l (k+2) v := by
  change (joinBranch l hl (fun i => a.branch hl s (k+2) v i)).p = _
  rw [attach_root]
  simp_rw [a.branch_p]
  rfl

def outside (S : Finset V) : MeasurableSpace (V → Bool) :=
  ⨆ i, ⨆ _ : i ∉ S, MeasurableSpace.comap (fun s : V → Bool => s i) inferInstance

theorem outside_sub (S : Finset V) : outside S ≤ (inferInstance : MeasurableSpace (V → Bool)) := by
  exact iSup_le (fun i => iSup_le (fun _ => (measurable_pi_apply i).comap_le))

theorem outside_anti {S T : Finset V} (h : S ⊆ T) : outside T ≤ outside S := by
  exact iSup_le (fun i => iSup_le (fun hi => le_iSup_of_le i
    (le_iSup_of_le (fun hs => hi (h hs)) le_rfl)))

theorem radius_inc (N : V → Fin d → V) (k : ℕ) (v : V) :
    radius N k v ⊆ radius N (k+1) v := by
  induction k generalizing v with
  | zero => simp [radius]
  | succ k ih =>
    intro x hx
    rw [radius] at hx
    rcases mem_insert.mp hx with h|h
    · rw [radius,h]; exact mem_insert_self _ _
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact in_radius N (k+1) v j (ih _ hj)

def site (N : V → Fin d → V) (v : V) : Option (Fin d) → V
  | none => v
  | some i => N v i

def center (N : V → Fin d → V) (v : V) (k : ℕ) (i : Option (Fin d)) :=
  if k%2 = 0 then site N v i else v

theorem Forward.nested (a : Forward N) (v : V) (k : ℕ) (i : Option (Fin d)) :
    radius N (k+2) (center N v k i) ⊆ radius N (k+1+2) (center N v (k+1) i) := by
  cases i with
  | none => simpa only [center,site,ite_self] using radius_inc N (k+2) v
  | some i =>
    by_cases hk : k%2 = 0
    · simp only [center,hk,if_true,if_neg (show (k+1)%2 ≠ 0 by omega),site]
      exact in_radius N (k+2) v i
    · simp only [center,if_neg hk,if_pos (show (k+1)%2 = 0 by omega),site]
      obtain ⟨j,hj⟩ := a.rev v i
      have hh := in_radius N (k+2) (N v i) j
      rw [hj] at hh
      exact hh

/-- Gibbs specification on all balls of radius at least two. The states
are recursively encoded by Boolean spins, with a frozen exterior layer. -/
def GibbsBalls (a : Forward N) (ν : Measure (V → Bool)) (l : ℝ) (hl : 0 ≤ l) :=
  ∀ v k, BallDLR ν (outside (radius N (k+2) v)) l hl (a.ball hl v k) (a.obs v k)

variable {a : Forward N} {ν : Measure (V → Bool)}

def GibbsBalls.balls (h : GibbsBalls a ν l hl) (v : V) : Balls ν d l hl where
  A := depthType d
  fin := depthFinite d
  spin := fun i s => if s (site N v i) then 1 else 0
  exterior := fun i k => outside (radius N (k+2) (center N v k i))
  sub := fun _ _ => outside_sub _
  nested := fun i k => outside_anti (a.nested v k i)
  branches := fun k i => a.ball hl (center N v k i) k
  obs := fun k i => a.obs (center N v k i) k
  common := by
    intro k i
    simp only [center,if_neg (show (2*k+1)%2 ≠ 0 by omega)]
  reads := by
    intro k i s
    by_cases hk : k%2 = 0
    · simp only [center,readAt,hk,if_true,ballBit,Forward.obs]
    · cases i <;> simp only [center,readAt,if_neg hk,ballBit,Forward.obs,site]
  dlr := fun k i => h _ _

set_option maxHeartbeats 1200000 in
theorem GibbsBalls.field (h : GibbsBalls a ν l hl) (v : V) (k : ℕ) (s : V → Bool) :
    (h.balls v).field (2*k) s = msgStar N v s l (2*k+2) := by
  have he (i : Option (Fin d)) : (h.balls v).eval (2*k) i s =
      rootMsg N s l (2*k+2) (site N v i) := by
    change coord (ballStar l hl (a.ball hl (center N v (2*k) i) (2*k) s)) (readAt (2*k) i) = _
    rw [show readAt (2*k) i = none from if_pos (by omega),
      show center N v (2*k) i = site N v i from if_pos (by omega)]
    exact a.root hl (site N v i) (2*k) s
  exact Prod.ext (he none) (funext fun j => he (some j))

end
end Transition.Band
#print axioms Transition.Band.GibbsBalls.field
