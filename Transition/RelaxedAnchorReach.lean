import Transition.RelaxedAnchorSecond
import Transition.PairingRelabel
namespace Transition.Relaxed
open Finset Equiv Equiv.Perm Real
noncomputable section
open Classical
variable {n d : ℕ} {E : Pairing n d → Prop}

def relabelFn (e : Perm (Stub n d)) (p : Pairing n d) : Pairing n d :=
  (pairingEquiv n d).symm (P8Hardcore.Pairing.relabel e (pairingEquiv n d p))

theorem relabelFn_mul (e f : Perm (Stub n d)) (p : Pairing n d) :
    relabelFn (e*f) p = relabelFn e (relabelFn f p) := by
  simp only [relabelFn,relabel_mul,Equiv.apply_symm_apply]

theorem relabelFn_one (p : Pairing n d) : relabelFn 1 p = p := by
  exact Subtype.ext (funext fun _ => rfl)

theorem relabelFn_swap (x y : Stub n d) (p : Pairing n d) :
    relabelFn (swap x y) (relabelFn (swap x y) p) = p := by
  rw [← relabelFn_mul,swap_mul_self,relabelFn_one]

inductive Reach (E : Pairing n d → Prop) : Pairing n d → ℕ → Prop
  | base (p) (hp : E p) : Reach E p 0
  | step (p k) (x y : Stub n d) (h : Reach E p k) : Reach E (relabelFn (swap x y) p) (k+1)

theorem reachable (hE : ∃ p, E p) (q : Pairing n d) : ∃ k, Reach E q k := by
  obtain ⟨p,hp⟩ := hE
  obtain ⟨e,he⟩ := relabel_transitive (pairingEquiv n d p) (pairingEquiv n d q)
  have h : relabelFn e p = q := by rw [relabelFn,he,Equiv.symm_apply_apply]
  rw [← h]
  clear he h
  induction e using Equiv.Perm.swap_induction_on with
  | one => rw [relabelFn_one]; exact ⟨0,.base p hp⟩
  | swap_mul e x y _ ih =>
    obtain ⟨k,hk⟩ := ih
    rw [relabelFn_mul]
    exact ⟨k+1,.step _ _ x y hk⟩

def switchDist (hE : ∃ p, E p) (q : Pairing n d) := Nat.find (reachable hE q)

theorem switchDist_reach (hE : ∃ p, E p) (q : Pairing n d) :
    Reach E q (switchDist hE q) := Nat.find_spec (reachable hE q)

theorem switchDist_zero (hE : ∃ p, E p) (q : Pairing n d) (hq : E q) :
    switchDist hE q = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (reachable hE q) (.base q hq))

theorem switchDist_le (hE : ∃ p, E p) (q : Pairing n d) (x y : Stub n d) :
    switchDist hE (relabelFn (swap x y) q) ≤ switchDist hE q + 1 :=
  Nat.find_min' (reachable hE _) (.step _ _ x y (switchDist_reach hE q))

theorem switchDist_lip (hE : ∃ p, E p) (q : Pairing n d) (x y : Stub n d) :
    |(switchDist hE (relabelFn (swap x y) q):ℝ) - switchDist hE q| ≤ 1 := by
  have h := switchDist_le hE (relabelFn (swap x y) q) x y
  rw [relabelFn_swap] at h
  have h1 : (switchDist hE (relabelFn (swap x y) q):ℝ) ≤ switchDist hE q + 1 := by
    exact_mod_cast switchDist_le hE q x y
  have h2 : (switchDist hE q:ℝ) ≤ switchDist hE (relabelFn (swap x y) q) + 1 := by
    exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith
end
end Transition.Relaxed
