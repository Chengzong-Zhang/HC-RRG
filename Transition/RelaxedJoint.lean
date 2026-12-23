import Transition.RelaxedKernel
import Transition.ExitJoint
import Transition.ExitBound
namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type*} [Fintype V] (G H : SimpleGraph V)

def paired (z : State G × State H) (i : V) (c : Bool) :=
  (put G z.1 i c, put H z.2 i c)

def sync (u : V → ℝ) := scan u (paired G H)

theorem coupling {u : V → ℝ} (hu : ∀ i, 0 < u i) :
    PathCoupling (bath G u) (bath H u) (sync G H u) := by
  refine ⟨scan_kernel hu _,fun n x y => ⟨?_,?_⟩⟩
  · exact marginal Prod.fst (scan_map u (paired G H) (put G) Prod.fst (fun _ _ _ => rfl))
      n (x,y)
  · exact marginal Prod.snd (scan_map u (paired G H) (put H) Prod.snd (fun _ _ _ => rfl))
      n (x,y)

variable (S : State G) (wide : Bool)

def Increasing (E : State (graph G S) → Prop) :=
  ∀ X Y : State (graph G S), above G S wide X.val Y.val → E Y → E X

theorem ordered_exit {u : V → ℝ} (hu : ∀ i, 0 < u i)
    {E C D : State (graph G S) → Prop} (he : Increasing G S wide E)
    (hd : Boundary (bath (graph G S) u) E D) (hc : ∀ y, C y → E y)
    (hm : 0 < mass (hardCore (graph G S) u) C) (n : ℕ) (X : State G)
    (hx : ∀ Y, C Y → above G S wide X.val Y.val) :
    leave (bath G u) (E ∘ embed G S) n X ≤
      n * mass (hardCore (graph G S) u) D / mass (hardCore (graph G S) u) C := by
  let R := fun z : State G × State (graph G S) => above G S wide z.1.val z.2.val
  have hp : IsProbability (hardCore (graph G S) u) :=
    ⟨fun x => (hardCore_pos _ _ hu x).le, hardCore_sum _ _ (fun i => (hu i).le)⟩
  refine le_trans ?_ (conditioned_union (scan_kernel hu _) hp (bath_stationary _ hu) hd hc hm n)
  refine compare_start (coupling G (graph G S) hu) R ?_ ?_ n X (given_law hp hm) ?_
  · exact scan_preserves u (paired G (graph G S)) R fun z i c h =>
      preserved G S wide z.1 z.2 h i c
  · exact fun z hz hy => he (embed G S z.1) z.2 hz hy
  · exact fun y hy => hx y (given_pos hy)

/-- Full exterior order from a larger start, with conditioning on the extra occupied sites. -/
theorem conditioned_exterior {u : V → ℝ} (hu : ∀ i, 0 < u i)
    {E D : State (graph G S) → Prop} (he : Increasing G S true E)
    (hd : Boundary (bath (graph G S) u) E D) (n : ℕ) (X : State G)
    (hs : S.val ⊆ X.val)
    (hm : 0 < mass (hardCore (graph G S) u) (fun Y => E Y ∧ X.val \ S.val ⊆ Y.val)) :
    leave (bath G u) (E ∘ embed G S) n X ≤
      n * mass (hardCore (graph G S) u) D /
        mass (hardCore (graph G S) u) (fun Y => E Y ∧ X.val \ S.val ⊆ Y.val) :=
  ordered_exit G S true hu he hd (fun _ h => h.1) hm n X fun _ h =>
    ⟨fun _ hi _ => hs hi, fun _ hi hx => h.2 (mem_sdiff.mpr ⟨hx,hi.1⟩)⟩
end
end Transition.Relaxed
