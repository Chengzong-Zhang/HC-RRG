import Transition.ExposurePairing
import Mathlib.Logic.Equiv.Fintype

namespace Transition
noncomputable section
open Classical

def PairingOn.transport {A : Type*} (e : Equiv.Perm A) (p : PairingOn A) : PairingOn A :=
  ⟨fun x => e (p.val (e.symm x)), fun x => by
    dsimp only
    rw [Equiv.symm_apply_apply,p.property.1,Equiv.apply_symm_apply],
    fun x h => p.property.2 (e.symm x) (e.injective (h.trans (e.apply_symm_apply x).symm))⟩

theorem PairingOn.transport_inv {A : Type*} (e : Equiv.Perm A) (p : PairingOn A) :
    PairingOn.transport e.symm (PairingOn.transport e p) = p := by
  apply Subtype.ext
  funext x
  simp [PairingOn.transport]

variable {A : Type*} [Fintype A] (U C : Set A)

def MatchesInjection (e : U ↪ C) (p : PairingOn A) : Prop :=
  ∀ u : U, p.val u = (e u).val

theorem range_transitive (f g : U ↪ C) :
    ∃ e : Equiv.Perm C, ∀ u : U, e (f u) = g u := by
  let e := f.toEquivRange.symm.trans g.toEquivRange
  refine ⟨e.extendSubtype,fun u => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f u) ⟨u,rfl⟩]
  change (g.toEquivRange (f.toEquivRange.symm ⟨f u,⟨u,rfl⟩⟩)).val = g u
  rw [show f.toEquivRange.symm ⟨f u,⟨u,rfl⟩⟩ = u from f.toEquivRange.symm_apply_apply u]
  rfl

def poolPerm (e : Equiv.Perm C) : Equiv.Perm A := e.extendDomain (Equiv.refl C)

theorem poolPerm_inside (e : Equiv.Perm C) (x : C) :
    poolPerm C e x = (e x).val :=
  Equiv.Perm.extendDomain_apply_image e (Equiv.refl C) x

theorem poolPerm_outside (e : Equiv.Perm C) {x : A} (hx : x ∉ C) :
    poolPerm C e x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype e _ hx

theorem poolPerm_inv (e : Equiv.Perm C) : (poolPerm C e).symm = poolPerm C e.symm :=
  Equiv.Perm.extendDomain_symm e (Equiv.refl C)

theorem transport_matches (hUC : Disjoint U C) (f g : U ↪ C) (e : Equiv.Perm C)
    (h : ∀ u : U, e (f u) = g u) {p : PairingOn A}
    (hp : MatchesInjection U C f p) :
    MatchesInjection U C g (PairingOn.transport (poolPerm C e) p) := by
  intro u
  have hu : u.val ∉ C := fun hc => Set.disjoint_left.mp hUC u.property hc
  change poolPerm C e (p.val ((poolPerm C e).symm u)) = _
  rw [poolPerm_inv, poolPerm_outside C _ hu, hp u, poolPerm_inside, h]

theorem injection_fibers_equinumerous (hUC : Disjoint U C) (f g : U ↪ C) :
    Fintype.card {p : PairingOn A // MatchesInjection U C f p} =
      Fintype.card {p : PairingOn A // MatchesInjection U C g p} := by
  obtain ⟨e,he⟩ := range_transitive U C f g
  have he' (u : U) : e.symm (g u) = f u := by rw [← he,Equiv.symm_apply_apply]
  let E : {p : PairingOn A // MatchesInjection U C f p} ≃
      {p : PairingOn A // MatchesInjection U C g p} :=
    ⟨fun p => ⟨PairingOn.transport (poolPerm C e) p.val,
      transport_matches U C hUC f g e he p.property⟩,
     fun p => ⟨PairingOn.transport (poolPerm C e.symm) p.val,
      transport_matches U C hUC g f e.symm he' p.property⟩,
     fun p => Subtype.ext (by
       change PairingOn.transport (poolPerm C e.symm) (PairingOn.transport (poolPerm C e) p.val) = p.val
       rw [← poolPerm_inv,PairingOn.transport_inv]),
     fun p => Subtype.ext (by
       change PairingOn.transport (poolPerm C e) (PairingOn.transport (poolPerm C e.symm) p.val) = p.val
       rw [← poolPerm_inv]
       exact PairingOn.transport_inv (poolPerm C e).symm p.val)⟩
  exact Fintype.card_congr E

end
end Transition
