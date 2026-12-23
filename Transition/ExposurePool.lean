import Transition.ResidualSampling

namespace Transition
noncomputable section
open Classical
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

abbrev RemainingStub := {x : Stub n d // x ∉ exposedStubs S B σ p}

def remainingSource : Set (RemainingStub S B σ p) := {x | x.val.1 ∈ S}

def remainingPool : Set (RemainingStub S B σ p) := {x | x.val.1 ∉ S ∧ x.val.1 ∉ B}

theorem remaining_source_pool_disjoint : Disjoint (remainingSource S B σ p) (remainingPool S B σ p) := by
  apply Set.disjoint_left.mpr
  exact fun x hx h => h.1 hx

theorem residual_pool_iff (r : PairingOn (RemainingStub S B σ p)) :
    (residualAdmissible S B σ p r ∧
      ∀ x ∈ remainingSource S B σ p, r.val x ∉ remainingSource S B σ p) ↔
    ∀ x ∈ remainingSource S B σ p, r.val x ∈ remainingPool S B σ p := by
  constructor
  · rintro ⟨hr,hs⟩ x hx
    refine ⟨hs x hx, fun hB => hr x (Or.inl ⟨hB,Or.inr hx⟩)⟩
  · intro hmatch
    refine ⟨?_,fun x hx => (hmatch x hx).1⟩
    cases σ
    · intro x hx
      rcases hx with hdir | hdir
      · rcases hdir.2 with h' | h'
        · cases h'
        · exact (hmatch x h').2 hdir.1
      · rcases hdir.2 with h' | h'
        · cases h'
        · have hpool := hmatch (r.val x) h'
          rw [r.property.1] at hpool
          exact hpool.2 hdir.1
    · exact residual_all_admissible S B p r

def admissiblePartnerMap (r : PairingOn (RemainingStub S B σ p))
    (h : ∀ x ∈ remainingSource S B σ p, r.val x ∈ remainingPool S B σ p) :
    remainingSource S B σ p ↪ remainingPool S B σ p where
  toFun x := ⟨r.val x.val,h x.val x.property⟩
  inj' x y he := Subtype.ext (r.property.1.injective (congrArg Subtype.val he))

end
end Transition
