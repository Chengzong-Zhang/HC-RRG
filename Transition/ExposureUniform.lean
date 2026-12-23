import Transition.ExposurePool
import Transition.InjectionLaw

namespace Transition
noncomputable section
open Classical
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool)

def noInternalPairs (p : Pairing n d) : Prop :=
  ∀ x : Stub n d, x.1 ∈ S → (p.val x).1 ∉ S

abbrev ExposureAndIndependent (p : Pairing n d) :=
  {q : Pairing n d // observe S B σ q = observe S B σ p ∧ noInternalPairs S q}

def exposurePairingsInto (p : Pairing n d) (hp : noInternalPairs S p) :
    ExposureAndIndependent S B σ p ≃
      PairingsInto (remainingSource S B σ p) (remainingPool S B σ p) := by
  let e := exposureFiberEquiv S B σ p
  let H (q : {q : Pairing n d // observe S B σ q = observe S B σ p}) :=
    noInternalPairs S q.val
  let e₀ : ExposureAndIndependent S B σ p ≃ {q // H q} :=
    ⟨fun q => ⟨⟨q.val,q.property.1⟩,q.property.2⟩,
     fun q => ⟨q.val.val,q.val.property,q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e₁ := e.subtypeEquiv (p:=H) (q:=fun r =>
    ∀ x ∈ remainingSource S B σ p, r.val.val x ∉ remainingSource S B σ p) (by
    intro q
    constructor
    · intro h x hx
      exact h x.val hx
    · intro h x hx
      by_cases hx' : x ∈ exposedStubs S B σ p
      · exact (exposure_agrees S B σ q.property x hx') ▸ hp x hx
      · exact h ⟨x,hx'⟩ hx)
  let e₂ : {r : {r : PairingOn (RemainingStub S B σ p) // residualAdmissible S B σ p r} //
    ∀ x ∈ remainingSource S B σ p, r.val.val x ∉ remainingSource S B σ p} ≃
      PairingsInto (remainingSource S B σ p) (remainingPool S B σ p) :=
    ⟨fun r => ⟨r.val.val,(residual_pool_iff S B σ p r.val.val).mp
      ⟨r.val.property,r.property⟩⟩,
      fun r => ⟨⟨r.val,((residual_pool_iff S B σ p r.val).mpr r.property).1⟩,
        ((residual_pool_iff S B σ p r.val).mpr r.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact e₀.trans (e₁.trans e₂)

def exposurePartnerMap (p : Pairing n d) (hp : noInternalPairs S p)
    (q : ExposureAndIndependent S B σ p) :
    remainingSource S B σ p ↪ remainingPool S B σ p :=
  injectionOfPairing _ _ (exposurePairingsInto S B σ p hp q)

set_option maxHeartbeats 1200000 in
theorem exposure_uniform_partners (p : Pairing n d) (hp : noInternalPairs S p)
    (F : (remainingSource S B σ p ↪ remainingPool S B σ p) → ℝ) :
    (∑ q : ExposureAndIndependent S B σ p, F (exposurePartnerMap S B σ p hp q)) /
      Fintype.card (ExposureAndIndependent S B σ p) =
      (∑ g, F g) / Fintype.card (remainingSource S B σ p ↪ remainingPool S B σ p) := by
  let e := exposurePairingsInto S B σ p hp
  letI : Nonempty (ExposureAndIndependent S B σ p) := ⟨⟨p,rfl,hp⟩⟩
  exact uniform_partner_injection_of_equiv (A:=RemainingStub S B σ p) _ _ e
    (remaining_source_pool_disjoint S B σ p) F

end
end Transition
