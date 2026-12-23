import Transition.Observation
import Transition.PairingRestriction

namespace Transition
noncomputable section
open Classical
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool)

def recordedDirection (x y : Stub n d) : Prop :=
  y.1 ∈ B ∧ (σ = true ∨ x.1 ∈ S)

def recordedEither (x y : Stub n d) : Prop :=
  recordedDirection S B σ x y ∨ recordedDirection S B σ y x

def exposedStubs (p : Pairing n d) : Set (Stub n d) :=
  fun x => recordedEither S B σ x (p.val x)

theorem exposed_closed (p : Pairing n d) :
    ∀ x ∈ exposedStubs S B σ p, p.val x ∈ exposedStubs S B σ p := by
  intro x hx
  change recordedEither S B σ (p.val x) (p.val (p.val x))
  rw [p.property.1]
  exact hx.elim Or.inr Or.inl

def exposedPairing (p : Pairing n d) : PairingOn (exposedStubs S B σ p) :=
  PairingOn.restrict p _ (exposed_closed S B σ p)

theorem mem_observe_iff (p : Pairing n d) (x y : Stub n d) :
    (x,y) ∈ observe S B σ p ↔ recordedDirection S B σ x y ∧ p.val x = y := by
  simp only [observe, Finset.mem_filter, Finset.mem_univ, true_and, recordedDirection, and_assoc]

theorem exposure_agrees {p q : Pairing n d} (he : observe S B σ q = observe S B σ p) :
    PairingOn.fixed (exposedStubs S B σ p) (exposedPairing S B σ p) q := by
  intro x hx
  change q.val x = p.val x
  rcases hx with h | h
  · have hm := (mem_observe_iff S B σ p x (p.val x)).mpr ⟨h,rfl⟩
    rw [← he] at hm
    exact ((mem_observe_iff S B σ q _ _).mp hm).2
  · have hm := (mem_observe_iff S B σ p (p.val x) x).mpr ⟨h,p.property.1 x⟩
    rw [← he] at hm
    have hp := ((mem_observe_iff S B σ q _ _).mp hm).2
    exact (congrArg q.val hp).symm.trans (q.property.1 (p.val x))

def residualAdmissible (p : Pairing n d)
    (r : PairingOn {x : Stub n d // x ∉ exposedStubs S B σ p}) : Prop :=
  ∀ x, ¬ recordedEither S B σ x.val (r.val x).val

theorem exposure_no_new {p q : Pairing n d} (he : observe S B σ q = observe S B σ p) :
    ∀ x ∉ exposedStubs S B σ p, ¬ recordedEither S B σ x (q.val x) := by
  intro x hx h
  apply hx
  change recordedEither S B σ x (p.val x)
  rcases h with h | h
  · have hm := (mem_observe_iff S B σ q x (q.val x)).mpr ⟨h,rfl⟩
    rw [he] at hm
    have hp := ((mem_observe_iff S B σ p _ _).mp hm).2
    exact Or.inl (hp ▸ h)
  · have hm := (mem_observe_iff S B σ q (q.val x) x).mpr ⟨h,q.property.1 x⟩
    rw [he] at hm
    have hp := ((mem_observe_iff S B σ p _ _).mp hm).2
    have heq : p.val x = q.val x := (congrArg p.val hp).symm.trans (p.property.1 (q.val x))
    exact Or.inr (heq ▸ h)

theorem exposure_of_agrees {p q : Pairing n d}
    (h : PairingOn.fixed (exposedStubs S B σ p) (exposedPairing S B σ p) q)
    (ha : ∀ x ∉ exposedStubs S B σ p, ¬ recordedEither S B σ x (q.val x)) :
    observe S B σ q = observe S B σ p := by
  ext ⟨x,y⟩
  simp only [mem_observe_iff]
  refine and_congr_right fun hdir => ⟨?_,?_⟩
  · intro he
    by_cases hx : x ∈ exposedStubs S B σ p
    · exact (h x hx).symm.trans he
    · exact (ha x hx (Or.inl (he ▸ hdir))).elim
  · intro he
    have hx : x ∈ exposedStubs S B σ p := Or.inl (he ▸ hdir)
    exact (h x hx).trans he

def exposureFiberEquiv (p : Pairing n d) :
    {q : Pairing n d // observe S B σ q = observe S B σ p} ≃
      {r : PairingOn {x : Stub n d // x ∉ exposedStubs S B σ p} // residualAdmissible S B σ p r} := by
  let T := exposedStubs S B σ p
  let f := exposedPairing S B σ p
  let e := pairingComplementEquiv T f
  let H (q : {q : PairingOn (Stub n d) // PairingOn.fixed T f q}) :=
    observe S B σ q.val = observe S B σ p
  let e₁ : {q : Pairing n d // observe S B σ q = observe S B σ p} ≃ {q // H q} :=
    ⟨fun q => ⟨⟨q.val, exposure_agrees S B σ q.property⟩,q.property⟩,
      fun q => ⟨q.val.val,q.property⟩, fun _ => rfl, fun _ => rfl⟩
  refine e₁.trans (e.subtypeEquiv fun q => ?_)
  constructor
  · intro h x
    exact exposure_no_new S B σ h x x.property
  · intro h
    apply exposure_of_agrees S B σ q.property
    intro x hx
    exact h ⟨x,hx⟩

theorem residual_all_admissible (p : Pairing n d)
    (r : PairingOn {x : Stub n d // x ∉ exposedStubs S B true p}) : residualAdmissible S B true p r := by
  intro x h
  have hx : x.val.1 ∉ B := fun hB => x.property (Or.inr ⟨hB,Or.inl rfl⟩)
  have hy : (r.val x).val.1 ∉ B :=
    fun hB => (r.val x).property (Or.inr ⟨hB,Or.inl rfl⟩)
  exact h.elim (fun h => hy h.1) (fun h => hx h.1)

def fullExposureFiberEquiv (p : Pairing n d) :
    {q : Pairing n d // observe S B true q = observe S B true p} ≃
      PairingOn {x : Stub n d // x ∉ exposedStubs S B true p} :=
  (exposureFiberEquiv S B true p).trans
    ⟨Subtype.val, fun r => ⟨r,residual_all_admissible S B p r⟩,
      fun _ => rfl, fun _ => rfl⟩

end
end Transition
