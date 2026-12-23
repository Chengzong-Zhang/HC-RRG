import Transition.ColorLaw

namespace Transition
noncomputable section
open Classical Finset
variable {A C K : Type*} [Fintype A] [Fintype C] [Fintype K]

/-- Push forward the product law on stub labels to the product law on
consecutive pairs. No independence is asserted after fixing the counts. -/
theorem independent_pair_mass (u : C → ℝ) (ok : C → C → Prop) :
    (∑ g : K × Bool → C, if ∀ k, ok (g (k,false)) (g (k,true)) then
        colorWeight u g else 0) =
      (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^Fintype.card K := by
  let e : (K × Bool → C) ≃ (K → C × C) :=
    ⟨fun g k => (g (k,false),g (k,true)),
     fun h p => if p.2 then (h p.1).2 else (h p.1).1,
     fun g => funext fun ⟨k,b⟩ => by cases b <;> rfl,
     fun h => funext fun k => Prod.ext rfl rfl⟩
  let w (c : C × C) := if ok c.1 c.2 then u c.1 * u c.2 else 0
  rw [Fintype.sum_equiv e _ (fun g => ∏ k, w (g k)) ?_,
    ← Fintype.prod_sum,prod_const,card_univ]
  intro g
  change (if ∀ k, ok (g (k,false)) (g (k,true)) then colorWeight u g else 0) =
    ∏ k, w (e g k)
  by_cases h : ∀ k, ok (g (k,false)) (g (k,true))
  · rw [if_pos h, colorWeight, Fintype.prod_prod_type]
    exact prod_congr rfl fun k _ => by
      simp [w,e,h k,Fintype.prod_bool,mul_comm]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hk⟩ := h
    exact (prod_eq_zero (mem_univ k) (if_neg hk)).symm

def averageColorAccept (f : A → C) (ok : C → C → Prop) : ℝ :=
  (∑ p : P8Hardcore.Pairing A, if ∀ x, ok (f x) (f (p.val x)) then
    (1:ℝ) else 0) / Fintype.card (P8Hardcore.Pairing A)

theorem averageColorAccept_transport (f : A → C) (ok : C → C → Prop) (e : K ≃ A) :
    averageColorAccept (f ∘ e) ok = averageColorAccept f ok := by
  unfold averageColorAccept
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv (pairingTransport e)
    intro p
    have hp : (∀ x, ok (f (e x)) (f (e (p.val x)))) ↔
        ∀ x, ok (f x) (f (e (p.val (e.symm x)))) := by
      constructor
      · intro h x
        simpa only [Equiv.apply_symm_apply] using h (e.symm x)
      · intro h x
        simpa only [Equiv.symm_apply_apply] using h (e x)
    exact if_congr hp rfl rfl
  · exact congrArg (fun m : ℕ => (m:ℝ)) (Fintype.card_congr (pairingTransport e))

def acceptPairs (ok : C → C → Prop) (g : K × Bool → C) :=
  ∀ k, ok (g (k,false)) (g (k,true))

theorem averageColorAccept_flip (f : K × Bool → C) (ok : C → C → Prop)
    (hsym : ∀ a b, ok a b ↔ ok b a) :
    averageColorAccept f ok =
      (∑ e : Equiv.Perm (K × Bool), if acceptPairs ok (f ∘ e) then (1:ℝ) else 0) /
        Fintype.card (Equiv.Perm (K × Bool)) := by
  let F (p : P8Hardcore.Pairing (K × Bool)) :=
    if ∀ x, ok (f x) (f (p.val x)) then (1:ℝ) else 0
  have he (e : Equiv.Perm (K × Bool)) :
      (∀ x, ok (f x) (f ((P8Hardcore.Pairing.relabel e (flipPairing K)).val x))) ↔
        acceptPairs ok (f ∘ e) := by
    constructor
    · intro h k
      have hk := h (e (k,false))
      rw [P8Hardcore.Pairing.relabel_apply, Equiv.symm_apply_apply] at hk
      exact hk
    · intro h x
      obtain ⟨⟨k,b⟩, rfl⟩ := e.surjective x
      rw [P8Hardcore.Pairing.relabel_apply, Equiv.symm_apply_apply]
      cases b
      · exact h k
      · exact (hsym _ _).mp (h k)
  unfold averageColorAccept
  refine (uniform_relabel (flipPairing K) F).symm.trans ?_
  apply congrArg₂ (· / ·)
  · exact sum_congr (congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => @univ _ I)
      (Subsingleton.elim _ _)) (fun e _ => if_congr (he e) rfl rfl)
  · exact congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => (@Fintype.card _ I:ℝ))
      (Subsingleton.elim _ _)

set_option maxHeartbeats 1500000 in
theorem pairing_color_bound (f : K × Bool → C) (ok : C → C → Prop)
    (hsym : ∀ a b, ok a b ↔ ok b a) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card (K × Bool)
    averageColorAccept f ok ≤
      ((Fintype.card (K × Bool) : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^Fintype.card K := by
  dsimp only
  rw [averageColorAccept_flip f ok hsym]
  have ht := probability_relabel_color_bound f (acceptPairs ok)
  dsimp only at ht
  refine (le_of_eq ?_).trans (ht.trans_eq ?_)
  · apply congrArg₂ (· / ·)
    · exact sum_congr (congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => @univ _ I)
        (Subsingleton.elim _ _)) (fun _ _ => rfl)
    · exact congrArg (fun I : Fintype (Equiv.Perm (K × Bool)) => (@Fintype.card _ I:ℝ))
        (Subsingleton.elim _ _)
  · let u (c : C) := (colorCount f c:ℝ)/Fintype.card (K × Bool)
    apply congrArg (((Fintype.card (K × Bool):ℝ)+1)^Fintype.card C * ·)
    refine Eq.trans ?_ (independent_pair_mass (K:=K) u ok)
    exact sum_congr (congrArg (fun I : Fintype (K × Bool → C) => @univ _ I)
      (Subsingleton.elim _ _)) (fun _ _ => if_congr Iff.rfl rfl rfl)

set_option maxHeartbeats 3000000 in
theorem pairing_color_bound_even (f : A → C) (ok : C → C → Prop)
    (hsym : ∀ a b, ok a b ↔ ok b a) (he : Even (Fintype.card A)) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A
    (∑ p : P8Hardcore.Pairing A, if ∀ x, ok (f x) (f (p.val x)) then
        (1:ℝ) else 0) / Fintype.card (P8Hardcore.Pairing A) ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^(Fintype.card A / 2) := by
  dsimp only
  let J := Fin (Fintype.card A / 2)
  have hc : Fintype.card (J × Bool) = Fintype.card A := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    obtain ⟨m,hm⟩ := he
    omega
  let e : J × Bool ≃ A := Fintype.equivOfCardEq hc
  have hcount : colorCount (f ∘ e) = colorCount f := by
    funext c
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have hb := pairing_color_bound (f ∘ e) ok hsym
  dsimp only at hb
  have hcard : Fintype.card J = Fintype.card A / 2 := Fintype.card_fin _
  rw [averageColorAccept_transport f ok e,hc,hcount,hcard] at hb
  exact hb

end
end Transition
