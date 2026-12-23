import Transition.Inputs
import P8Hardcore.PairingRepairCount

namespace Transition
noncomputable section
open Classical Filter

def pairingEquiv (n d : ℕ) : Pairing n d ≃ P8Hardcore.Pairing (Stub n d) where
  toFun p := ⟨p.property.1.toPerm p.val, p.property.1, p.property.2⟩
  invFun p := ⟨p.val, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Equiv.ext fun _ => rfl)

@[simp] theorem pairingEquiv_apply {n d : ℕ} (p : Pairing n d) (x : Stub n d) :
    (pairingEquiv n d p).val x = p.val x := rfl

theorem partner_bijective {n d : ℕ} (p : Pairing n d) :
    Function.Bijective p.val :=
  (pairingEquiv n d p).val.bijective

theorem pairing_card (n d : ℕ) :
    Fintype.card (Pairing n d) = Fintype.card (P8Hardcore.Pairing (Stub n d)) :=
  Fintype.card_congr (pairingEquiv n d)

theorem simple_iff_realizes {n d : ℕ} (p : Pairing n d) :
    simple n d p ↔
      ∃ G : P8Hardcore.RegularGraph d n, P8Hardcore.Realizes G.val (pairingEquiv n d p) := by
  rw [P8Hardcore.exists_realization_iff_simple]
  exact ⟨fun h => ⟨fun v i => h.1 (v,i), h.2⟩,
    fun h => ⟨fun x => h.1 x.1 x.2, h.2⟩⟩

abbrev SimpleFunctionPairing (n d : ℕ) := {p : Pairing n d // simple n d p}

def simplePairingEquiv (n d : ℕ) :
    SimpleFunctionPairing n d ≃ P8Hardcore.SimplePairing n d where
  toFun p := ⟨pairingEquiv n d p.val, (simple_iff_realizes p.val).mp p.property⟩
  invFun p := ⟨(pairingEquiv n d).symm p.val,
    (simple_iff_realizes ((pairingEquiv n d).symm p.val)).mpr
      (by simpa only [Equiv.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext ((pairingEquiv n d).symm_apply_apply p.val)
  right_inv p := Subtype.ext ((pairingEquiv n d).apply_symm_apply p.val)

theorem simple_pairing_card (n d : ℕ) :
    (Finset.univ.filter (simple n d)).card = Fintype.card (P8Hardcore.SimplePairing n d) := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (simplePairingEquiv n d)

def functionSimplicityProbability (n d : ℕ) : ℝ :=
  ((Finset.univ.filter (simple n d)).card:ℝ) / Fintype.card (Pairing n d)

theorem function_simplicity_eq (n d : ℕ) :
    functionSimplicityProbability n d = P8Hardcore.simplicityProbability d n := by
  rw [functionSimplicityProbability, P8Hardcore.simplicityProbability, simple_pairing_card, pairing_card]

theorem degree_zero_simple (n : ℕ) : functionSimplicityProbability n 0 = 1 := by
  have hStub (x : Stub n 0) : False := Fin.elim0 x.2
  let p : Pairing n 0 := ⟨id, fun x => (hStub x).elim, fun x => (hStub x).elim⟩
  have hs (q : Pairing n 0) : simple n 0 q :=
    ⟨fun x => (hStub x).elim, fun _ a => Fin.elim0 a⟩
  have hSub : Subsingleton (Pairing n 0) :=
    ⟨fun p q => Subtype.ext (funext fun x => (hStub x).elim)⟩
  letI : Unique (Pairing n 0) := ⟨⟨p⟩, fun q => hSub.elim q p⟩
  have he : Finset.univ.filter (simple n 0) = (Finset.univ : Finset (Pairing n 0)) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,hs,true_and]
  rw [functionSimplicityProbability,he,Finset.card_univ]
  simp

theorem simplicityInput_proved : SimplicityInput := by
  intro d
  by_cases h : d = 0
  · subst d
    refine ⟨1,zero_lt_one,Eventually.of_forall (fun n _ => ?_)⟩
    exact (degree_zero_simple n).symm.le
  · obtain ⟨c,hc,N,hN⟩ := P8Hardcore.pairing_simplicity_lower_proved d (Nat.pos_of_ne_zero h)
    refine ⟨c,hc,eventually_atTop.mpr ⟨max N (d+1),fun n hn he => ?_⟩⟩
    change c ≤ functionSimplicityProbability n d
    rw [function_simplicity_eq]
    exact hN n ((le_max_left _ _).trans hn) he ((le_max_right _ _).trans hn)

end
end Transition
