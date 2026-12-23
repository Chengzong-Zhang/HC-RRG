import P8Hardcore.Pairing

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*}

abbrev WithoutPair (a b : A) := {x : A // x ≠ a ∧ x ≠ b}

private theorem partner_b {a b : A} (p : PairingWith a b) : p.val.val b = a := by
  exact (congrArg p.val.val p.property).symm.trans (p.val.property.1 a)

private def restrictPair (a b : A) (p : PairingWith a b) : Pairing (WithoutPair a b) := by
  let f (x : WithoutPair a b) : WithoutPair a b := ⟨p.val.val x.val, by
    constructor
    · intro h
      have h' := congrArg p.val.val h
      rw [p.val.property.1 _, p.property] at h'
      exact x.property.2 h'
    · intro h
      have h' := congrArg p.val.val h
      rw [p.val.property.1 _, partner_b p] at h'
      exact x.property.1 h'⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (p.val.property.1 x.val)
  exact ⟨hf.toPerm f, hf, fun x hx => p.val.property.2 x.val (congrArg Subtype.val hx)⟩

private def extendPartner (a b : A) (q : Pairing (WithoutPair a b)) (x : A) : A :=
  if ha : x = a then b else if hb : x = b then a else (q.val ⟨x, ha, hb⟩).val

private theorem extendPartner_off (a b : A) (q : Pairing (WithoutPair a b)) (x : WithoutPair a b) :
    extendPartner a b q x.val = (q.val x).val := by
  simp only [extendPartner, dif_neg x.property.1, dif_neg x.property.2]

private def extendPair (a b : A) (hab : a ≠ b) (q : Pairing (WithoutPair a b)) :
    PairingWith a b := by
  let f := extendPartner a b q
  have ha : f a = b := by simp [f, extendPartner]
  have hb : f b = a := by simp [f, extendPartner, hab.symm]
  have hf : Function.Involutive f := by
    intro x
    by_cases hxa : x = a
    · rw [hxa, ha, hb]
    by_cases hxb : x = b
    · rw [hxb, hb, ha]
    let y : WithoutPair a b := ⟨x, hxa, hxb⟩
    change f (f y.val) = y.val
    rw [show f y.val = (q.val y).val from extendPartner_off a b q y,
      show f (q.val y).val = (q.val (q.val y)).val from extendPartner_off a b q _,
      q.property.1 y]
  refine ⟨⟨hf.toPerm f, hf, fun x hx => ?_⟩, ha⟩
  change f x = x at hx
  by_cases hxa : x = a
  · exact hab.symm (by simpa only [hxa, ha] using hx)
  by_cases hxb : x = b
  · exact hab (by simpa only [hxb, hb] using hx)
  let y : WithoutPair a b := ⟨x, hxa, hxb⟩
  change f y.val = y.val at hx
  rw [show f y.val = (q.val y).val from extendPartner_off a b q y] at hx
  exact q.property.2 y (Subtype.ext hx)

/-- Deleting the two endpoints of a prescribed pair leaves a uniform
pairing of the remaining labels. -/
def deletePairEquiv (a b : A) (hab : a ≠ b) :
    PairingWith a b ≃ Pairing (WithoutPair a b) where
  toFun := restrictPair a b
  invFun := extendPair a b hab
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change extendPartner a b (restrictPair a b p) x = p.val.val x
    by_cases ha : x = a
    · simp [ha, extendPartner, p.property]
    by_cases hb : x = b
    · simp [hb, extendPartner, hab.symm, partner_b p]
    exact extendPartner_off a b (restrictPair a b p) ⟨x, ha, hb⟩
  right_inv q := by
    apply Subtype.ext
    ext x
    exact extendPartner_off a b q x

theorem deletePairEquiv_apply (a b : A) (hab : a ≠ b) (p : PairingWith a b)
    (x : WithoutPair a b) :
    ((deletePairEquiv a b hab p).val x).val = p.val.val x.val := rfl

variable [Fintype A]

theorem card_withoutPair (a b : A) (hab : a ≠ b) :
    Fintype.card (WithoutPair a b) = Fintype.card A - 2 := by
  let p : A → Prop := fun x => x = a ∨ x = b
  have he : {x : A // ¬ p x} ≃ WithoutPair a b :=
    Equiv.subtypeEquivRight fun _ => not_or
  rw [← Fintype.card_congr he, Fintype.card_subtype_compl]
  have hp : Finset.univ.filter p = ({a, b} : Finset A) := by ext x; simp [p]
  rw [Fintype.card_subtype, hp, Finset.card_pair hab]

theorem card_pairing_delete_pair (a b : A) (hab : a ≠ b) :
    Fintype.card (Pairing A) =
      (Fintype.card A - 1) * Fintype.card (Pairing (WithoutPair a b)) := by
  rw [card_with_pair_mul a b hab, Fintype.card_congr (deletePairEquiv a b hab)]

private theorem natCard_with_pair_mul (a b : A) (hab : a ≠ b) :
    Nat.card (Pairing A) = (Nat.card A - 1) * Nat.card (PairingWith a b) := by
  simpa only [Nat.card_eq_fintype_card] using card_with_pair_mul a b hab

private theorem natCard_withoutPair (a b : A) (hab : a ≠ b) :
    Nat.card (WithoutPair a b) = Nat.card A - 2 := by
  simpa only [Nat.card_eq_fintype_card] using card_withoutPair a b hab

/-- Exact count for two prescribed disjoint pairs. -/
theorem card_two_pairs_mul (a b : A) (hab : a ≠ b)
    (c d : WithoutPair a b) (hcd : c ≠ d) :
    Nat.card (Pairing A) =
      (Nat.card A - 1) * (Nat.card A - 3) *
        Nat.card {p : PairingWith a b // p.val.val c.val = d.val} := by
  let e : {p : PairingWith a b // p.val.val c.val = d.val} ≃ PairingWith c d :=
    (deletePairEquiv a b hab).subtypeEquiv fun p => by
      constructor
      · intro h
        exact Subtype.ext ((deletePairEquiv_apply a b hab p c).trans h)
      · intro h
        exact (deletePairEquiv_apply a b hab p c).symm.trans (congrArg Subtype.val h)
  rw [natCard_with_pair_mul a b hab, Nat.card_congr (deletePairEquiv a b hab),
    natCard_with_pair_mul c d hcd, natCard_withoutPair a b hab, ← Nat.card_congr e,
    Nat.sub_sub, mul_assoc]

theorem nonempty_pairing_of_even_card (h : Even (Fintype.card A)) :
    Nonempty (Pairing A) := by
  obtain ⟨m, hm⟩ := h
  let e : A ≃ Sum (Fin m) (Fin m) :=
    Fintype.equivOfCardEq (by simpa using hm)
  let s : Equiv.Perm (Sum (Fin m) (Fin m)) := Equiv.sumComm _ _
  let f (x : A) := e.symm (s (e x))
  have hs : Function.Involutive s := by intro x; cases x <;> rfl
  have hf : Function.Involutive f := by
    intro x
    simp only [f, Equiv.apply_symm_apply, hs _, Equiv.symm_apply_apply]
  refine ⟨⟨hf.toPerm f, hf, fun x hx => ?_⟩⟩
  have he : s (e x) = e x := by
    have hh := congrArg e hx
    simpa only [Function.Involutive.coe_toPerm, f, Equiv.apply_symm_apply] using hh
  generalize e x = y at he
  cases y <;> cases he

/-- The probability of two fixed disjoint pairs in a uniform pairing.
The denominator is the product of the two successive partner counts. -/
theorem uniform_two_pairs_probability [Nonempty (Pairing A)]
    (a b : A) (hab : a ≠ b) (c d : WithoutPair a b) (hcd : c ≠ d) :
    (Nat.card {p : PairingWith a b // p.val.val c.val = d.val} : ℝ) /
        Nat.card (Pairing A) =
      (((Nat.card A : ℝ) - 1) * ((Nat.card A : ℝ) - 3))⁻¹ := by
  let C := Nat.card {p : PairingWith a b // p.val.val c.val = d.val}
  have he : Nat.card (Pairing A) = (Nat.card A - 1) * (Nat.card A - 3) * C :=
    card_two_pairs_mul a b hab c d hcd
  have hp : 0 < Nat.card (Pairing A) := Nat.card_pos
  have hC : C ≠ 0 := by
    intro hC
    rw [he, hC, mul_zero] at hp
    exact (Nat.lt_irrefl _) hp
  have hf : Nat.card A - 3 ≠ 0 := by
    intro hf
    rw [he, hf, mul_zero, zero_mul] at hp
    exact (Nat.lt_irrefl _) hp
  have h₁ : 1 ≤ Nat.card A := by omega
  have h₃ : 3 ≤ Nat.card A := by omega
  change (C : ℝ) / Nat.card (Pairing A) = _
  rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_sub h₃, Nat.cast_one]
  norm_num only [Nat.cast_ofNat]
  simpa only [one_mul, one_div] using
    (mul_div_mul_right (1 : ℝ)
      (((Nat.card A : ℝ) - 1) * ((Nat.card A : ℝ) - 3)) (Nat.cast_ne_zero.mpr hC))

universe v in
/-- The number of perfect pairings of an even number of labels is the
product of the successive odd partner counts. -/
theorem card_pairing_even (m : ℕ) :
    ∀ {A : Type v} [Fintype A], Fintype.card A = 2 * m →
      Nat.card (Pairing A) = ∏ i ∈ Finset.range m, (2 * i + 1) := by
  induction m with
  | zero =>
    intro A _ hA
    have hempty : IsEmpty A := Fintype.card_eq_zero_iff.mp (by simpa using hA)
    letI : Unique (Pairing A) :=
      { default := ⟨Equiv.refl _, fun x => (hempty.false x).elim, fun x => (hempty.false x).elim⟩
        uniq := fun p => Subtype.ext (Equiv.ext fun x => (hempty.false x).elim) }
    simp
  | succ m ih =>
    intro A _ hA
    have hlarge : 1 < Fintype.card A := by omega
    haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hlarge
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    have hrest : Fintype.card (WithoutPair a b) = 2 * m := by
      rw [card_withoutPair a b hab]
      omega
    have hcard : Nat.card A - 1 = 2 * m + 1 := by
      rw [Nat.card_eq_fintype_card]
      omega
    rw [natCard_with_pair_mul a b hab, Nat.card_congr (deletePairEquiv a b hab),
      ih hrest, hcard, Finset.prod_range_succ, mul_comm]

end
end P8Hardcore.Pairing
