import P8Hardcore.PairingDeletion

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*}

/-- A full pairing agrees with the prescribed pairing of the labels in B. -/
abbrev Prescribed (B : A → Prop) (q : Pairing {x // B x}) :=
  {p : Pairing A // ∀ x : {x // B x}, p.val x.val = (q.val x).val}

private def prescribedOutside (B : A → Prop) (q : Pairing {x // B x})
    (p : Prescribed B q) : Pairing {x // ¬ B x} := by
  let f (x : {x // ¬ B x}) : {x // ¬ B x} := ⟨p.val.val x.val, by
    intro h
    let y : {x // B x} := ⟨p.val.val x.val, h⟩
    have he := p.property y
    change p.val.val (p.val.val x.val) = (q.val y).val at he
    rw [p.val.property.1 x.val] at he
    exact x.property (he ▸ (q.val y).property)⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (p.val.property.1 x.val)
  exact ⟨hf.toPerm f, hf, fun x hx => p.val.property.2 x.val (congrArg Subtype.val hx)⟩

private def prescribedPartner (B : A → Prop) (q : Pairing {x // B x})
    (r : Pairing {x // ¬ B x}) (x : A) : A :=
  if h : B x then (q.val ⟨x, h⟩).val else (r.val ⟨x, h⟩).val

private def prescribedJoin (B : A → Prop) (q : Pairing {x // B x})
    (r : Pairing {x // ¬ B x}) : Prescribed B q := by
  let f := prescribedPartner B q r
  have hq (x : {x // B x}) : f x.val = (q.val x).val :=
    dif_pos x.property
  have hr (x : {x // ¬ B x}) : f x.val = (r.val x).val :=
    dif_neg x.property
  have hf : Function.Involutive f := by
    intro x
    by_cases h : B x
    · let y : {x // B x} := ⟨x, h⟩
      change f (f y.val) = y.val
      rw [hq y, hq (q.val y), q.property.1 y]
    · let y : {x // ¬ B x} := ⟨x, h⟩
      change f (f y.val) = y.val
      rw [hr y, hr (r.val y), r.property.1 y]
  refine ⟨⟨hf.toPerm f, hf, fun x hx => ?_⟩, hq⟩
  change f x = x at hx
  by_cases h : B x
  · let y : {x // B x} := ⟨x, h⟩
    change f y.val = y.val at hx
    exact q.property.2 y (Subtype.ext ((hq y).symm.trans hx))
  · let y : {x // ¬ B x} := ⟨x, h⟩
    change f y.val = y.val at hx
    exact r.property.2 y (Subtype.ext ((hr y).symm.trans hx))

/-- Specifying any number of disjoint half-edge pairs leaves a free pairing
on the complementary labels. -/
def prescribedEquiv (B : A → Prop) (q : Pairing {x // B x}) :
    Prescribed B q ≃ Pairing {x // ¬ B x} where
  toFun := prescribedOutside B q
  invFun := prescribedJoin B q
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change prescribedPartner B q (prescribedOutside B q p) x = p.val.val x
    by_cases h : B x
    · exact (dif_pos h).trans (p.property ⟨x, h⟩).symm
    · exact dif_neg h
  right_inv r := by
    apply Subtype.ext
    ext x
    change prescribedPartner B q r x.val = (r.val x).val
    exact dif_neg x.property

variable [Fintype A]

/-- Exact count for simultaneous prescriptions of k pairs among 2m labels. -/
theorem card_prescribed (B : A → Prop) (q : Pairing {x // B x}) {m k : ℕ}
    (hA : Fintype.card A = 2 * m) (hB : Fintype.card {x // B x} = 2 * k) :
    Nat.card (Prescribed B q) = ∏ i ∈ Finset.range (m - k), (2 * i + 1) := by
  rw [Nat.card_congr (prescribedEquiv B q)]
  apply card_pairing_even
  rw [Fintype.card_subtype_compl, hA, hB, Nat.mul_sub]

/-- The probability of all prescriptions is the reciprocal of the k
largest successive odd partner counts. -/
theorem uniform_prescribed_probability (B : A → Prop) (q : Pairing {x // B x}) {m k : ℕ}
    (hA : Fintype.card A = 2 * m) (hB : Fintype.card {x // B x} = 2 * k) :
    (Nat.card (Prescribed B q) : ℝ) / Nat.card (Pairing A) =
      1 / ∏ i ∈ Finset.range k, (2 * ((m - k : ℕ) + i) + 1 : ℝ) := by
  have hle : Fintype.card {x // B x} ≤ Fintype.card A :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hmk : k ≤ m := by omega
  rw [card_prescribed B q hA hB, card_pairing_even m hA, ← Nat.sub_add_cancel hmk]
  rw [Finset.prod_range_add]
  push_cast
  have hp : (∏ i ∈ Finset.range (m - k), (2 * (i : ℝ) + 1)) ≠ 0 :=
    (Finset.prod_pos fun _ _ => by positivity).ne'
  have hidx : m - k + k - k = m - k := by omega
  simp only [hidx]
  let P := ∏ i ∈ Finset.range (m - k), (2 * (i : ℝ) + 1)
  let Q := ∏ i ∈ Finset.range k, (2 * ((m - k : ℕ) + i) + 1 : ℝ)
  change P / (P * Q) = 1 / Q
  rw [mul_comm P Q]
  have hh := mul_div_mul_right (1 : ℝ) Q (show P ≠ 0 from hp)
  rw [one_mul] at hh
  exact hh

/-- When at most half the pairs are prescribed, each successive partner
choice costs at most the reciprocal of half the label count. -/
theorem uniform_prescribed_probability_le (B : A → Prop) (q : Pairing {x // B x}) {m k : ℕ}
    (hA : Fintype.card A = 2 * m) (hB : Fintype.card {x // B x} = 2 * k)
    (hsmall : 2 * k ≤ m) :
    (Nat.card (Prescribed B q) : ℝ) / Nat.card (Pairing A) ≤ (1 / (m : ℝ))^k := by
  rw [uniform_prescribed_probability B q hA hB]
  by_cases hm : m = 0
  · have hk : k = 0 := by omega
    simp [hk]
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hterm (i : ℕ) : (m : ℝ) ≤ (2 * ((m - k : ℕ) + i) + 1 : ℝ) := by
    have h : m ≤ 2 * (m - k) := by omega
    have h' : (m : ℝ) ≤ 2 * (↑(m - k : ℕ) : ℝ) := by exact_mod_cast h
    linarith only [h', Nat.cast_nonneg (α := ℝ) i]
  have hp : (m : ℝ)^k ≤ ∏ i ∈ Finset.range k, (2 * ((m - k : ℕ) + i) + 1 : ℝ) := by
    calc
      _ = ∏ _ ∈ Finset.range k, (m : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hm₀.le) fun i _ => hterm i
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (pow_pos hm₀ _) hp

end
end P8Hardcore.Pairing
