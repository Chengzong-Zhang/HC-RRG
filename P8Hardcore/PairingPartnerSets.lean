import P8Hardcore.PairingDefects
import P8Hardcore.BinomialMode

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

def partnerSet (p : Pairing A) (U : Finset A) : Finset A := U.image p.val

omit [Fintype A] in
theorem partnerSet_card (p : Pairing A) (U : Finset A) :
    (partnerSet p U).card = U.card := Finset.card_image_of_injective _ p.val.injective

omit [Fintype A] in
private theorem exists_perm_fixed_image {U S T : Finset A} (hUS : Disjoint U S)
    (hUT : Disjoint U T) (hc : S.card = T.card) :
    ∃ e : Equiv.Perm A, (∀ x ∈ U, e x = x) ∧ S.image e = T := by
  let B := S \ T
  let C := T \ S
  have hBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hcard : B.card = C.card := Finset.card_sdiff_comm hc
  let e : B ≃ C := B.equivFin.trans ((finCongr hcard).trans C.equivFin.symm)
  let f (i : A) := if hi : i ∈ B then (e ⟨i, hi⟩).val
    else if hj : i ∈ C then (e.symm ⟨i, hj⟩).val else i
  have hfB (i : A) (hi : i ∈ B) : f i = (e ⟨i, hi⟩).val := dif_pos hi
  have hfC (i : A) (hi : i ∈ C) : f i = (e.symm ⟨i, hi⟩).val := by
    exact (dif_neg (fun h => Finset.disjoint_left.mp hBC h hi)).trans (dif_pos hi)
  have hf₀ (i : A) (hi : i ∉ B) (hj : i ∉ C) : f i = i :=
    (dif_neg hi).trans (dif_neg hj)
  have hf : Function.Involutive f := by
    intro i
    by_cases hi : i ∈ B
    · rw [hfB i hi, hfC _ (e ⟨i, hi⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
    · by_cases hj : i ∈ C
      · rw [hfC i hj, hfB _ (e.symm ⟨i, hj⟩).property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hj⟩)
      · rw [hf₀ i hi hj, hf₀ i hi hj]
  refine ⟨hf.toPerm f, fun i hi => ?_, ?_⟩
  · exact hf₀ i (fun h => Finset.disjoint_left.mp hUS hi (Finset.mem_sdiff.mp h).1)
      (fun h => Finset.disjoint_left.mp hUT hi (Finset.mem_sdiff.mp h).1)
  · apply Finset.eq_of_subset_of_card_le _ (by
      rw [Finset.card_image_of_injective S (hf.toPerm f).injective, hc])
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    change f j ∈ T
    by_cases ht : j ∈ T
    · rwa [hf₀ j (fun h => (Finset.mem_sdiff.mp h).2 ht) (fun h => (Finset.mem_sdiff.mp h).2 hj)]
    · have hB : j ∈ B := Finset.mem_sdiff.mpr ⟨hj, ht⟩
      rw [hfB j hB]
      exact (Finset.mem_sdiff.mp (e ⟨j, hB⟩).property).1

omit [Fintype A] in
private theorem partnerSet_transport {U : Finset A} (e : Equiv.Perm A) (p : Pairing A)
    (he : ∀ i ∈ U, e i = i) :
    partnerSet (relabel e p) U = (partnerSet p U).image e := by
  unfold partnerSet
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  have hEi : e.symm i = i := e.symm_apply_eq.mpr (he i hi).symm
  rw [relabel_apply, hEi]
  rfl

/-- Given disjoint fellow half-edges, all external partner subsets of a
given size have the same number of preimages among pairings. -/
theorem card_partnerSet_fiber_eq {U S T : Finset A} (hUS : Disjoint U S)
    (hUT : Disjoint U T) (hc : S.card = T.card) :
    Fintype.card {p : Pairing A // partnerSet p U = S} =
      Fintype.card {p : Pairing A // partnerSet p U = T} := by
  obtain ⟨e, hfix, he⟩ := exists_perm_fixed_image hUS hUT hc
  have hfix' (i : A) (hi : i ∈ U) : e.symm i = i := e.symm_apply_eq.mpr (hfix i hi).symm
  have he' : T.image e.symm = S := by
    rw [← he, Finset.image_image]
    simp [Function.comp_def]
  apply Fintype.card_congr
  refine
    { toFun := fun p => ⟨relabel e p.val, by rw [partnerSet_transport e p.val hfix, p.property, he]⟩
      invFun := fun p => ⟨relabel e.symm p.val, by rw [partnerSet_transport e.symm p.val hfix', p.property, he']⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp only [relabel_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp only [relabel_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem partnerSet_mem_powersetCard {U : Finset A} {p : Pairing A} :
    partnerSet p U ∈ (Finset.univ \ U).powersetCard U.card ↔ Disjoint U (partnerSet p U) := by
  simp only [Finset.mem_powersetCard, partnerSet_card, eq_self, and_true]
  exact ⟨fun h => Finset.disjoint_left.mpr (fun i hi hP => (Finset.mem_sdiff.mp (h hP)).2 hi),
    fun h i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU => Finset.disjoint_left.mp h hU hi⟩⟩

/-- Without conditioning on any other graph event, the probability that
there are no pairs internal to U and that its external partner set fails
a test is bounded by the corresponding uniform fixed-size sample law. -/
theorem uniformPairingProb_partnerSet_le (U : Finset A) (hU : U.card ≤ (Finset.univ \ U).card)
    (event : Finset A → Prop) :
    uniformPairingProb (fun p : Pairing A => Disjoint U (partnerSet p U) ∧ event (partnerSet p U)) ≤
      uniformSubsetProb (Finset.univ \ U) U.card event := by
  let W := (Finset.univ \ U).powersetCard U.card
  let B := W.filter event
  obtain ⟨Z₀, hz₀⟩ := Finset.powersetCard_nonempty.mpr hU
  have hd (Z : Finset A) (hz : Z ∈ W) : Disjoint U Z :=
    Finset.disjoint_left.mpr fun _ hU' hZ' => (Finset.mem_sdiff.mp
      ((Finset.mem_powersetCard.mp hz).1 hZ')).2 hU'
  let c := Fintype.card {p : Pairing A // partnerSet p U = Z₀}
  have hf (Z : Finset A) (hz : Z ∈ W) :
      (Finset.univ.filter (fun p : Pairing A => partnerSet p U = Z)).card = c := by
    rw [← Fintype.card_subtype]
    exact card_partnerSet_fiber_eq (hd Z hz) (hd Z₀ hz₀)
      ((Finset.mem_powersetCard.mp hz).2.trans (Finset.mem_powersetCard.mp hz₀).2.symm)
  have hcount (D : Finset (Finset A)) (hD : D ⊆ W) :
      (Finset.univ.filter (fun p : Pairing A => partnerSet p U ∈ D)).card = D.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter (g := fun p : Pairing A => partnerSet p U)]
    exact Finset.sum_const_nat fun Z hz => hf Z (hD hz)
  have hcountB := hcount B (Finset.filter_subset _ _)
  have hall : W.card * c ≤ Fintype.card (Pairing A) := by
    rw [← hcount W (fun _ h => h)]
    exact Finset.card_le_univ _
  have hE : (fun p : Pairing A => Disjoint U (partnerSet p U) ∧ event (partnerSet p U)) =
      (fun p : Pairing A => partnerSet p U ∈ B) := by
    funext p
    apply propext
    exact ⟨fun h => Finset.mem_filter.mpr ⟨partnerSet_mem_powersetCard.mpr h.1, h.2⟩,
      fun h => ⟨partnerSet_mem_powersetCard.mp (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩⟩
  rw [hE, uniformPairingProb_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, hcountB]
  have hW : ((W.card : ℕ) : ℝ) = ((Finset.univ \ U).card.choose U.card : ℝ) := by
    rw [Finset.card_powersetCard]
  change (↑(B.card * c) : ℝ) / Fintype.card (Pairing A) ≤ (B.card : ℝ) / _
  rw [← hW]
  have hw₀ : 0 < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨Z₀, hz₀⟩
  by_cases hp : Fintype.card (Pairing A) = 0
  · rw [hp, Nat.cast_zero, div_zero]
    positivity
  have hp₀ : 0 < (Fintype.card (Pairing A) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  apply (div_le_div_iff₀ hp₀ hw₀).mpr
  have h := mul_le_mul_of_nonneg_left (show (W.card : ℝ) * c ≤ Fintype.card (Pairing A) by exact_mod_cast hall)
    (Nat.cast_nonneg (α := ℝ) B.card)
  push_cast
  exact (le_of_eq (by ring)).trans h

end
end P8Hardcore.Pairing
