import P8Hardcore.PairingDenseWitness

namespace P8Hardcore.Pairing
noncomputable section
open Classical

variable {A B : Type*} [Fintype A] [Fintype B]

theorem uniformPairingProb_mono {P Q : Pairing B → Prop} (h : ∀ p, P p → Q p) :
    uniformPairingProb P ≤ uniformPairingProb Q := by
  unfold uniformPairingProb
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : P p
  · rw [if_pos hp, if_pos (h p hp)]
  · rw [if_neg hp]
    split
    · unfold uniformPairingMass
      positivity
    · exact le_rfl

/-- An oriented encoding of unordered pairs having disjoint labels. -/
def DisjointPairs (E : Finset (A × A)) : Prop :=
  Set.InjOn Prod.fst (E : Set (A × A)) ∧ Set.InjOn Prod.snd (E : Set (A × A)) ∧
    Disjoint (E.image Prod.fst) (E.image Prod.snd)

def MatchesPairs (e : A ↪ B) (E : Finset (A × A)) (p : Pairing B) : Prop :=
  ∀ z ∈ E, p.val (e z.1) = e z.2

omit [Fintype A] [Fintype B] in
/-- Select one orientation from each matched pair and encode its labels
as a set of disjoint prescribed pairs. -/
theorem disjointPairs_of_embedded {k : ℕ} (v : A ↪ B) (e : Fin (2 * k) ↪ A)
    (q : Pairing (Fin (2 * k))) (p : Pairing B)
    (h : ∀ i, p.val (v (e i)) = v (e (q.val i))) :
    ∃ E : Finset (A × A), E.card = k ∧ DisjointPairs E ∧ MatchesPairs v E p := by
  let P := Finset.univ.filter fun i : Fin (2 * k) => i < q.val i
  let f : Fin (2 * k) ↪ A × A :=
    ⟨fun i => (e i, e (q.val i)), fun _ _ he => e.injective (congrArg Prod.fst he)⟩
  let E := P.map f
  have hnot (i : Fin (2 * k)) : ¬i < q.val i ↔ q.val i < i :=
    not_lt.trans (le_iff_lt_or_eq.trans
      (or_iff_left (q.property.2 i)))
  have himage : P.map q.val.toEmbedding =
      Finset.univ.filter (fun i : Fin (2 * k) => ¬i < q.val i) := by
    ext i
    simp only [P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, hnot]
    constructor
    · rintro ⟨j, hj, rfl⟩
      change q.val (q.val j) < q.val j
      rwa [q.property.1]
    · intro hi
      refine ⟨q.val i, ?_, q.property.1 i⟩
      change q.val i < q.val (q.val i)
      rwa [q.property.1]
  have hcard := (Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin (2 * k)))) (fun i => i < q.val i))
  change P.card + (Finset.univ.filter (fun i : Fin (2 * k) => ¬i < q.val i)).card = _ at hcard
  rw [← himage, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  have hview {z : A × A} (hz : z ∈ E) : ∃ i, i < q.val i ∧ f i = z := by
    obtain ⟨i, hi, hz'⟩ := Finset.mem_map.mp hz
    exact ⟨i, (Finset.mem_filter.mp hi).2, hz'⟩
  refine ⟨E, by rw [Finset.card_map]; omega, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz w hw he
    obtain ⟨i, _, rfl⟩ := hview hz
    obtain ⟨j, _, rfl⟩ := hview hw
    exact congrArg f (e.injective he)
  · intro z hz w hw he
    obtain ⟨i, _, rfl⟩ := hview hz
    obtain ⟨j, _, rfl⟩ := hview hw
    exact congrArg f (q.val.injective (e.injective he))
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, hwa⟩ := Finset.mem_image.mp hb
    obtain ⟨i, hi, rfl⟩ := hview hz
    obtain ⟨j, hj, rfl⟩ := hview hw
    have hij : i = q.val j := e.injective (hza.trans hwa.symm)
    rw [hij, q.property.1] at hi
    exact (not_lt_of_ge hi.le) hj
  · intro z hz
    obtain ⟨i, _, rfl⟩ := hview hz
    exact h i

private def restrictClosedPairing {W : Type*} (v : W ↪ B) (p : Pairing B)
    (h : ∀ x, ∃ y, p.val (v x) = v y) : Pairing W := by
  let f (x : W) := Classical.choose (h x)
  have hf (x : W) : p.val (v x) = v (f x) := Classical.choose_spec (h x)
  have hf₂ : Function.Involutive f := fun x => v.injective
    ((hf (f x)).symm.trans ((congrArg p.val (hf x)).symm.trans (p.property.1 (v x))))
  exact ⟨hf₂.toPerm f, hf₂, fun x hfx => p.property.2 (v x) ((hf x).trans (congrArg v hfx))⟩

omit [Fintype A] in
/-- Exact prescription bound for a set of disjoint labels in a
specified vertex support. -/
theorem uniformPairingProb_matchesPairs_le (e : A ↪ B) (E : Finset (A × A))
    (hE : DisjointPairs E) {m k : ℕ} (hB : Fintype.card B = 2 * m)
    (hk : 2 * k ≤ m) (hc : E.card = k) :
    uniformPairingProb (MatchesPairs e E) ≤ (1 / (m : ℝ))^k := by
  by_cases hs : ∃ p : Pairing B, MatchesPairs e E p
  · obtain ⟨p₀, hp₀⟩ := hs
    let U := E.image Prod.fst ∪ E.image Prod.snd
    have hU : U.card = 2 * k := by
      dsimp only [U]
      rw [Finset.card_union_of_disjoint hE.2.2, Finset.card_image_of_injOn hE.1,
        Finset.card_image_of_injOn hE.2.1, hc]
      omega
    let u' : Fin (2 * k) ≃ U := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans hU)).symm
    let v : Fin (2 * k) ↪ B := u'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
    have hp (p : Pairing B) (h : MatchesPairs e E p) (x : Fin (2 * k)) :
        p.val (v x) = p₀.val (v x) := by
      have hx := (u' x).property
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        change p.val (e (u' x).val) = p₀.val (e (u' x).val)
        rw [← he, h z hz, hp₀ z hz]
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        have hp' : p.val (e z.2) = e z.1 :=
          (congrArg p.val (h z hz)).symm.trans (p.property.1 _)
        have hp₀' : p₀.val (e z.2) = e z.1 :=
          (congrArg p₀.val (hp₀ z hz)).symm.trans (p₀.property.1 _)
        change p.val (e (u' x).val) = p₀.val (e (u' x).val)
        rw [← he, hp', hp₀']
    have hclosed (x : Fin (2 * k)) : ∃ y, p₀.val (v x) = v y := by
      have hx := (u' x).property
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        have hz' : z.2 ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
        refine ⟨u'.symm ⟨z.2, hz'⟩, ?_⟩
        change p₀.val (e (u' x).val) = e (u' (u'.symm ⟨z.2, hz'⟩)).val
        rw [Equiv.apply_symm_apply, ← he]
        exact hp₀ z hz
      · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        have hz' : z.1 ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
        refine ⟨u'.symm ⟨z.1, hz'⟩, ?_⟩
        change p₀.val (e (u' x).val) = e (u' (u'.symm ⟨z.1, hz'⟩)).val
        rw [Equiv.apply_symm_apply, ← he]
        exact (congrArg p₀.val (hp₀ z hz)).symm.trans (p₀.property.1 _)
    refine (uniformPairingProb_mono (fun p h x => ?_)).trans
      (uniformPairingProb_embedded_pairs hB hk v (restrictClosedPairing v p₀ hclosed))
    exact (hp p h x).trans (Classical.choose_spec (hclosed x))
  · have he : uniformPairingProb (MatchesPairs e E) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg fun h => hs ⟨p, h⟩
    rw [he]
    positivity

/-- Union bound over the choices of distinct disjoint paired labels in one
support. Counting ordered labels instead of unordered edges changes only
the absolute constants in the later small-set estimate. -/
theorem disjointMatches_probability_le (e : A ↪ B) {m k : ℕ}
    (hB : Fintype.card B = 2 * m) (hk : 2 * k ≤ m) :
    uniformPairingProb (fun p : Pairing B => ∃ E : Finset (A × A),
      E.card = k ∧ DisjointPairs E ∧ MatchesPairs e E p) ≤
      (((Fintype.card A)^2).choose k : ℝ) * (1 / (m : ℝ))^k := by
  let S := (Finset.univ : Finset (A × A)).powersetCard k
  let event (E : Finset (A × A)) (p : Pairing B) := DisjointPairs E ∧ MatchesPairs e E p
  have he : (fun p : Pairing B => ∃ E : Finset (A × A),
      E.card = k ∧ DisjointPairs E ∧ MatchesPairs e E p) =
      (fun p => ∃ E ∈ S, event E p) := by
    funext p
    exact propext ⟨fun ⟨E, hE, h⟩ => ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE⟩, h⟩,
      fun ⟨E, hE, h⟩ => ⟨E, (Finset.mem_powersetCard.mp hE).2, h⟩⟩
  have hpoint (E : Finset (A × A)) (hE : E ∈ S) : uniformPairingProb (event E) ≤ (1 / (m : ℝ))^k := by
    by_cases h : DisjointPairs E
    · exact (uniformPairingProb_mono fun _ hp => hp.2).trans
        (uniformPairingProb_matchesPairs_le e E h hB hk (Finset.mem_powersetCard.mp hE).2)
    · have he : uniformPairingProb (event E) = 0 := Finset.sum_eq_zero fun p _ => if_neg fun hp => h hp.1
      rw [he]
      positivity
  rw [he]
  refine (uniformPairingProb_union_le S event).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (1 / (m : ℝ))^k := Finset.sum_le_sum hpoint
    _ = _ := by simp only [S, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_prod, pow_two]

end
end P8Hardcore.Pairing
