import P8Hardcore.PairingPartnerSets
import P8Hardcore.UntouchedGroups

namespace P8Hardcore.Pairing

noncomputable section
open Classical

private theorem uniformSubsetProb_map {A B : Type*} (e : A ↪ B) (U : Finset A)
    (k : ℕ) (P : Finset B → Prop) :
    uniformSubsetProb (U.map e) k P = uniformSubsetProb U k (fun Z => P (Z.map e)) := by
  have he : ((U.map e).powersetCard k).filter P =
      ((U.powersetCard k).filter (fun Z => P (Z.map e))).map (Finset.mapEmbedding e).toEmbedding := by
    rw [Finset.powersetCard_map]
    ext Z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨⟨Y, hY, rfl⟩, hp⟩
      exact ⟨Y, ⟨hY, hp⟩, rfl⟩
    · rintro ⟨Y, ⟨hY, hp⟩, rfl⟩
      exact ⟨⟨Y, hY, rfl⟩, hp⟩
  simp only [uniformSubsetProb, he, Finset.card_map]

variable {n d : ℕ}

local instance (priority := 10000) halfEdgeDecidableEq : DecidableEq (HalfEdge n d) :=
  Classical.decEq _

def occupiedLabels (S : Finset (Fin n)) : Finset (HalfEdge n d) :=
  S ×ˢ (Finset.univ : Finset (Fin d))

private abbrev Outside (S : Finset (Fin n)) := {i : Fin n // i ∉ S}

private def outsideEmbedding (S : Finset (Fin n)) : Outside S × Fin d ↪ HalfEdge n d :=
  (Function.Embedding.subtype (· ∉ S)).prodMap (Function.Embedding.refl (Fin d))

private theorem outsideEmbedding_range (S : Finset (Fin n)) :
    Finset.univ.map (outsideEmbedding (d := d) S) = Finset.univ \ occupiedLabels (d := d) S := by
  ext ⟨i, a⟩
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and, occupiedLabels,
    Finset.mem_product, and_true]
  constructor
  · rintro ⟨⟨j, b⟩, h⟩
    have he : j.val = i := congrArg Prod.fst h
    rw [← he]
    exact j.property
  · intro h
    exact ⟨(⟨i, h⟩, a), rfl⟩

private theorem outside_card (S : Finset (Fin n)) : Fintype.card (Outside S) = n - S.card := by
  rw [Fintype.card_subtype]
  change ((Finset.univ : Finset (Fin n)).filter (· ∉ S)).card = _
  have h : (Finset.univ.filter (· ∉ S)) = Finset.univ \ S := by ext i; simp
  rw [h, Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

/-- Count untouched vertices outside a fixed support using the actual
half-edge labels. -/
def outsideUntouched (S : Finset (Fin n)) (Z : Finset (HalfEdge n d)) : ℝ :=
  ∑ i : Fin n, if i ∉ S ∧ (∀ a : Fin d, (i, a) ∉ Z) then 1 else 0

private theorem outsideUntouched_map (S : Finset (Fin n)) (Z : Finset (Outside S × Fin d)) :
    outsideUntouched S (Z.map (outsideEmbedding S)) = untouchedGroups Z := by
  rw [untouchedGroups_eq_sum]
  unfold outsideUntouched
  simp only [ite_and]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := (· ∉ S)) _ (fun i => by simp)
    (fun i => if ∀ a : Fin d, (i, a) ∉ Z.map (outsideEmbedding S) then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have h (a : Fin d) : ((i.val, a) ∈ Z.map (outsideEmbedding S)) ↔ (i, a) ∈ Z :=
    Finset.mem_map' (outsideEmbedding S) (a := (i, a))
  have he : (∀ a : Fin d, (i.val, a) ∉ Z.map (outsideEmbedding S)) ↔
      (∀ a : Fin d, (i, a) ∉ Z) := forall_congr' fun a => not_congr (h a)
  by_cases h : ∀ a : Fin d, (i, a) ∉ Z
  · rw [if_pos h, if_pos (he.mpr h)]
  · rw [if_neg h, if_neg (fun hh => h (he.mp hh))]

def vacancyFraction (d : ℕ) (x : ℝ) : ℝ :=
  (1 - x) * ((1 - 2 * x) / (1 - x)) ^ d

/-- For any one support of size at most n/2, the event of independence
and a deviation in the available count has a binomial-scale tail. -/
theorem fixed_support_available_tail (S : Finset (Fin n)) (hn : 0 < n) (hd : 0 < d)
    (hS : 2 * S.card ≤ n) (z : ℝ) (hz : 0 < z) :
    let v := (n : ℝ) * vacancyFraction d ((S.card : ℝ) / n)
    uniformPairingProb (fun p : Pairing (HalfEdge n d) =>
      Disjoint (occupiedLabels S) (partnerSet p (occupiedLabels S)) ∧
        z < |outsideUntouched S (partnerSet p (occupiedLabels S)) - v|) ≤
      2 * ((n : ℝ) * d + 1) * Real.exp (-(z^2 / (4 * (v + z)))) := by
  let x : ℝ := (S.card : ℝ) / n
  let v := (n : ℝ) * vacancyFraction d x
  let U := (Finset.univ : Finset (Outside S × Fin d))
  let k := S.card * d
  let B (Z : Finset (HalfEdge n d)) := z < |outsideUntouched S Z - v|
  have hcard : U.card = (n - S.card) * d := by
    rw [Finset.card_univ, Fintype.card_prod, outside_card S, Fintype.card_fin]
  have hocc : (occupiedLabels (d := d) S).card = k := by
    simp only [occupiedLabels, k, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hhalf : S.card ≤ n - S.card := by omega
  have hk : k ≤ U.card := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ hhalf
  have hk₀ : (occupiedLabels (d := d) S).card ≤ (Finset.univ \ occupiedLabels (d := d) S).card := by
    rw [← outsideEmbedding_range, Finset.card_map, hocc]
    exact hk
  have hP := uniformPairingProb_partnerSet_le (occupiedLabels (d := d) S) hk₀ B
  have hprob : uniformSubsetProb (Finset.univ \ occupiedLabels (d := d) S)
      (occupiedLabels (d := d) S).card B =
      uniformSubsetProb U k (fun Z => z < |untouchedGroups Z - v|) := by
    rw [← outsideEmbedding_range, uniformSubsetProb_map, hocc]
    simp only [B, outsideUntouched_map, U]
  rw [hprob] at hP
  refine hP.trans ((uniformSubsetProb_le_bernoulli U hk _).trans ?_)
  let q : ℝ := (k : ℝ) / U.card
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs' : (S.card : ℝ) < n := by exact_mod_cast (show S.card < n by omega)
  have hC : 0 < (U.card : ℝ) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub (show S.card ≤ n by omega)]
    exact mul_pos (sub_pos.mpr hs') hd'
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hC.le
  have hq₁ : q ≤ 1 := (div_le_one hC).mpr (by exact_mod_cast hk)
  have hqeq : q = x / (1 - x) := by
    dsimp only [q, k, x]
    rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show S.card ≤ n by omega)]
    rw [mul_div_mul_right _ _ hd'.ne']
    field_simp [hn'.ne', sub_ne_zero.mpr hs'.ne']
  have hx : 0 < 1 - x := sub_pos.mpr ((div_lt_one hn').mpr hs')
  have hmean : ((Fintype.card (Outside S) : ℕ) : ℝ) * (1 - q)^(Fintype.card (Fin d)) = v := by
    rw [outside_card, Nat.cast_sub (show S.card ≤ n by omega), Fintype.card_fin, hqeq]
    have he : 1 - x / (1 - x) = (1 - 2 * x) / (1 - x) := by field_simp [hx.ne']; ring
    rw [he]
    have he' : (n : ℝ) - S.card = (n : ℝ) * (1 - x) := by
      dsimp only [x]
      field_simp [hn'.ne']
    rw [he']
    unfold v vacancyFraction
    ring
  have htail := untouchedGroups_tail (A := Outside S) (B := Fin d) q hq hq₁ z hz
  dsimp only at htail
  rw [hmean] at htail
  have hset : U.powerset = (Finset.univ : Finset (Finset (Outside S × Fin d))) := by
    ext Z
    simp [U]
  change ((U.card : ℝ) + 1) *
    (∑ Z ∈ U.powerset, if z < |untouchedGroups Z - v| then bernoulliWeight U (fun _ => q) Z else 0) ≤ _
  rw [hset]
  refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans ?_
  have hU : (U.card : ℝ) ≤ (n : ℝ) * d := by
    rw [hcard, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n S.card) hd'.le
  have h := mul_le_mul_of_nonneg_right (add_le_add_right hU 1)
    (show 0 ≤ 2 * Real.exp (-(z^2 / (4 * (v + z)))) by positivity)
  exact h.trans_eq (by ring)

end
end P8Hardcore.Pairing
