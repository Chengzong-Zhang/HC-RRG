import P8Hardcore.PairingDefects
import P8Hardcore.PairingGraphEvent

namespace P8Hardcore
noncomputable section
open Classical

namespace Pairing

def defectRank {n d : ℕ} (p : Pairing (HalfEdge n d)) : ℕ :=
  ⌈loopWitnessCount p + parallelWitnessCount p⌉₊

theorem defectRank_zero_iff {n d : ℕ} (p : Pairing (HalfEdge n d)) :
    defectRank p = 0 ↔ ∃ G : RegularGraph d n, Realizes G.val p := by
  have hL : 0 ≤ loopWitnessCount p := by
    unfold loopWitnessCount totalWeight
    exact div_nonneg (Finset.sum_nonneg fun a _ => by dsimp only; split <;> norm_num) (by norm_num)
  have hP : 0 ≤ parallelWitnessCount p :=
    Finset.sum_nonneg fun w _ => by split <;> norm_num
  rw [simple_iff_defectCounts_zero, defectRank, Nat.ceil_eq_zero]
  exact ⟨fun h => ⟨le_antisymm (by linarith only [h, hP]) hL,
    le_antisymm (by linarith only [h, hL]) hP⟩, fun h => by rw [h.1, h.2, add_zero]⟩

def rankCumulative {A : Type*} [Fintype A] (rank : A → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x => rank x ≤ j).card

def rankLayer {A : Type*} [Fintype A] (rank : A → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x => rank x = j).card

private theorem rankCumulative_succ {A : Type*} [Fintype A] (rank : A → ℕ) (j : ℕ) :
    rankCumulative rank (j + 1) = rankCumulative rank j + rankLayer rank (j + 1) := by
  let S := Finset.univ.filter fun x : A => rank x ≤ j
  let T := Finset.univ.filter fun x : A => rank x = j + 1
  have hu : Finset.univ.filter (fun x : A => rank x ≤ j + 1) = S ∪ T := by
    ext x
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hx hy => by
    have h := (Finset.mem_filter.mp hx).2
    have h' := (Finset.mem_filter.mp hy).2
    omega
  unfold rankCumulative rankLayer
  rw [hu, Finset.card_union_of_disjoint hd]

/-- A bounded ratio of each defective layer to its possible lower layers
transfers a positive mass of bounded defects to the zero-defect layer. -/
theorem rankCumulative_le_of_layer_counts {A : Type*} [Fintype A] (rank : A → ℕ)
    (K R : ℕ) (hrepair : ∀ j < K, rankLayer rank (j + 1) ≤ R * rankCumulative rank j) :
    rankCumulative rank K ≤ (1 + R)^K * rankCumulative rank 0 := by
  suffices ∀ k ≤ K, rankCumulative rank k ≤ (1 + R)^k * rankCumulative rank 0 from this K le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [rankCumulative_succ]
    calc
      _ ≤ rankCumulative rank k + R * rankCumulative rank k :=
        Nat.add_le_add_left (hrepair k (by omega)) _
      _ = (1 + R) * rankCumulative rank k := by ring
      _ ≤ (1 + R) * ((1 + R)^k * rankCumulative rank 0) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ']; ring

/-- The two ends of a reverse repair must belong to the same vertex or
to endpoints of an edge already in the repaired pairing. -/
def reverseRepairEnds {n d : ℕ} (p : Pairing (HalfEdge n d)) :
    Finset (HalfEdge n d × HalfEdge n d) :=
  Finset.univ.filter fun (a, b) =>
    b.1 ∈ insert a.1 (Finset.univ.image fun i : Fin d => (p.val (a.1, i)).1)

theorem card_reverseRepairEnds_le {n d : ℕ} (p : Pairing (HalfEdge n d)) :
    (reverseRepairEnds p).card ≤ (n * d) * ((d + 1) * d) := by
  let S (a : HalfEdge n d) :=
    insert a.1 (Finset.univ.image fun i : Fin d => (p.val (a.1, i)).1)
  have hs (a : HalfEdge n d) : (S a).card ≤ d + 1 := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d => (p.val (a.1, i)).1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)
  have hfilter (a : HalfEdge n d) :
      Finset.univ.filter (fun b : HalfEdge n d => b.1 ∈ S a) = S a ×ˢ (Finset.univ : Finset (Fin d)) := by
    ext b
    simp
  calc
    (reverseRepairEnds p).card =
        ∑ a : HalfEdge n d, (Finset.univ.filter (fun b : HalfEdge n d => b.1 ∈ S a)).card := by
      unfold reverseRepairEnds
      simp only [S, Finset.card_filter, Fintype.sum_prod_type]
    _ ≤ ∑ _ : HalfEdge n d, (d + 1) * d := by
      apply Finset.sum_le_sum
      intro a _
      rw [hfilter, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (hs a)
    _ = _ := by simp [HalfEdge]

end Pairing

/-- The remaining repair counting statement. For fixed d, each positive
defect layer up to the bounded-defect threshold must have size at most
a fixed multiple of the preceding cumulative count. -/
def PairingRepairCountBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ R N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) → d < n →
    ∀ j < d + 8 * d^2,
      Pairing.rankLayer (Pairing.defectRank (n := n) (d := d)) (j + 1) ≤
        R * Pairing.rankCumulative (Pairing.defectRank (n := n) (d := d)) j

private theorem card_simple_eq_rankZero (n d : ℕ) :
    Fintype.card (SimplePairing n d) = Pairing.rankCumulative (Pairing.defectRank (n := n) (d := d)) 0 := by
  have he : SimplePairing n d ≃ {p : Pairing (HalfEdge n d) // Pairing.defectRank p ≤ 0} :=
    Equiv.subtypeEquivRight fun p => (Pairing.defectRank_zero_iff p).symm.trans Nat.le_zero.symm
  rw [Fintype.card_congr he, Fintype.card_subtype]
  rfl

theorem pairing_simplicity_lower_of_repair_counts (hrepair : PairingRepairCountBound) :
    PairingSimplicityLowerBound := by
  intro d hd
  obtain ⟨R, N, hR⟩ := hrepair d hd
  let K := d + 8 * d^2
  let C := ((1 : ℝ) + R)^K
  let α := 1 / (2 * C)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨α, div_pos zero_lt_one (mul_pos (by norm_num) hC), max N 6, ?_⟩
  intro n hn heven hdn
  have hcard : Even (Fintype.card (HalfEdge n d)) := by simpa [HalfEdge] using heven
  letI := Pairing.nonempty_pairing_of_even_card hcard
  let rank := Pairing.defectRank (n := n) (d := d)
  have hRnk := Pairing.rankCumulative_le_of_layer_counts rank K R
    (hR n ((le_max_left _ _).trans hn) heven hdn)
  have hN : 6 ≤ (n : ℝ) * d := by
    have hn₆ : 6 ≤ n := (le_max_right _ _).trans hn
    exact_mod_cast hn₆.trans (Nat.le_mul_of_pos_right _ hd)
  have hpop := Pairing.uniformPairingProb_bounded_defects hN
  have he : (fun p : Pairing (HalfEdge n d) =>
      Pairing.loopWitnessCount p + Pairing.parallelWitnessCount p ≤ (d : ℝ) + 8 * (d : ℝ)^2) =
      (fun p => rank p ≤ K) := by
    funext p
    exact propext (by
      change _ ↔ ⌈Pairing.loopWitnessCount p + Pairing.parallelWitnessCount p⌉₊ ≤ K
      rw [Nat.ceil_le]
      push_cast [K]
      rfl)
  rw [he, Pairing.uniformPairingProb_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card] at hpop
  let M := (Fintype.card (Pairing (HalfEdge n d)) : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (Pairing (HalfEdge n d)))
  change 1 / 2 ≤ (Pairing.rankCumulative rank K : ℝ) / M at hpop
  have hcount : (Pairing.rankCumulative rank K : ℝ) ≤ C * (Pairing.rankCumulative rank 0 : ℝ) := by
    dsimp only [C]
    exact_mod_cast hRnk
  have hmass := ((le_div_iff₀ hM).mp hpop).trans hcount
  unfold simplicityProbability α
  rw [card_simple_eq_rankZero]
  change 1 / (2 * C) ≤ (Pairing.rankCumulative rank 0 : ℝ) / M
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hC) hM).mpr
  linarith only [hmass]

end
end P8Hardcore
