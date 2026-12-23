import P8Hardcore.PairingRepair

namespace P8Hardcore
noncomputable section
open Classical

namespace Pairing

variable {n d : ℕ}

def repairChoices (p : Pairing (HalfEdge n d)) (a : HalfEdge n d) : Finset (HalfEdge n d) :=
  Finset.univ.filter (RepairAuxiliary p a)

def repairExclusionBudget (d K : ℕ) : ℕ :=
  4 * (d + 1) * d + 2 * K

private theorem card_loopHalfEdges_le (p : Pairing (HalfEdge n d)) :
    (Finset.univ.filter fun x : HalfEdge n d => x.1 = (p.val x).1).card ≤ 2 * defectRank p := by
  have hcount : ((Finset.univ.filter fun x : HalfEdge n d => x.1 = (p.val x).1).card : ℝ) =
      2 * loopWitnessCount p := by
    unfold loopWitnessCount totalWeight
    simp only [Finset.sum_boole]
    ring
  have hnon : 0 ≤ parallelWitnessCount p :=
    Finset.sum_nonneg fun x _ => by split <;> norm_num
  have hr : loopWitnessCount p + parallelWitnessCount p ≤ (defectRank p : ℝ) :=
    Nat.le_ceil _
  have h : ((Finset.univ.filter fun x : HalfEdge n d => x.1 = (p.val x).1).card : ℝ) ≤
      2 * (defectRank p : ℝ) := by linarith only [hcount, hnon, hr]
  exact_mod_cast h

theorem card_repairChoices_large (p : Pairing (HalfEdge n d)) (a : HalfEdge n d)
    (K : ℕ) (hp : defectRank p ≤ K) (hN : 2 * repairExclusionBudget d K ≤ n * d) :
    n * d ≤ 2 * (repairChoices p a).card := by
  let F := repairForbiddenVertices p a
  let U := Finset.univ.filter fun x : HalfEdge n d => x.1 ∈ F
  let T := U.map p.val.symm.toEmbedding
  let L := Finset.univ.filter fun x : HalfEdge n d => x.1 = (p.val x).1
  have hF : F.card ≤ 2 * (d + 1) := by
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (card_closedNeighborVertices_le p _) (card_closedNeighborVertices_le p _)).trans_eq
        (by ring))
  have hu : U = F ×ˢ (Finset.univ : Finset (Fin d)) := by
    ext x
    simp [U]
  have hU : U.card ≤ 2 * (d + 1) * d := by
    rw [hu, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right d hF
  have hT : T.card ≤ 2 * (d + 1) * d := by
    simpa only [T, Finset.card_map] using hU
  have hL : L.card ≤ 2 * K := (card_loopHalfEdges_le p).trans (Nat.mul_le_mul_left 2 hp)
  have hB : (U ∪ T ∪ L).card ≤ repairExclusionBudget d K := by
    calc
      _ ≤ (U ∪ T).card + L.card := Finset.card_union_le _ _
      _ ≤ 2 * (d + 1) * d + 2 * (d + 1) * d + 2 * K :=
        Nat.add_le_add ((Finset.card_union_le U T).trans (Nat.add_le_add hU hT)) hL
      _ = _ := by unfold repairExclusionBudget; ring
  have hc : repairChoices p a = Finset.univ \ (U ∪ T ∪ L) := by
    ext x
    simp only [repairChoices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, U, T, L, Finset.mem_map_equiv, Equiv.symm_symm, RepairAuxiliary, F,
      not_or, and_assoc]
  have hcard : Fintype.card (HalfEdge n d) = n * d := by simp [HalfEdge]
  rw [hc, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hcard]
  omega

/-- Count pairs consisting of a defective source and an auxiliary half-edge.
The repaired pairing together with the old defective endpoints determines
both the source and its chosen auxiliary. -/
theorem repair_rankLayer_le (j K : ℕ) (hj : j < K) (hnd : 0 < n * d)
    (hN : 2 * repairExclusionBudget d K ≤ n * d) :
    rankLayer (defectRank (n := n) (d := d)) (j + 1) ≤
      (2 * ((d + 1) * d)) * rankCumulative (defectRank (n := n) (d := d)) j := by
  let Source := {p : Pairing (HalfEdge n d) // defectRank p = j + 1}
  let Target := {p : Pairing (HalfEdge n d) // defectRank p ≤ j}
  let a (s : Source) : HalfEdge n d :=
    Classical.choose (exists_defectiveHalfEdge (show 0 < defectRank s.val by rw [s.property]; omega))
  have ha (s : Source) : DefectiveHalfEdge s.val (a s) := Classical.choose_spec _
  let F : Finset (Source × HalfEdge n d) :=
    Finset.univ.filter fun z => RepairAuxiliary z.1.val (a z.1) z.2
  let R : Finset (Target × (HalfEdge n d × HalfEdge n d)) :=
    Finset.univ.filter fun z => z.2 ∈ reverseRepairEnds z.1.val
  have haux (z : F) : RepairAuxiliary z.val.1.val (a z.val.1) z.val.2 :=
    (Finset.mem_filter.mp z.property).2
  let out (z : F) : Target × (HalfEdge n d × HalfEdge n d) :=
    let s := z.val.1
    let q := repairPair s.val (a s) z.val.2 (haux z)
    (⟨q, by
      have h := repairPair_defectRank_lt (haux z) (ha s)
      change defectRank q < defectRank s.val at h
      rw [s.property] at h
      omega⟩, a s, s.val.val (a s))
  have hout (z : F) : out z ∈ R := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, repairPair_reverseEnds (haux z) (ha z.val.1)⟩
  let rebuild (z : Target × (HalfEdge n d × HalfEdge n d)) : Pairing (HalfEdge n d) :=
    if h : z.2.1 ≠ z.2.2 then forcePair z.1.val z.2.1 z.2.2 h else z.1.val
  have hrestore (z : F) : rebuild (out z) = z.val.1.val := by
    change (if h : a z.val.1 ≠ z.val.1.val.val (a z.val.1) then _ else _) = _
    rw [dif_pos (z.val.1.val.property.2 (a z.val.1)).symm]
    exact forcePair_undo _ _ _ (haux z).ne_left
  have hreada (z : F) : (out z).1.val.val (out z).2.1 = z.val.2 :=
    forcePair_at_left _ _ _ (haux z).ne_left
  have hinj : Function.Injective out := by
    intro x y he
    have hs : x.val.1.val = y.val.1.val :=
      (hrestore x).symm.trans ((congrArg rebuild he).trans (hrestore y))
    have hc : x.val.2 = y.val.2 :=
      (hreada x).symm.trans ((congrArg (fun z : Target × (HalfEdge n d × HalfEdge n d) =>
        z.1.val.val z.2.1) he).trans (hreada y))
    exact Subtype.ext (Prod.ext (Subtype.ext hs) hc)
  have hFR : F.card ≤ R.card := by
    let e : F ↪ R :=
      ⟨fun z => ⟨out z, hout z⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩
    have h := Fintype.card_le_of_injective e e.injective
    simpa only [Fintype.card_coe] using h
  have hF : F.card = ∑ s : Source, (repairChoices s.val (a s)).card := by
    unfold F repairChoices
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hR : R.card = ∑ q : Target, (reverseRepairEnds q.val).card := by
    unfold R
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.filter_univ_mem (reverseRepairEnds q.val), Finset.card_filter]
  have hleft : Fintype.card Source * (n * d) ≤ 2 * F.card := by
    rw [hF, Finset.mul_sum]
    calc
      _ = ∑ _ : Source, n * d := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ =>
        card_repairChoices_large s.val (a s) K (s.property.trans_le (by omega)) hN
  have hright : R.card ≤ Fintype.card Target * ((n * d) * ((d + 1) * d)) := by
    rw [hR]
    calc
      _ ≤ ∑ _ : Target, (n * d) * ((d + 1) * d) :=
        Finset.sum_le_sum fun q _ => card_reverseRepairEnds_le q.val
      _ = _ := by simp
  have hcounts : Fintype.card Source * (n * d) ≤
      ((2 * ((d + 1) * d)) * Fintype.card Target) * (n * d) := by
    refine hleft.trans ((Nat.mul_le_mul_left 2 (hFR.trans hright)).trans_eq ?_)
    ring
  have h := Nat.le_of_mul_le_mul_right hcounts hnd
  simpa only [Source, Target, Fintype.card_subtype, rankLayer, rankCumulative] using h

end Pairing

theorem pairing_repair_count_proved : PairingRepairCountBound := by
  intro d hd
  let K := d + 8 * d^2
  refine ⟨2 * ((d + 1) * d), 2 * Pairing.repairExclusionBudget d K, ?_⟩
  intro n hn _ hdn j hj
  exact Pairing.repair_rankLayer_le j K hj (Nat.mul_pos (by omega) hd)
    (hn.trans (Nat.le_mul_of_pos_right _ hd))

theorem pairing_simplicity_lower_proved : PairingSimplicityLowerBound :=
  pairing_simplicity_lower_of_repair_counts pairing_repair_count_proved

end
end P8Hardcore
