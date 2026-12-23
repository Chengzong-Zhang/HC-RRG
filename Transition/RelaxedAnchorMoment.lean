import Transition.RelaxedAnchorRows
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d m : ℕ}

def anchorCount (m : ℕ) (p : Pairing n d) :=
  ∑ S ∈ powersetCard m univ, if noInternalPairs S p then (1:ℝ) else 0

def anchorPairs (m : ℕ) (J : ℕ → Prop) (p : Pairing n d) :=
  ∑ S ∈ powersetCard m univ, ∑ T ∈ powersetCard m univ,
    if J (S ∩ T).card ∧ jointAnchor S T p then (1:ℝ) else 0

theorem anchor_pairs_sq (m : ℕ) (p : Pairing n d) :
    anchorPairs m (fun _ => True) p = anchorCount m p ^ 2 := by
  rw [sq,anchorPairs,anchorCount,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : noInternalPairs S p <;> simp [jointAnchor,h]

theorem anchor_pairs_mean (m : ℕ) (J : ℕ → Prop) :
    (∑ p : Pairing n d, anchorPairs m J p) / Fintype.card (Pairing n d) =
      ∑ S ∈ powersetCard m univ, ∑ k ∈ range (m+1),
        if J k then ∑ T ∈ overlapLayer m k S, uniformFunctionPairingProb n d (jointAnchor S T)
        else 0 := by
  rw [show (∑ p : Pairing n d, anchorPairs m J p) =
          ∑ p : Pairing n d, ∑ S ∈ powersetCard m univ, ∑ T ∈ powersetCard m univ,
            if J (S ∩ T).card ∧ jointAnchor S T p then (1:ℝ) else 0 from rfl,
      sum_comm,sum_div]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_comm,sum_div]
  have hmap : ∀ T ∈ powersetCard m univ, (S ∩ T).card ∈ range (m+1) := by
    intro T _
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hS).2))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : J k
  · rw [if_pos h]
    refine sum_congr rfl fun T hT => ?_
    simp [(mem_filter.mp hT).2,h,pairingProb_as_mean]
  · rw [if_neg h]
    refine sum_eq_zero fun T hT => ?_
    simp [(mem_filter.mp hT).2,h]

def momentPoly (n d m : ℕ) := ((m:ℝ)+1)*anchorPoly n d

theorem anchor_pairs_bound (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hm : 2*m < n)
    (J : ℕ → Prop) {b : ℝ} (hb : ∀ k ≤ m, J k → anchorRate d (m/n) (k/n) ≤ b) :
    (∑ p : Pairing n d, anchorPairs m J p) / Fintype.card (Pairing n d) ≤
      momentPoly n d m * exp ((n:ℝ)*b) * anchorMean n d m ^ 2 := by
  let C := anchorPoly n d * exp ((n:ℝ)*b) * ((n.choose m:ℝ)*marginal n d m^2)
  have hp : 0 ≤ anchorPoly n d := by unfold anchorPoly edgePoly; positivity
  rw [anchor_pairs_mean]
  refine le_trans (b := ∑ _S ∈ powersetCard m (univ : Finset (Fin n)), ∑ _k ∈ range (m+1), C) ?_ ?_
  · refine sum_le_sum fun S hS => sum_le_sum fun k hk => ?_
    have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
    split
    · refine (overlap_row hn hd he hm S (mem_powersetCard.mp hS).2 hkm).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb k hkm ‹_›) (by positivity))) hp)
        (by positivity)
    · unfold C
      positivity
  · have hm' : anchorMean n d m = n.choose m * marginal n d m := anchor_mean_eq he hm.le
    simp only [sum_const,nsmul_eq_mul,card_range,card_powersetCard,card_univ,Fintype.card_fin,
      Nat.cast_add,Nat.cast_one,hm',momentPoly,C]
    exact le_of_eq (by ring)

theorem anchor_second_bound (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hm : 2*m < n)
    (hb : ∀ k ≤ m, anchorRate d (m/n) (k/n) ≤ 0) :
    (∑ p : Pairing n d, anchorCount m p ^ 2) / Fintype.card (Pairing n d) ≤
      momentPoly n d m * anchorMean n d m ^ 2 := by
  simpa only [anchor_pairs_sq,mul_zero,exp_zero,mul_one] using
    anchor_pairs_bound hn hd he hm (fun _ => True) (b := 0) (fun k hk _ => hb k hk)
end
end Transition.Relaxed
