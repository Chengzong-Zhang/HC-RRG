import Transition.EscapeExposureTail
import Transition.EscapeFewMarks
import Transition.PoolSize

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S H Y : Finset (Fin n)) (p : Pairing n d)

def inRest (H : Finset (Fin n)) (u : Fin n) : Bool := decide (u ∉ H)

theorem rest_slots (v : Fin n) :
    markSum (markFlag (· = true)) (partnerPalette S (inRest H) false p v) =
      hitsB (S \ H) p v := by
  unfold markSum hitsB
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  simp [markFlag,partnerPalette,inRest,mem_sdiff]

theorem hits_graph (B : Finset (Fin n)) (q : SimpleFunctionPairing n d) (v : Fin n) :
    hitsB B q.val v = (B.filter (fun u => (graphOfPairing q).val.Adj v u)).card := by
  unfold hitsB
  apply card_bij (fun j _ => (q.val.val (v,j)).1)
  · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2,(pairingAdj q v _).mpr ⟨j,rfl⟩⟩
  · exact fun _ _ _ _ e => q.property.2 v e
  · intro u hu
    obtain ⟨hh,h⟩ := mem_filter.mp hu
    obtain ⟨j,hj⟩ := (pairingAdj q _ _).mp h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hh⟩,hj⟩

theorem rest_mean [Nonempty (remainingPool S ∅ true p)]
    (e : remainingSource S ∅ true p ↪ remainingPool S ∅ true p)
    {L : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hS : 1.9*L*n ≤ ((S \ H).card:ℝ)*d) :
    1.9*L ≤ (d:ℝ)*expectation (exposedLaw S ∅ p (inRest H) false e) (markFlag (· = true)) := by
  let M : ℝ := Fintype.card (remainingPool S ∅ true p)
  let q := expectation (exposedLaw S ∅ p (inRest H) false e) (markFlag (· = true))
  have he : M*q = d*((S \ H).card:ℝ) := by
    refine (exposedLaw_sum S ∅ p (disjoint_empty_right _) (inRest H) false
      (markFlag (· = true)) (by simp [markFlag]) e).trans ?_
    rw [show S \ H = S.filter (fun u => u ∉ H) from by ext; simp,← sum_boole,mul_sum]
    exact sum_congr rfl fun u _ => by simp [hitsB,markFlag,inRest]
  have hq : 0 ≤ q := sum_nonneg fun i _ => mul_nonneg
    ((exposedLaw_prob S ∅ p (inRest H) false e).1 i) (by unfold markFlag; split <;> norm_num)
  have hb : M ≤ (n:ℝ)*d := by
    unfold M
    exact_mod_cast (remainingPool_card_bounds S ∅ true p (disjoint_empty_right _)).2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  change (n:ℝ)*(1.9*L) ≤ n*(d*q)
  linarith only [hS,he,mul_le_mul_of_nonneg_right hb hq]

set_option maxHeartbeats 550000 in
theorem rest_tail (hp : noInternalPairs S p) (hY : Y ⊆ univ \ S)
    {L b : ℝ} (hn : 0 < n) (hd : 0 < d) (hL : 0 < L) (hb : b ≤ 0.003*L)
    (hS : 1.9*L*n ≤ ((S \ H).card:ℝ)*d) (hs : S.card < n) :
    (∑ q : ExposureAndIndependent S ∅ true p, if
      (∀ i ∈ Y, (hitsB (S \ H) q.val i:ℝ) < b) then (1:ℝ) else 0) /
      Fintype.card (ExposureAndIndependent S ∅ true p) ≤
      ((n:ℝ)*d+1)^2 * exp (-1.85*L*Y.card) := by
  have hY' : Y ⊆ candidateVertices S ∅ true p := by
    simpa [candidateVertices,untouched_eq] using hY
  have hM := remainingPool_card_bounds S ∅ true p (disjoint_empty_right _)
  haveI : Nonempty (remainingPool S ∅ true p) := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (Nat.mul_pos (by simp [hs]) hd) hM.1)
  let T := fun g : {i // i ∈ Y} → Fin d → Bool => ∀ v, markSum (markFlag (· = true)) (g v) < b
  have h := exposure_bound S ∅ p hp (inRest H) false Y hY' T
    (exp_nonneg (-1.85*L*Y.card)) (fun e => by
      have hh := few_marks (allStubs S ∅ p Y hY') _ (exposedLaw_prob S ∅ p (inRest H) false e)
        (· = true) hL.le hb (rest_mean S H p e hn hd hS)
      rw [Fintype.card_coe] at hh
      refine le_trans (le_of_eq ?_) hh
      unfold colorProb
      apply sum_congr rfl
      intro g _
      unfold T
      split_ifs <;> first | rfl | contradiction)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · apply congrArg (fun x : ℝ => x/Fintype.card (ExposureAndIndependent S ∅ true p))
    apply sum_congr rfl
    intro q _
    have hiff : (∀ i ∈ Y, (hitsB (S \ H) q.val i:ℝ) < b) ↔
        T (fun v => partnerPalette S (inRest H) false q.val v.val) := by
      simp [T,rest_slots]
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hiff.mp ha)).elim
    · exact (ha (hiff.mpr hb)).elim
    · rfl
  · rw [Fintype.card_bool]
    have hm : (Fintype.card (remainingPool S ∅ true p) : ℝ) ≤ (n:ℝ)*d :=
      (Nat.cast_le.mpr hM.2).trans_eq (Nat.cast_mul _ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_le_add hm le_rfl) 2) (exp_nonneg _)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.rest_tail
#print axioms Transition.EscapeMarks.hits_graph
