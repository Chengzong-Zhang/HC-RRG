import Transition.FineManyMarks
import Transition.EscapeRest

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S H Y : Finset (Fin n)) (p : Pairing n d)

theorem dense_mean [Nonempty (remainingPool S ∅ true p)]
    (e : remainingSource S ∅ true p ↪ remainingPool S ∅ true p)
    (hn : 0 < n) (hs : 2*S.card < n)
    (hS : 2*d*((S \ H).card:ℝ) ≤ n*exp (-5000)) :
    (d:ℝ)*expectation (exposedLaw S ∅ p (inRest H) false e) (markFlag (· = true)) ≤ exp (-5000) := by
  let M : ℝ := Fintype.card (remainingPool S ∅ true p)
  let q := expectation (exposedLaw S ∅ p (inRest H) false e) (markFlag (· = true))
  have he : M*q = d*((S \ H).card:ℝ) := by
    refine (exposedLaw_sum S ∅ p (disjoint_empty_right _) (inRest H) false
      (markFlag (· = true)) (by simp [markFlag]) e).trans ?_
    rw [show S \ H = S.filter (fun u => u ∉ H) from by ext; simp,← sum_boole,mul_sum]
    exact sum_congr rfl fun u _ => by simp [hitsB,markFlag,inRest]
  have hq : 0 ≤ q := sum_nonneg fun i _ => mul_nonneg
    ((exposedLaw_prob S ∅ p (inRest H) false e).1 i) (by unfold markFlag; split <;> norm_num)
  have hb : (n:ℝ)*d ≤ 2*M := by
    have hv := (remainingPool_card_bounds S ∅ true p (disjoint_empty_right _)).1
    simp only [card_empty,mul_zero,Nat.sub_zero] at hv
    unfold M
    exact_mod_cast le_trans (Nat.mul_le_mul_right d (show n ≤ 2*(n-S.card) by omega))
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hv)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  change (n:ℝ)*(d*q) ≤ _
  linarith only [hS,he,mul_le_mul_of_nonneg_right hb hq]

set_option maxHeartbeats 550000 in
theorem dense_tail (hp : noInternalPairs S p) (hY : Y ⊆ univ \ S)
    {L b : ℝ} (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L) (hb : 0.003*L ≤ b)
    (hS : 2*d*((S \ H).card:ℝ) ≤ n*exp (-5000)) (hs : 2*S.card < n) :
    (∑ q : ExposureAndIndependent S ∅ true p, if
      (∀ i ∈ Y, (hitsB (S \ H) q.val i:ℝ) ≥ b) then (1:ℝ) else 0) /
      Fintype.card (ExposureAndIndependent S ∅ true p) ≤
      ((n:ℝ)*d+1)^2 * exp (-14*L*Y.card) := by
  have hY' : Y ⊆ candidateVertices S ∅ true p := by
    simpa [candidateVertices,untouched_eq] using hY
  have hM := remainingPool_card_bounds S ∅ true p (disjoint_empty_right _)
  haveI : Nonempty (remainingPool S ∅ true p) := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (Nat.mul_pos (by simp [show S.card < n by omega]) hd) hM.1)
  let T := fun g : {i // i ∈ Y} → Fin d → Bool => ∀ v, markSum (markFlag (· = true)) (g v) ≥ b
  have h := exposure_bound S ∅ p hp (inRest H) false Y hY' T
    (exp_nonneg (-14*L*Y.card)) (fun e => by
      have hh := many_marks (allStubs S ∅ p Y hY') _ (exposedLaw_prob S ∅ p (inRest H) false e)
        (· = true) hL hb (dense_mean S H p e hn hs hS)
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
    have hiff : (∀ i ∈ Y, (hitsB (S \ H) q.val i:ℝ) ≥ b) ↔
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

