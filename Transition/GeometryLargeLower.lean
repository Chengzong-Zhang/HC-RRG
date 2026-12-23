import Transition.GeometryLargeWhp
import Transition.GeometryWeighted

namespace Transition
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {C : ℝ} {G : Graph n}

theorem half_cut_lower (hc : LargeCut d (1/2) n G) (hC : 1000 ≤ C)
    (hL : 1 ≤ L d) (hn : 0 < n) (hd : 0 < d) (U V : Finset (Fin n)) :
    (1/2)/N n d*U.card*V.card - 2*C*L d*(U.card+(V.card:ℝ)) ≤ cutCount G U V := by
  have hl : 0 < L d := by linarith
  have hN : 0 < N n d := by unfold N; positivity
  have hw : 0 ≤ (U.card:ℝ)+V.card := by positivity
  by_cases hs : N n d ≤ (U.card:ℝ)+V.card
  · have h := (abs_le.mp (hc U V hs)).1
    have he : cutMean n d U.card V.card = (U.card:ℝ)*V.card/N n d := by
      unfold cutMean N
      field_simp
      <;> ring
    rw [he,show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right hC (mul_nonneg hl.le hw)]
  · have hb : (V.card:ℝ)/N n d ≤ 1 :=
      (div_le_one hN).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) U.card])
    have hlc : 1 ≤ C*L d := one_le_mul_of_one_le_of_one_le (by linarith) hL
    have hm : (1/2)/N n d*U.card*V.card ≤ (U.card:ℝ)/2 := by
      rw [show (1/2)/N n d*U.card*V.card = (U.card:ℝ)/2*(V.card/N n d) by ring]
      exact mul_le_of_le_one_right (by positivity) hb
    have hu : 0 ≤ cutCount G U V := by rw [← jointEdges_cut]; positivity
    linarith only [hm,hu,mul_le_mul_of_nonneg_right hlc hw,
      Nat.cast_nonneg (α:=ℝ) V.card,Nat.cast_nonneg (α:=ℝ) U.card]

theorem joint_weighted_large (hc : LargeCut d (1/2) n G) (hC : 1000 ≤ C)
    (hL : 1 ≤ L d) (hn : 0 < n) (hd : 0 < d) : JointWeightedLower C d G := by
  intro T v hv X
  have ha : 0 < jointSmall C := by
    have hC' : 0 < C+1 := by linarith
    unfold jointSmall
    positivity
  have h := cut_weighted T v v (adjacencyEntry G) hv hv (by positivity)
    (fun U _ V _ => half_cut_lower hc hC hL hn hd U V)
  dsimp only at h
  unfold X
  exact le_trans (le_of_eq (by ring)) h

theorem joint_weighted_whp (hC : 1000 ≤ C) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (fun _ G => JointWeightedLower C d G) := by
  filter_upwards [large_degree] with d hd
  have hl : 1 ≤ L d := by linarith [hd.2]
  intro ε hε
  obtain ⟨m,hm⟩ := cut_large_whp (by norm_num : (0:ℝ) < 1/2) (by norm_num) hl hd.1 ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hG
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  exact joint_weighted_large hG hC hl (hd.1.trans hdn) hd.1

end
end Transition
#print axioms Transition.joint_weighted_whp

