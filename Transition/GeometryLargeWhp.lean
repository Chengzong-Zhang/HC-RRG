import Transition.GeometryLargeUnion

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

def LargeCut (d : ℕ) (t : ℝ) (n : ℕ) (G : P8Hardcore.Graph n) :=
  ∀ S T : Finset (Fin n), N n d ≤ (S.card:ℝ)+T.card →
    |P8Hardcore.cutCount G S T-cutMean n d S.card T.card| ≤
      t*cutMean n d S.card T.card+1000*L d*t⁻¹*(S.card+(T.card:ℝ))

theorem cut_large_witness {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hL : 1 ≤ L d)
    (hd : 0 < d) (hn : d < n) (p : SimpleFunctionPairing n d)
    (hf : ¬ LargeCut d t n (graphOfPairing p).val) : largeFailure d t n p.val := by
  unfold LargeCut at hf
  push_neg at hf
  obtain ⟨S,T,hs,hbad⟩ := hf
  have hS : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have hT : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
  have hnd : 1 < n*d := (show 1 < n by omega).trans_le (Nat.le_mul_of_pos_right n hd)
  refine ⟨(S.card,T.card),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hS),mem_range.mpr (Nat.lt_succ_of_le hT)⟩,hs⟩,
    S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,T,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
  unfold cutLargeBad
  rw [P8Hardcore.Pairing.pairingCut_of_realizes (function_pairing_realizes p)]
  by_contra! hc
  have hur := cut_center_error hnd hS hT ((card_le_univ (S ∩ T)).trans_eq (Fintype.card_fin n))
  have hen := (one_le_div (Nat.cast_pos.mpr hd : (0:ℝ)<d)).mpr (Nat.cast_le.mpr hn.le)
  have hm : 0 ≤ cutMean n d S.card T.card := by unfold cutMean; positivity
  have hsize : 1 ≤ (S.card:ℝ)+T.card := hen.trans hs
  have hw : 1 ≤ L d*t⁻¹*((S.card:ℝ)+T.card) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL
      (one_le_inv₀ ht |>.mpr ht')) hsize
  have htri := abs_sub_le (P8Hardcore.cutCount (graphOfPairing p).val S T)
    (cutCenter n d S.card T.card (S ∩ T).card) (cutMean n d S.card T.card)
  unfold cutRadius at hc
  rw [div_eq_mul_inv _ t] at hc
  linarith only [htri,hbad,hc,hur,hw,mul_nonneg ht.le hm]


theorem cut_large_whp {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hL : 1 ≤ L d) (hd : 0 < d) :
    P8Hardcore.WithHighProbabilityDegree d (LargeCut d t) := by
  have hl : 0 < L d := by linarith
  have hw : P8Hardcore.WithHighProbabilityDegree d (fun n G => d < n → LargeCut d t n G) := by
    apply function_pairing_whp d _ (largeFailure d t)
    · intro n p hf
      push_neg at hf
      exact cut_large_witness ht ht' hL hd hf.1 p hf.2
    · intro ε hε
      filter_upwards [eventually_gt_atTop d,Relaxed.poly_decay 1
        (by positivity : 0 < 3*L d/d) (by positivity : 0 < ε/4)] with n hn h he
      have hnd : 1 < n*d := (show 1 < n by omega).trans_le (Nat.le_mul_of_pos_right n hd)
      refine (cut_large_union ht ht' hL (hd.trans hn) hd hnd he).trans ?_
      rw [Nat.cast_one,mul_one] at h
      have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ n+1 by simp) (by decide : 2 ≤ 4)
      linarith only [h,mul_le_mul_of_nonneg_right hp (exp_nonneg (-(3*L d/d)*n))]
  intro ε hε
  obtain ⟨m,hm⟩ := hw ε hε
  exact ⟨m,fun n hn he hdn => by simpa only [hdn,true_implies] using hm n hn he hdn⟩

end
end Transition
#print axioms Transition.cut_large_whp

