import Transition.RateThinExponent
import Transition.GeometryLemma

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

/-- R2 (rate:thin). The oriented internal cut counts each edge twice. -/
def RateThin (d n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ S : Finset (Fin n), S.card/N n d ≤ 8*L d →
    S.card/N n d ≤ 2*L d+8*Real.log (L d)*(1+P8Hardcore.cutCount G S S/(2*N n d))/L d

def RateThinAll (d n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ S : Finset (Fin n),
    S.card/N n d ≤ 2*L d+8*Real.log (L d)*(1+P8Hardcore.cutCount G S S/(2*N n d))/L d

def thinSizes (n d : ℕ) :=
  ((range (n*d+1)) ×ˢ range (n*d+1)).filter (fun m =>
    2*L d+8*Real.log (L d)*(1+(m.2:ℝ)/(2*N n d))/L d < m.1/N n d)

theorem thinSizes_card (n d : ℕ) : (thinSizes n d).card ≤ (n*d+1)^3 := by
  unfold thinSizes
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_range,← sq]
  exact pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 3)

def thinFailure (d n : ℕ) (p : Pairing n d) :=
  ∃ m ∈ thinSizes n d, ∃ S ∈ powersetCard m.1 univ, jointBad d m.2 S ∅ p

theorem thin_witness_all (hd : 0 < d) (p : SimpleFunctionPairing n d)
    (hf : ¬ RateThinAll d n (graphOfPairing p).val) : thinFailure d n p.val := by
  unfold RateThinAll at hf
  push_neg at hf
  obtain ⟨S,hfail⟩ := hf
  let k := (jointEdges (graphOfPairing p).val S S).card
  have hkn : k ≤ n*d := by
    unfold k
    rw [← jointEdges_pairing p S S]
    exact (card_filter_le _ _).trans_eq (by simp)
  have hSn : S.card ≤ n*d := (card_le_univ S).trans (by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hd)
  refine ⟨(S.card,k),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hSn),mem_range.mpr (Nat.lt_succ_of_le hkn)⟩,
      ?_⟩,S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
  · rw [← jointEdges_cut] at hfail
    exact hfail
  · change jointBad d k S ∅ p.val
    unfold jointBad
    rw [jointEdges_pairing]
    exact ⟨le_rfl,by simp⟩

theorem thin_witness (hd : 0 < d) (p : SimpleFunctionPairing n d)
    (hf : ¬ RateThin d n (graphOfPairing p).val) : thinFailure d n p.val :=
  thin_witness_all hd p (fun h => hf (fun S _ => h S))

set_option maxHeartbeats 1200000 in
theorem thin_union (hd : 0 < d) (hL : 8 ≤ L d) (hn : 0 < n) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (thinFailure d n) ≤
      ((n:ℝ)*d+1)^6 * exp (-(1/(d:ℝ))*n) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hneg : -thinTilt d * L d ≤ 0 := by
    rw [neg_mul,(thin_tilt hd hL).1]
    have hlog : 0 ≤ Real.log (L d) := Real.log_nonneg (by linarith)
    linarith
  let B := ((n:ℝ)*d+1)^3
  let A := exp (-(1/(d:ℝ))*n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hA : 0 ≤ A := exp_nonneg _
  refine (Relaxed.union_prob (thinSizes n d)
    (fun m p => ∃ S ∈ powersetCard m.1 univ, jointBad d m.2 S ∅ p)
    (q:=B*A) ?_).trans ?_
  · rintro ⟨i,k⟩ hm
    have h2 := (mem_filter.mp hm).2
    have hu := thin_exponent_all (u:=i/N n d) (v:=k/(2*N n d)) hd hL (by positivity) h2
    have hq := joint_combined hn hd i 0 k (thinTilt d)
    simp only [Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.cast_zero,zero_div] at hq
    have hh : (n.choose i:ℝ) * exp (jointLogProb n d i 0 k (thinTilt d)) ≤ A := by
      refine hq.trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hu hN.le).trans_eq ?_))
      unfold N
      ring
    refine (Relaxed.union_prob (powersetCard i (univ : Finset (Fin n)))
      (fun S => jointBad d k S ∅) (q:=B*exp (jointLogProb n d i 0 k (thinTilt d))) ?_).trans ?_
    · intro S hS
      rw [← (mem_powersetCard.mp hS).2]
      exact pairingProb_joint_le S ∅ (by simp) hn hd he hneg (show (-6:ℝ) ≤ 0 by norm_num)
        k (0.001*L d*(∅ : Finset (Fin n)).card)
    · rw [card_powersetCard,card_univ,Fintype.card_fin,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh hB
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (thinSizes_card n d))
      (mul_nonneg hB hA)).trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    unfold B A
    ring

theorem rate_thin_all_whp :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d (RateThinAll d) := by
  filter_upwards [large_degree] with d hd
  have hd' := hd.1
  apply function_pairing_whp d _ (thinFailure d)
  · exact fun _ p hfail => thin_witness_all hd' p hfail
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),joint_decay d (show 0 < 1/(d:ℝ) by positivity) hε]
      with n hn hdec he
    exact (thin_union hd' (by linarith [hd.2]) hn he).trans hdec

theorem rate_thin_whp :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d (RateThin d) := by
  filter_upwards [rate_thin_all_whp] with d h
  exact whp_pair h h (fun _ _ _ hh _ S _ => hh S)

end
end Transition
#print axioms Transition.rate_thin_all_whp
#print axioms Transition.thin_witness
#print axioms Transition.thin_union
#print axioms Transition.rate_thin_whp
