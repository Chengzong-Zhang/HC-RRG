import Transition.GeometryVacancyFineSparse
namespace Transition.Field.Fine.Sparse
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}

def sizes (n d : ℕ) :=
  ((range (n*d+1)) ×ˢ (range (n*d+1)) ×ˢ (range (n*d+1))).filter
    (fun m => ¬Joint d (m.1/N n d) (m.2.1/N n d) (m.2.2/N n d))

theorem sizes_card (n d : ℕ) : (sizes n d).card ≤ (n*d+1)^3 := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_product,card_range]
  ring

def failure (d : ℕ) (p : Pairing n d) :=
  ∃ m ∈ sizes n d, ∃ x ∈ jointSets n m.1 m.2.1, bad d m.2.2 x.1 x.2 p

set_option maxHeartbeats 900000 in
theorem union_bound (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (failure d) ≤
      ((n:ℝ)*d+1)^6 * exp (-(1/(2*(d:ℝ)^2))*n) := by
  let B := ((n:ℝ)*d+1)^3
  let A := exp (-(1/(2*(d:ℝ)^2))*n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hA : 0 ≤ A := exp_nonneg _
  refine (Relaxed.union_prob (sizes n d)
    (fun m p => ∃ x ∈ jointSets n m.1 m.2.1, bad d m.2.2 x.1 x.2 p)
    (q:=B*A) ?_).trans ?_
  · rintro ⟨i,j,k⟩ hm
    have hh := combined hn hd i j k (mem_filter.mp hm).2
    refine (Relaxed.union_prob (jointSets n i j)
      (fun x => bad d k x.1 x.2) (q:=B*exp (penalty n d i j k)) ?_).trans ?_
    · intro x hx
      obtain ⟨hx',hst⟩ := mem_filter.mp hx
      obtain ⟨hi,hj⟩ := mem_product.mp hx'
      rw [← (mem_powersetCard.mp hi).2,← (mem_powersetCard.mp hj).2]
      exact pair hn hd he k hst
    · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jointSets_card n i j))
        (mul_nonneg hB (exp_nonneg _))).trans ?_
      rw [Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh hB
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sizes_card n d))
      (mul_nonneg hB hA)).trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    unfold B A
    ring

theorem witness (hd : 0 < d) (p : SimpleFunctionPairing n d)
    (hf : ¬JointEvent d n (graphOfPairing p).val) : failure d p.val := by
  unfold JointEvent at hf
  push_neg at hf
  obtain ⟨S,T,hdis,hfail⟩ := hf
  let k := (jointEdges (graphOfPairing p).val S T).card
  have hkn : k ≤ n*d := by
    unfold k
    rw [← jointEdges_pairing p S T]
    exact (card_filter_le _ _).trans_eq (by simp)
  have hSn : S.card ≤ n*d := (card_le_univ S).trans (by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hd)
  have hTn : T.card ≤ n*d := (card_le_univ T).trans (by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ hd)
  refine ⟨(S.card,T.card,k),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hSn),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hTn),mem_range.mpr (Nat.lt_succ_of_le hkn)⟩⟩,
        ?_⟩,(S,T),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,hdis⟩,?_⟩
  · rw [← jointEdges_cut] at hfail
    exact hfail
  · change bad d k S T p.val
    unfold bad matchedStubs
    rw [jointEdges_pairing,jointEdges_pairing]
    exact ⟨(by rw [← jointEdges_pairing]; exact (card_filter_le _ _).trans_eq (by simp)),le_rfl⟩

theorem joint_whp (hd : 0 < d) : WithHighProbabilityDegree d (JointEvent d) := by
  apply function_pairing_whp d _ (fun n => failure (n:=n) d)
  · exact fun _ p hf => witness hd p hf
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),joint_decay d
      (by positivity : 0 < 1/(2*(d:ℝ)^2)) hε] with n hn hdec he
    exact (union_bound hn hd he).trans hdec

end
end Transition.Field.Fine.Sparse
#print axioms Transition.Field.Fine.Sparse.joint_whp


