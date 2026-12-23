import Transition.GeometryExpandUnion

namespace Transition
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {G : Graph n}

def ExternalHits (G : Graph n) (S : Finset (Fin n)) :=
  univ.filter (fun i => i ∉ S ∧ 0 < degreeInto G S i)

def SoloHits (G : Graph n) (S : Finset (Fin n)) :=
  univ.filter (fun i => i ∉ S ∧ degreeInto G S i = 1)

theorem expand_cut_sum (G : Graph n) (S T : Finset (Fin n)) :
    cutCount G S T = ∑ i ∈ T, (degreeInto G S i:ℝ) := by
  unfold cutCount
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he (j : Fin n) : adjacencyEntry G j i = adjacencyEntry G i j := by
    unfold adjacencyEntry
    rw [G.adj_comm]
  rw [sum_congr rfl (fun j _ => he j)]
  unfold degreeInto adjacencyEntry
  rw [← sum_filter]
  simp

theorem expand_total (hr : ∀ v, (G.neighborSet v).ncard = d) (S : Finset (Fin n)) :
    ∑ i, (degreeInto G S i:ℝ) = (d:ℝ)*S.card := by
  have hh (i : Fin n) : ∑ j, adjacencyEntry G i j = (d:ℝ) := by
    have h : (↑(univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by
      ext j
      simp
    have he := hr i
    rw [← h,Set.ncard_coe_Finset] at he
    unfold adjacencyEntry
    rw [← sum_filter]
    simp [he]
  rw [← expand_cut_sum,cutCount,sum_congr rfl (fun i _ => hh i),sum_const,nsmul_eq_mul,mul_comm]

theorem expand_external_count (hr : ∀ v, (G.neighborSet v).ncard = d) (S : Finset (Fin n)) :
    2*((ExternalHits G S).card:ℝ) ≤ (d:ℝ)*S.card+(SoloHits G S).card := by
  have h₁ (i : Fin n) : (if i ∈ ExternalHits G S then (2:ℝ) else 0) ≤
      degreeInto G S i+(if i ∈ SoloHits G S then (1:ℝ) else 0) := by
    by_cases hi : i ∈ ExternalHits G S
    · obtain ⟨hs,hpos⟩ := (mem_filter.mp hi).2
      rw [if_pos hi]
      by_cases he : degreeInto G S i = 1
      · rw [if_pos (show i ∈ SoloHits G S from mem_filter.mpr ⟨mem_univ _,hs,he⟩),he]
        norm_num
      · have h₂ : (2:ℝ) ≤ degreeInto G S i := by exact_mod_cast (show 2 ≤ degreeInto G S i by omega)
        exact h₂.trans (le_add_of_nonneg_right (by split <;> norm_num))
    · rw [if_neg hi]
      split <;> positivity
  have hh := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  rw [sum_add_distrib,expand_total hr S,← sum_filter,← sum_filter] at hh
  have hm (U : Finset (Fin n)) : univ.filter (· ∈ U) = U := by ext; simp
  simpa only [hm,sum_const,nsmul_eq_mul,mul_one,mul_comm (2:ℝ)] using hh

theorem expand_cut_exact (hr : ∀ v, (G.neighborSet v).ncard = d) (S : Finset (Fin n)) :
    cutCount G S S + cutCount G S (ExternalHits G S) = (d:ℝ)*S.card := by
  have hd : Disjoint S (ExternalHits G S) :=
    disjoint_left.mpr (fun _ hs h => (mem_filter.mp h).2.1 hs)
  rw [expand_cut_sum,expand_cut_sum,← sum_union hd,← expand_total hr S]
  apply sum_subset (subset_univ _)
  intro i hi h
  by_contra! hh
  have hp : 0 < degreeInto G S i := Nat.pos_of_ne_zero (by exact_mod_cast hh)
  exact h (mem_union.mpr (or_iff_not_imp_left.mpr
    (fun hs => mem_filter.mpr ⟨hi,hs,hp⟩)))

def NoDenseCross (d n : ℕ) (G : Graph n) :=
  ∀ S T : Finset (Fin n), Disjoint S T → 0 < S.card → 1000 ≤ expandTilt n d S.card →
  (T.card:ℝ) ≤ 0.95*d*S.card → cutCount G S T < 0.99*d*S.card

theorem expand_whp (hd : 10000 ≤ d) :
    WithHighProbabilityDegree d (NoDenseCross d) := by
  apply function_pairing_whp d _ (expandFailure d)
  · intro n p hf
    unfold NoDenseCross at hf
    push_neg at hf
    obtain ⟨S,T,hst,hk,hb,ht,hbad⟩ := hf
    have hS := (card_le_univ S).trans_eq (Fintype.card_fin n)
    have hT := (card_le_univ T).trans_eq (Fintype.card_fin n)
    refine ⟨(S.card,T.card),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hS),mem_range.mpr (Nat.lt_succ_of_le hT)⟩,hk,hb,ht⟩,
      (S,T),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,hst⟩,?_⟩
    change expandBad d S T p.val
    unfold expandBad matchedStubs
    rw [jointEdges_pairing,jointEdges_cut]
    exact hbad
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),expand_decay d hε] with n hn h he
    exact (expand_union hn hd he).trans h

end
end Transition
#print axioms Transition.expand_whp
