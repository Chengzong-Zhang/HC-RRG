import Transition.EscapeDeath

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ} (G : P8Hardcore.Graph n) (S B : Finset (Fin n))

theorem death_negative {v : Fin n} (hv : v ∈ B) (hSB : Disjoint S B)
    (hK : 0 < K d) (h : weightedExcess d (counts G S (B.erase v) v) < 0) :
    v ∈ lowVertices d G S (heavy G S B d) := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hSB.symm hv⟩,?_⟩
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat,← class_neighbors G S B hv]
  unfold weightedExcess at h
  have h₁ := mul_lt_mul_of_pos_right (sub_neg.mp h) (Nat.cast_pos (α:=ℝ) |>.mpr hK)
  rw [sum_mul] at h₁
  refine lt_of_le_of_lt (sum_le_sum fun i hi => ?_) h₁
  have hi' : (i:ℝ)+1 ≤ K d := by exact_mod_cast mem_range.mp hi
  have ht : 0 ≤ counts G S (B.erase v) v i := Nat.cast_nonneg _
  exact le_trans (le_of_eq (div_mul_cancel₀ _ (by positivity : (i:ℝ)+1 ≠ 0)).symm)
    (mul_le_mul_of_nonneg_left hi' (div_nonneg ht (by positivity)))

theorem deaths_correction (hSB : Disjoint S B) (hK : 0 < K d) :
    (∑ v ∈ B, max (weightedExcess d (counts G S (B.erase v) v)) 0) ≤
      S.card-((classSet G S B 0).card:ℝ)-(heavy G S B d).card-3*B.card +
      3*(lowVertices d G S (heavy G S B d)).card := by
  let Y := lowVertices d G S (heavy G S B d)
  let f := fun v => weightedExcess d (counts G S (B.erase v) v)
  have hlocal (v : Fin n) (hv : v ∈ B) : max (f v) 0 ≤ f v + (if v ∈ Y then 3 else 0) := by
    by_cases h : f v < 0
    · rw [max_eq_right h.le,if_pos (death_negative G S B hv hSB hK h)]
      unfold f weightedExcess
      rw [sub_add_cancel]
      exact sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
    · rw [max_eq_left (le_of_not_gt h)]
      exact le_add_of_nonneg_right (by split <;> norm_num)
  refine le_trans (sum_le_sum hlocal) ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  change (∑ v ∈ B, weightedExcess d (counts G S (B.erase v) v)) + _ ≤ _
  rw [deaths_raw,mul_comm _ (3:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (show (B.filter (· ∈ Y)).card ≤ Y.card from card_le_card fun _ h => (mem_filter.mp h).2))
    (by norm_num))

theorem heavy_card :
    ((heavy G S B d).card:ℝ) ≤ S.card-((classSet G S B 0).card:ℝ) := by
  have h : Disjoint (heavy G S B d) (classSet G S B 0) := by
    apply disjoint_left.mpr
    intro u hu hv
    have hh : K d < exteriorHits G B u := (mem_filter.mp hu).2
    have hz : exteriorHits G B u = 0 := (mem_filter.mp hv).2
    omega
  have hh := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    heavy G S B d ∪ classSet G S B 0 ⊆ S)
  rw [card_union_of_disjoint h] at hh
  apply le_sub_iff_add_le.mpr
  exact_mod_cast hh

def deficit (d : ℕ) := (S.card:ℝ)/N n d-(classSet G S B 0).card/N n d

theorem death_plus {s : ℝ} (hr : RestConclusion d s n G)
    (hn : 0 < n) (hd : 0 < d) (hK : 0 < K d)
    (hS : G.IsIndepSet (S : Set (Fin n)))
    (hm : ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.card) (hSB : Disjoint S B)
    (hc : deficit G S B d ≤ 0.06*L d) :
    (∑ v ∈ B, max (weightedExcess d (counts G S (B.erase v) v)) 0)/N n d ≤
      deficit G S B d - 3*(B.card/N n d) + 3*eps d := by
  have hN : 0 < N n d := by unfold N; positivity
  have hh : (heavy G S B d).card/N n d ≤ 0.06*L d := by
    refine le_trans ?_ hc
    unfold deficit
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (heavy_card G S B) hN.le
  have h := hr ⟨S,hS⟩ hm (heavy G S B d) (filter_subset _ _) hh
  rw [neg_pow hd,add_mul,div_right_comm,div_mul_cancel₀ _ hN.ne'] at h
  apply (div_le_iff₀ hN).mpr
  unfold deficit eps
  rw [add_mul,sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hN.ne',
    div_mul_cancel₀ _ hN.ne']
  linarith only [h,deaths_correction G S B hSB hK]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.death_plus
