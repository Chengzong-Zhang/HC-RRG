import Transition.SmallActivityLayer
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {n k t : ℕ} {β : ℝ}

theorem binomial_ratio (ht : t ≤ k) (hk : k ≤ n)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (h : (k:ℝ) ≤ β*n) :
    ((n-t).choose (k-t):ℝ) ≤ β^t * (n.choose k:ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he := Nat.succ_mul_choose_eq (n-(t+1)) (k-(t+1))
    rw [show (n-(t+1)).succ = n-t by omega,show (k-(t+1)).succ = k-t by omega] at he
    have he' := congrArg (fun z : ℕ => (z:ℝ)) he
    simp only [Nat.cast_mul] at he'
    have hw : ((k-t:ℕ):ℝ) ≤ β * ((n-t:ℕ):ℝ) := by
      rw [Nat.cast_sub (show t ≤ k by omega),Nat.cast_sub (show t ≤ n by omega)]
      linarith only [h,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) t) hb']
    have hz : (0:ℝ) < (n-t:ℕ) := Nat.cast_pos.mpr (by omega)
    apply le_of_mul_le_mul_left _ hz
    rw [he',pow_succ]
    exact (mul_le_mul (ih (by omega)) hw (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

def containing (k : ℕ) (A : Finset (Fin n)) := (layer n k).filter (fun B => A ⊆ B)

theorem containing_size (A : Finset (Fin n)) (hA : A.card ≤ k) :
    (containing k A).card = (n - A.card).choose (k - A.card) := by
  have he : (containing k A).card =
      ((univ \ A).powersetCard (k-A.card)).card := by
    apply card_bij (fun B _ => B \ A)
    · intro B hB
      obtain ⟨hl,ha⟩ := mem_filter.mp hB
      apply mem_powersetCard.mpr
      exact ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩,
        by rw [card_sdiff ha,(mem_powersetCard.mp hl).2]⟩
    · intro B hB C hC e
      have hb := union_sdiff_of_subset (mem_filter.mp hB).2
      have hc := union_sdiff_of_subset (mem_filter.mp hC).2
      exact hb.symm.trans ((congrArg (A ∪ ·) e).trans hc)
    · intro C hC
      obtain ⟨hc,he⟩ := mem_powersetCard.mp hC
      have hd : Disjoint A C := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hc h')).2 h)
      refine ⟨A ∪ C,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_left⟩,?_⟩
      · rw [card_union_of_disjoint hd,he,Nat.add_sub_of_le hA]
      · ext i
        by_cases hi : i ∈ C
        · simp [hi,(mem_sdiff.mp (hc hi)).2]
        · simp [hi]
  rw [he,card_powersetCard,card_sdiff (subset_univ _),card_univ,Fintype.card_fin]

theorem inclusion_bound (A : Finset (Fin n)) (hk : k ≤ n)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (h : (k:ℝ) ≤ β*n) :
    ((containing k A).card:ℝ) ≤ β^A.card * (layer n k).card := by
  by_cases ha : A.card ≤ k
  · rw [containing_size A ha,layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact binomial_ratio ha hk hb hb' h
  · have he : containing k A = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro B hB
      obtain ⟨hl,hs⟩ := mem_filter.mp hB
      exact ha ((card_le_card hs).trans_eq (mem_powersetCard.mp hl).2)
    rw [he,card_empty,Nat.cast_zero]
    positivity
end
end Transition.Local
#print axioms Transition.Local.inclusion_bound
