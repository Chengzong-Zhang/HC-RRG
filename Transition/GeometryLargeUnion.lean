import Transition.GeometryLargeTail

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

def largeSizes (n d : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun m => N n d ≤ (m.1:ℝ)+m.2)

def largeFailure (d : ℕ) (t : ℝ) (n : ℕ) (p : Pairing n d) :=
  ∃ m ∈ largeSizes n d, ∃ S ∈ powersetCard m.1 univ, ∃ T ∈ powersetCard m.2 univ,
    cutLargeBad d t S T p

theorem cut_large_union {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hL : 1 ≤ L d)
    (hn : 0 < n) (hd : 0 < d) (hnd : 1 < n*d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (largeFailure d t n) ≤
      4*((n:ℝ)+1)^2*exp (-(3*L d/d)*n) := by
  have hl : 0 < L d := by linarith
  have hN : 0 < N n d := by unfold N; positivity
  let A := exp (-(3*L d/d)*n)
  refine (Relaxed.union_prob (largeSizes n d)
    (fun m p => ∃ S ∈ powersetCard m.1 univ, ∃ T ∈ powersetCard m.2 univ,
        cutLargeBad d t S T p) (q:=4*A) ?_).trans ?_
  · rintro ⟨i,j⟩ hm
    have hs : N n d ≤ (i:ℝ)+j := (mem_filter.mp hm).2
    let B := exp (-(7*(L d*((i:ℝ)+j))))
    refine (Relaxed.union_prob (powersetCard i (univ : Finset (Fin n)))
      (fun S p => ∃ T ∈ powersetCard j univ, cutLargeBad d t S T p)
      (q:=(n.choose j:ℝ)*(4*B)) ?_).trans ?_
    · intro S hS
      refine (Relaxed.union_prob (powersetCard j (univ : Finset (Fin n)))
        (fun T => cutLargeBad d t S T) (q:=4*B) ?_).trans_eq ?_
      · intro T hT
        have hi := (mem_powersetCard.mp hS).2
        have hj := (mem_powersetCard.mp hT).2
        unfold B
        rw [← hi,← hj]
        exact cut_large_tail ht ht' hL hnd he S T (by rw [hi,hj]; exact hN.trans_le hs)
      · rw [card_powersetCard,card_univ,Fintype.card_fin]
    · rw [card_powersetCard,card_univ,Fintype.card_fin]
      have hh : (n.choose i:ℝ)*n.choose j*B ≤ A := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul (cut_binomial hn hd i)
          (cut_binomial hn hd j) (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans ?_
        unfold A
        rw [← exp_add,← exp_add,exp_le_exp]
        rw [show -(3*L d/d)*n = -3*L d*N n d by unfold N; ring]
        linarith only [hN,mul_le_mul_of_nonneg_left hs hl.le,mul_le_mul_of_nonneg_right hL hN.le]
      linarith only [hh]
  · have hcard : ((largeSizes n d).card:ℝ) ≤ ((n:ℝ)+1)^2 := by
      unfold largeSizes
      refine (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq ?_
      rw [card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sq]
    refine (mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4*A by unfold A; positivity)).trans_eq ?_
    unfold A
    ring

end
end Transition
#print axioms Transition.cut_large_union

