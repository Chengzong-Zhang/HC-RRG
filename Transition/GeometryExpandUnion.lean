import Transition.GeometryExpandRate

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d k j : ℕ}

def expandBad (d : ℕ) (S T : Finset (Fin n)) (p : Pairing n d) :=
  0.99*d*S.card ≤ ((matchedStubs S T p).card:ℝ)

theorem expand_tail (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (S T : Finset (Fin n)) (hst : Disjoint S T) (hb : 1000 ≤ expandTilt n d S.card) :
    uniformFunctionPairingProb n d (expandBad d S T) ≤
      ((n:ℝ)*d+1)^3*exp (expandLogProb n d S.card T.card) := by
  let t := expandTilt n d S.card
  have ht : 0 ≤ t := by unfold t; linarith
  let F (p : Pairing n d) := exp (t*((matchedStubs S T p).card:ℝ))
  let a := t*(0.99*d*S.card)
  have hm := joint_mgf S T hst 0 t hn hd he
  simp only [zero_mul,exp_zero,sub_self,zero_div,zero_add] at hm
  refine (pairingProb_mono (test':=fun p => exp a ≤ F p) ?_).trans ?_
  · intro p hp
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht)
  · refine (pairingProb_markov F (fun _ => (exp_pos _).le) (exp_pos _)).trans ?_
    refine (div_le_div_of_nonneg_right hm (exp_pos a).le).trans_eq ?_
    rw [mul_div_assoc,← exp_sub]
    rfl

def expandSizes (n d : ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun m : ℕ × ℕ =>
    0 < m.1 ∧ 1000 ≤ expandTilt n d m.1 ∧ (m.2:ℝ) ≤ 0.95*d*m.1)

def expandFailure (d n : ℕ) (p : Pairing n d) :=
  ∃ m ∈ expandSizes n d, ∃ X ∈ jointSets n m.1 m.2, expandBad d X.1 X.2 p

theorem expand_union (hn : 0 < n) (hd : 10000 ≤ d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (expandFailure d n) ≤
      ((n:ℝ)+1)^2*(((n:ℝ)*d+1)^3*(1/(n:ℝ)^10)) := by
  let B := ((n:ℝ)*d+1)^3
  have hB : 0 ≤ B := by unfold B; positivity
  refine (Relaxed.union_prob (expandSizes n d) (fun m p =>
      ∃ X ∈ jointSets n m.1 m.2, expandBad d X.1 X.2 p)
    (q:=B*(1/(n:ℝ)^10)) ?_).trans ?_
  · rintro ⟨k,j⟩ hm
    obtain ⟨hk,hb,hj⟩ := (mem_filter.mp hm).2
    refine (Relaxed.union_prob (jointSets n k j) (fun X => expandBad d X.1 X.2)
      (q:=B*exp (expandLogProb n d k j)) ?_).trans ?_
    · intro X hX
      obtain ⟨hx,hst⟩ := mem_filter.mp hX
      obtain ⟨hi,hj'⟩ := mem_product.mp hx
      have hs := (mem_powersetCard.mp hi).2
      rw [← hs,← (mem_powersetCard.mp hj').2]
      exact expand_tail hn (by omega) he X.1 X.2 hst (by rw [hs]; exact hb)
    · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jointSets_card n k j))
        (mul_nonneg hB (exp_nonneg _))).trans ?_
      rw [Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (expand_count_rate hn hd hk hb hj) hB
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold expandSizes
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq ?_
    rw [card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sq]

theorem expand_decay (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^2*(((n:ℝ)*d+1)^3*(1/(n:ℝ)^10)) ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
      (4*((d:ℝ)+1)^3/ε))] with n hn hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)+1 ≤ 2*n := by linarith
  have h₂ : (n:ℝ)*d+1 ≤ ((d:ℝ)+1)*n := by linarith
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2)
    (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
  have h₄ : 4*((d:ℝ)+1)^3 ≤ ε*n := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp hb
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^10)]
  refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hn' (by decide : 6 ≤ 10)) hε.le))
  linarith only [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (n:ℝ)^5)]

end
end Transition
#print axioms Transition.expand_union
