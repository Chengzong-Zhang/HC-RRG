import Transition.GeometryRate
import Transition.RelaxedUnion

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

def jointSizes (n d : ℕ) (s κ : ℝ) :=
  ((range (n*d+1)) ×ˢ (range (n*d+1)) ×ˢ (range (n*d+1))).filter
    (fun m =>
      let r := (m.1:ℝ)/N n d
      let u := (m.2.1:ℝ)/N n d
      let t := (m.2.2:ℝ)/(2*N n d)
      1.9*L d ≤ r ∧ r ≤ 2.02*L d ∧ s+2*κ*t+power d (-κ/3) < r+u/2)

def jointSets (n i j : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((powersetCard i univ) ×ˢ (powersetCard j univ)).filter (fun x => Disjoint x.1 x.2)

theorem jointSets_card (n i j : ℕ) :
    (jointSets n i j).card ≤ n.choose i * n.choose j := by
  unfold jointSets
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin]

theorem jointSizes_card (n d : ℕ) (s κ : ℝ) :
    (jointSizes n d s κ).card ≤ (n*d+1)^3 := by
  unfold jointSizes
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_product,card_range]
  ring

def jointFailure (d : ℕ) (s κ : ℝ)
    (E : ℕ → Finset (Fin n) → Finset (Fin n) → Pairing n d → Prop) (p : Pairing n d) :=
  ∃ m ∈ jointSizes n d s κ, ∃ x ∈ jointSets n m.1 m.2.1, E m.2.2 x.1 x.2 p

set_option maxHeartbeats 1000000 in
theorem joint_union {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 0.01) :
    ∀ᶠ d in atTop, ∀ n : ℕ, 0 < n → ∀ s, Scale d s →
    ∀ E : ℕ → Finset (Fin n) → Finset (Fin n) → Pairing n d → Prop,
    (∀ k S T, Disjoint S T → uniformFunctionPairingProb n d (E k S T) ≤
       ((n:ℝ)*d+1)^3 * exp (jointLogProb n d S.card T.card k κ)) →
    uniformFunctionPairingProb n d (jointFailure d s κ E) ≤
      ((n:ℝ)*d+1)^6 * exp (-(L d*power d (-κ/3)*3/(4*d))*n) := by
  filter_upwards [large_degree,joint_exponent hκ hk] with d hd h n hn s hs E hE
  have hd' := hd.1
  have hN : 0 < N n d := by unfold N; positivity
  let B := ((n:ℝ)*d+1)^3
  let A := exp (-(L d*power d (-κ/3)*3/(4*d))*n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hA : 0 ≤ A := exp_nonneg _
  refine (Relaxed.union_prob (jointSizes n d s κ)
    (fun m p => ∃ x ∈ jointSets n m.1 m.2.1, E m.2.2 x.1 x.2 p)
    (q:=B*A) ?_).trans ?_
  · rintro ⟨i,j,k⟩ hm
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hm).2
    have hu := h s (i/N n d) (j/N n d) (k/(2*N n d)) hs h1 h2
      (by positivity) (by positivity) h3
    have hq := joint_combined hn hd' i j k κ
    have hh : (n.choose i:ℝ)*n.choose j * exp (jointLogProb n d i j k κ) ≤ A := by
      refine hq.trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hu hN.le).trans_eq ?_))
      unfold N
      ring
    refine (Relaxed.union_prob (jointSets n i j)
      (fun x => E k x.1 x.2) (q:=B*exp (jointLogProb n d i j k κ)) ?_).trans ?_
    · intro x hx
      obtain ⟨hx',hst⟩ := mem_filter.mp hx
      obtain ⟨hi,hj⟩ := mem_product.mp hx'
      rw [← (mem_powersetCard.mp hi).2,← (mem_powersetCard.mp hj).2]
      exact hE k x.1 x.2 hst
    · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jointSets_card n i j))
        (mul_nonneg hB (exp_nonneg _))).trans ?_
      rw [Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh hB
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (jointSizes_card n d s κ))
      (mul_nonneg hB hA)).trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    unfold B A
    ring

end
end Transition
#print axioms Transition.joint_union
