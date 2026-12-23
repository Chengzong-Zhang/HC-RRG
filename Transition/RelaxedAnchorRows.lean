import Transition.RelaxedAnchorEntropy
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d m k : ℕ}

def overlapLayer (m k : ℕ) (S : Finset (Fin n)) :=
  (powersetCard m univ).filter fun T => (S ∩ T).card = k

theorem overlap_size (S : Finset (Fin n)) (hS : S.card = m) (k : ℕ) :
    (overlapLayer m k S).card ≤ m.choose k * (n-m).choose (m-k) := by
  let I := powersetCard k S ×ˢ powersetCard (m-k) (univ \ S)
  have ht : I.card = m.choose k * (n-m).choose (m-k) := by
    simp [I,card_product,card_powersetCard,card_sdiff (subset_univ S),hS]
  rw [← ht]
  let f := fun T : Finset (Fin n) => (S ∩ T,T \ S)
  have fg (T : Finset (Fin n)) : (f T).1 ∪ (f T).2 = T := by
    ext i
    simp [f]
    tauto
  apply card_le_card_of_injOn f
  · intro T hT
    obtain ⟨hm,hk⟩ := mem_filter.mp hT
    have he : T \ S = T \ (S ∩ T) := by ext; simp
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hk⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (by exact Subset.rfl),?_⟩⟩
    change (T \ S).card = m-k
    rw [he,card_sdiff inter_subset_right,hk,(mem_powersetCard.mp hm).2]
  · intro T _ U _ h
    exact (fg T).symm.trans ((congrArg (fun x => x.1 ∪ x.2) h).trans (fg U))

def edgePoly (n d : ℕ) := ((n:ℝ)*d+1)^4 * exp (4*(1+Real.log ((n:ℝ)*d)))
def anchorRate (d : ℕ) (p t : ℝ) := (d:ℝ)*pairCorrection p t - overlapCost p t
def anchorPoly (n d : ℕ) := edgePoly n d * exp (6*(1+Real.log n))
def marginal (n d m : ℕ) := (((d*(n-m)).factorial:ℝ) * (n*d/2).factorial * 2^(d*m)) /
        (((n*d/2-d*m).factorial:ℝ)*(n*d).factorial)

theorem overlap_row (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hm : 2*m < n)
    (S : Finset (Fin n)) (hS : S.card = m) (hk : k ≤ m) :
    (∑ T ∈ overlapLayer m k S, uniformFunctionPairingProb n d (jointAnchor S T)) ≤
      anchorPoly n d * exp ((n:ℝ)*anchorRate d (m/n) (k/n)) *
      ((n.choose m:ℝ)*marginal n d m^2) := by
  let C := edgePoly n d * exp ((n:ℝ)*d*pairCorrection (m/n) (k/n)) * marginal n d m^2
  have hc : 0 ≤ C := by unfold C edgePoly; positivity
  have hrow (T : Finset (Fin n)) (ht : T ∈ overlapLayer m k S) :
      uniformFunctionPairingProb n d (jointAnchor S T) ≤ C := by
    obtain ⟨ht',hk'⟩ := mem_filter.mp ht
    have hh := joint_relative hn hd he S T (((mem_powersetCard.mp ht').2).trans hS.symm)
      (by rwa [hS])
    dsimp only at hh
    rw [avoid_probability_exact S he (by rw [hS]; omega),hS,hk'] at hh
    exact hh
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hsize := Nat.cast_le (α:=ℝ) |>.mpr (overlap_size S hS k)
  rw [Nat.cast_mul] at hsize
  refine (mul_le_mul_of_nonneg_right (hsize.trans (overlap_count hn hm.le hk)) hc).trans_eq ?_
  unfold C anchorPoly anchorRate
  rw [mul_sub (n:ℝ),exp_sub,exp_sub,mul_assoc (n:ℝ) (d:ℝ)]
  ring
end
end Transition.Relaxed
