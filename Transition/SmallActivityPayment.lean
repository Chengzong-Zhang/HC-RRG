import Transition.SmallActivityMarginal
import Transition.SmallActivityReserve
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
  (i j : V) {S : Finset V}

def credit (b : V → ℝ) (k : V) := prob G u k * (b k)^2 / reserve (prob G u k) (u k)

theorem credit_bounds (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2) (b : V → ℝ) (k : V) :
    11 * (prob G u k * (b k)^2) ≤ credit G u b k ∧
    credit G u b k ≤ 100 * (prob G u k * (b k)^2) := by
  have hp := prob_nonneg G u k hu
  obtain ⟨ha,hb⟩ := reserve_bounds hp (vacancy G u k hu) (prob_le G u k hu) (hu k) (hx k)
  have hpos : 0 < reserve (prob G u k) (u k) := by linarith
  have hw := mul_nonneg hp (sq_nonneg (b k))
  unfold credit
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hb hw,hw]
  · linarith only [mul_le_mul_of_nonneg_left ha hw]

theorem leaf_payment (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (hx : ∀ k, u k ≤ 2) (b : V → ℝ) :
    (∑ k, credit G (prune u i j) (shifted u i j b) k)
      + prob G u i * (1 - theta u i) * (b i)^2 ≤ ∑ k, credit G u b k := by
  let v := prune u i j
  let c := shifted u i j b
  let r := prob G u i * (b i)^2
  have hr : 0 ≤ r := mul_nonneg (prob_nonneg G u i hu) (sq_nonneg _)
  have hi : credit G v c i = 0 := by
    have hp := prob_le G v i (prune_nonneg u i j hu)
    have h0 : prob G v i = 0 := le_antisymm (by simpa [v,prune] using hp)
      (prob_nonneg G v i (prune_nonneg u i j hu))
    simp [credit,h0]
  have ht : 0 ≤ theta u i := div_nonneg (hu i) (by linarith [hu i])
  let A := (univ : Finset V).erase i
  have he (k : V) (hk : k ∈ A) :
      credit G v c k ≤ credit G u b k + (if k = j then 10*r else 0) := by
    have hki := ne_of_mem_erase hk
    have hp := leaf_other G u i j hl hu hs hki
    by_cases hj : k = j
    · subst k
      have hpi := leaf_prob G u i j hl hu hs
      rw [← hp] at hpi
      unfold credit
      rw [← hp,if_pos rfl]
      dsimp [c,shifted,v,prune,r]
      simp only [if_neg hki,if_true,hpi,theta]
      rw [← mul_assoc (10:ℝ)]
      exact reserve_compare (prob_nonneg G u j hu) (vacancy G u j hu) (prob_le G u j hu)
        (hu j) (hx j) (hu i) (b j) (b i)
    · unfold credit
      rw [← hp]
      simp [c,v,shifted,prune,hki,hj]
  have hsum := sum_le_sum he
  rw [sum_add_distrib,sum_ite_eq'] at hsum
  have hj' : (if j ∈ A then 10*r else 0) ≤ 10*r := by split <;> linarith
  have hc : 11*r ≤ credit G u b i := (credit_bounds G u hu hx b i).1
  change (∑ k, credit G v c k) + _ ≤ _
  rw [← sum_erase_add _ (credit G v c) (mem_univ i),hi,add_zero,
      ← sum_erase_add _ (credit G u b) (mem_univ i)]
  change (∑ k ∈ A, credit G v c k) + _ ≤ (∑ k ∈ A, credit G u b k) + _
  have hh : prob G u i * (1 - theta u i) * (b i)^2 ≤ r := by
    dsimp [r] at *
    linarith only [mul_nonneg hr ht]
  linarith only [hsum,hj',hc,hh]

end
end Transition.Local
#print axioms Transition.Local.leaf_payment
