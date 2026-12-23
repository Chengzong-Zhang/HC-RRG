import Transition.EscapeRow

namespace Transition.EscapeMarks
noncomputable section
open Classical Finset Real P8Hardcore
variable {d n : ℕ} (G : Graph n) (S B : Finset (Fin n))

theorem class_move (hG : ∀ i, (G.neighborSet i).ncard ≤ d)
    (v : Fin n) (i : ℕ) :
    |((classSet G S (B.erase v) i).card:ℝ) - (classSet G S B i).card| ≤ d := by
  unfold classSet
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ S, if G.Adj v u then (1:ℝ) else 0 := by
      refine sum_le_sum fun u _ => ?_
      by_cases ha : G.Adj v u
      · rw [if_pos ha]
        split_ifs <;> norm_num
      · have hu : v ∉ B.filter (fun j => G.Adj u j) :=
          fun h => ha (mem_filter.mp h).2.symm
        rw [if_neg ha,filter_erase,erase_eq_of_not_mem hu,sub_self,abs_zero]
    _ ≤ _ := by
      rw [sum_boole]
      exact Nat.cast_le.mpr (nbr_bound G hG v _ (fun _ h => (mem_filter.mp h).2))

theorem data_move (hG : ∀ i, (G.neighborSet i).ncard ≤ d)
    (hd : 0 < d) (hn : 0 < n) (v : Fin n) (hv : v ∈ B) (w : ℝ) :
    dist (data G S (B.erase v) w d) (data G S B w d) ≤ d/N n d := by
  have hN : 0 < N n d := by unfold N; positivity
  have hb : |((B.erase v).card:ℝ) - B.card| ≤ d := by
    have hc : ((B.erase v).card:ℝ)+1 = B.card := by exact_mod_cast card_erase_add_one hv
    rw [show ((B.erase v).card:ℝ) - B.card = -1 by linarith,abs_neg,abs_one]
    exact_mod_cast hd
  simp only [data,Prod.dist_eq,dist_self,max_le_iff]
  refine ⟨by positivity,by positivity,by positivity,?_,(dist_pi_le_iff (by positivity)).mpr ?_⟩
  · rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right hb hN.le
  · intro j
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (class_move G S B hG v j.val) hN.le

def markTest (j : Probe d) (v : Fin n) := max (payoff j (counts G S B v)) 0

theorem markTest_bounds (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (j : Probe d)
    (v : Fin n) : 0 ≤ markTest G S B j v ∧ markTest G S B j v ≤ limitScore d := by
  have hc (i : ℕ) : counts G S B v i ≤ d := Nat.cast_le.mpr
    (nbr_bound G hG v _ (fun _ h => (mem_filter.mp h).2))
  have hp : 1 ≤ limitScore d := le_add_of_nonneg_right (by positivity)
  refine ⟨le_max_right _ _,max_le ?_ (zero_le_one.trans hp)⟩
  rcases j with _|(_|i)
  · exact hp
  · unfold payoff weightedExcess
    have hh := sum_le_sum (s:=range (K d)) fun i _ =>
      (div_le_self (show 0 ≤ counts G S B v i from Nat.cast_nonneg _)
        (by simp : (1:ℝ) ≤ i+1)).trans (hc i)
    rw [sum_const,card_range,nsmul_eq_mul] at hh
    unfold limitScore
    linarith
  · have hi : (1:ℝ) ≤ K d := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    exact (hc _).trans (by unfold limitScore; linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) d)])

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.data_move
#print axioms Transition.EscapeMarks.markTest_bounds
