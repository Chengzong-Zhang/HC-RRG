import Transition.EscapeMarksRoot

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ} (G : P8Hardcore.Graph n) (S B : Finset (Fin n))

def exteriorHits (u : Fin n) := (B.filter (fun v => G.Adj u v)).card

def heavy (d : ℕ) := S.filter (fun u => K d < exteriorHits G B u)

theorem after_erase {v u : Fin n} (hv : v ∈ B) (ha : G.Adj v u) :
    exteriorHits G (B.erase v) u+1 = exteriorHits G B u := by
  unfold exteriorHits
  rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨hv,ha.symm⟩)]

theorem reverse_count {v : Fin n} (hv : v ∈ B) (i : ℕ) :
    counts G S (B.erase v) v i = counts G S B v (i+1) := by
  unfold counts classSet
  apply congrArg (fun A : Finset (Fin n) => (A.card:ℝ))
  ext u
  simp only [mem_filter]
  by_cases ha : G.Adj v u
  · have hh := after_erase G B hv ha
    unfold exteriorHits at hh
    simp only [ha,and_true,← hh,Nat.add_right_cancel_iff]
  · simp [ha]

theorem deaths_single (i : ℕ) :
    (∑ v ∈ B, counts G S (B.erase v) v i) =
      ((i:ℝ)+1)*(classSet G S B (i+1)).card := by
  rw [sum_congr rfl (fun v hv => reverse_count G S B hv i)]
  unfold counts
  simp_rw [← sum_boole]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro u hu
  have he := (mem_filter.mp hu).2
  rw [sum_boole,show (B.filter (fun v => G.Adj v u)) = B.filter (fun v => G.Adj u v) by
    ext v; simp only [mem_filter,SimpleGraph.adj_comm]]
  rw [he,Nat.cast_add,Nat.cast_one]

theorem class_partition (A : Finset (Fin n)) :
    (∑ i ∈ range (K d), ((A.filter (fun u => exteriorHits G B u = i+1)).card:ℝ)) =
      ((A.filter fun u => 0 < exteriorHits G B u ∧ exteriorHits G B u ≤ K d).card:ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases h : 0 < exteriorHits G B u ∧ exteriorHits G B u ≤ K d
  · let j := exteriorHits G B u - 1
    rw [sum_eq_single_of_mem j (mem_range.mpr (by unfold j; omega)),if_pos h,
      if_pos (by unfold j; omega)]
    intro i _ hi
    exact if_neg (by unfold j at hi; omega)
  · rw [if_neg h]
    exact sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)

theorem classes_sum :
    (∑ i ∈ range (K d), ((classSet G S B (i+1)).card:ℝ)) =
      S.card-((classSet G S B 0).card:ℝ)-(heavy G S B d).card := by
  unfold classSet
  change (∑ i ∈ range (K d), ((S.filter (fun u => exteriorHits G B u = i+1)).card:ℝ)) = _
  rw [class_partition G B]
  unfold heavy
  change _ = (S.card:ℝ)-((S.filter (fun u => exteriorHits G B u = 0)).card:ℝ)-_
  simp_rw [← sum_boole]
  conv_rhs => lhs; lhs; rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  split_ifs <;> norm_num
  all_goals omega

theorem deaths_raw :
    (∑ v ∈ B, weightedExcess d (counts G S (B.erase v) v)) =
      S.card-((classSet G S B 0).card:ℝ)-(heavy G S B d).card-3*B.card := by
  unfold weightedExcess
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_comm,mul_comm (B.card:ℝ),← classes_sum]
  apply congrArg (fun t => t - 3*(B.card:ℝ))
  apply sum_congr rfl
  intro i _
  rw [← sum_div,deaths_single,mul_div_cancel_left₀ _ (by positivity)]

theorem class_neighbors {v : Fin n} (hv : v ∈ B) :
    (∑ i ∈ range (K d), counts G S (B.erase v) v i) =
      (((S \ heavy G S B d).filter (fun u => G.Adj v u)).card:ℝ) := by
  simp_rw [reverse_count G S B hv]
  calc
    _ = ∑ i ∈ range (K d),
        (((S.filter fun u => G.Adj v u).filter fun u => exteriorHits G B u = i+1).card:ℝ) := by
      apply sum_congr rfl
      intro i _
      unfold counts classSet exteriorHits
      rw [filter_filter,filter_filter]
      simp only [and_comm]
    _ = _ := by
      rw [class_partition G B]
      apply congrArg (fun A : Finset (Fin n) => (A.card:ℝ))
      ext u
      simp only [mem_filter,mem_sdiff,heavy]
      by_cases ha : G.Adj v u
      · have hh : 0 < exteriorHits G B u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,ha.symm⟩⟩
        simp [ha,hh]
        exact fun hu => Or.inl hu
      · simp [ha]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.deaths_single
#print axioms Transition.EscapeMarks.deaths_raw
#print axioms Transition.EscapeMarks.class_neighbors
