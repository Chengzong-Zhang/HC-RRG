import Transition.RateCut
import P8Hardcore.BernoulliSample

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical
variable {n : ℕ}

theorem rate_pair_moment (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset,
      if i ∈ S ∧ j ∈ S then bernoulliWeight univ r S else 0) = r i*r j := by
  let g (k : Fin n) := if k = i ∨ k = j then (0:ℝ) else 1-r k
  calc
    _ = ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (∏ k ∈ S, r k) * ∏ k ∈ univ \ S, g k := by
      apply sum_congr rfl
      intro S _
      split
      · rename_i hs
        unfold bernoulliWeight
        congr 1
        apply prod_congr
        · ext k
          simp
        intro k hk
        have hn := (mem_sdiff.mp hk).2
        exact (if_neg (show ¬(k = i ∨ k = j) by
          rintro (rfl|rfl); exact hn hs.1; exact hn hs.2)).symm
      · rename_i hs
        have he : ∏ k ∈ univ \ S, g k = 0 := by
          by_cases hi : i ∈ S
          · exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ j,fun h => hs ⟨hi,h⟩⟩) (by simp [g])
          · exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hi⟩) (by simp [g])
        rw [he,mul_zero]
    _ = ∏ k, (r k+g k) := (prod_add r g univ).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _
        (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
      have he : (∏ k ∈ (univ.erase i).erase j, (r k+g k)) = 1 := by
        apply prod_eq_one
        intro k hk
        obtain ⟨ha,hb⟩ := mem_erase.mp hk
        simp [g,ha,(mem_erase.mp hb).1]
      simp [he,g]

theorem rate_size_moment (r : Fin n → ℝ) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset, bernoulliWeight univ r S*S.card) = ∑ i, r i := by
  have ha (S : Finset (Fin n)) : (S.card:ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by simp
  simp only [ha,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  refine Eq.trans ?_ (bernoulli_selected_probability univ r i (mem_univ _))
  apply sum_congr rfl
  intro S _
  split_ifs <;> rfl

theorem rate_cut_moment (G : Graph n) (r : Fin n → ℝ) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset, bernoulliWeight univ r S*cutCount G S S) =
      ∑ i, r i*rateAdj G r i := by
  have hc (S : Finset (Fin n)) : cutCount G S S =
      ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then adjacencyEntry G i j else 0 := by
    have ht (i : Fin n) : (∑ j, if i ∈ S ∧ j ∈ S then adjacencyEntry G i j else 0) =
        if i ∈ S then ∑ j ∈ S, adjacencyEntry G i j else 0 := by
      by_cases hi : i ∈ S <;> simp [hi,← sum_filter]
    simp [ht,cutCount,← sum_filter]
  simp only [hc,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,rateAdj,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [adjacencyEntry]
  have hh := congrArg (· * adjacencyEntry G i j) (rate_pair_moment r hij)
  simp only [sum_mul,ite_mul,zero_mul] at hh
  simp only [mul_ite,mul_zero]
  rw [hh]
  ring

end
end Transition
#print axioms Transition.rate_cut_moment
