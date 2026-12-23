import Transition.EscapeDeath
import P8Hardcore.Bochner

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical P8Hardcore
variable {n d : ℕ}

def vacant (X : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ X then 0 else 1

theorem vacant_bound (X : Finset (Fin n)) (i : Fin n) : |vacant X i| ≤ 1 := by
  unfold vacant; split <;> norm_num

theorem split_product (E : Finset (Fin n)) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∃ c : Fin n → Finset (Fin n) → ℝ, (∀ i X, |c i X| ≤ 1) ∧
      ∀ X : Finset (Fin n), (∏ i ∈ E, vacant X i) - ρ^E.card =
        ∑ i ∈ E, (vacant X i - ρ) * c i (X.erase i) := by
  induction E using Finset.induction with
  | empty => exact ⟨fun _ _ => 0,by simp,by simp⟩
  | @insert i E hi ih =>
    obtain ⟨c,hc,he⟩ := ih
    let a := fun j X => if j=i then ρ^E.card else vacant X i * c j X
    refine ⟨a,?_,?_⟩
    · intro j X
      unfold a
      split
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hρ
      · rw [abs_mul]
        exact mul_le_one₀ (vacant_bound _ _) (abs_nonneg _) (hc j X)
    · intro X
      rw [prod_insert hi,card_insert_of_not_mem hi,pow_succ,sum_insert hi]
      have hh : (∑ j ∈ E, (vacant X j - ρ) * a j (X.erase j)) =
          vacant X i * ∑ j ∈ E, (vacant X j - ρ) * c j (X.erase j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
        have hm : i ∈ X.erase j ↔ i ∈ X := ⟨fun h => (mem_erase.mp h).2,
          fun h => mem_erase.mpr ⟨hji.symm,h⟩⟩
        simp only [a,if_neg hji,vacant,hm]
        ring
      rw [hh,← he]
      simp only [a,if_true]
      ring

variable (G : Graph n) (S B : Finset (Fin n))

def freeAdj (v : Fin n) := (classSet G S B 0).filter fun u => G.Adj v u

theorem free_iff (i : Fin n) :
    i ∈ classSet G S B 0 ↔ i ∈ S ∧ ∀ j ∈ B, ¬G.Adj i j := by
  simp [classSet,filter_eq_empty_iff]

theorem active_free (X : State G) {i : Fin n} (hi : i ∈ S) (hX : i ∈ X.val) :
    i ∈ classSet G S (X.val \ S) 0 := by
  refine (free_iff _ _ _ _).mpr ⟨hi,?_⟩
  intro j hj ha
  exact X.property hX (mem_sdiff.mp hj).1 ha.ne ha

theorem available_free (hS : G.IsIndepSet (S : Set (Fin n))) (X : State G)
    {i : Fin n} (hi : i ∈ classSet G S (X.val \ S) 0) :
    Available G X i ↔ i ∉ X.val := by
  obtain ⟨hs,hb⟩ := (free_iff _ _ _ _).mp hi
  rw [available_iff_neighbors]
  exact and_iff_left (fun j hj ha => by
    by_cases h : j ∈ S
    · exact hS hs h ha.ne ha
    · exact hb j (mem_sdiff.mpr ⟨hj,h⟩) ha)

theorem candidate_iff (v : Fin n) :
    v ∈ candidates G S true B ↔ v ∉ B ∧ v ∉ S ∧ ∀ u ∈ B, ¬G.Adj v u := by
  simp only [candidates,mem_filter,mem_univ,true_and]
  simp only [forall_const]
  exact and_congr_right fun _ => and_congr_right fun _ => by
    simp only [SimpleGraph.adj_comm]

theorem available_candidate (X : State G) (v : Fin n) :
    (Available G X v ∧ v ∉ S) ↔
    (v ∈ candidates G S true (X.val \ S) ∧ ∀ i ∈ freeAdj G S (X.val \ S) v, i ∉ X.val) := by
  rw [candidate_iff,available_iff_neighbors]
  constructor
  · rintro ⟨⟨hv,h⟩,hs⟩
    exact ⟨⟨fun hm => hv (mem_sdiff.mp hm).1,hs,fun u hu => h u (mem_sdiff.mp hu).1⟩,
      fun i hi hi' => h i hi' (mem_filter.mp hi).2⟩
  · rintro ⟨⟨hb,hs,h⟩,ha⟩
    refine ⟨⟨fun hv => hb (mem_sdiff.mpr ⟨hv,hs⟩),?_⟩,hs⟩
    intro i hi hadj
    by_cases hS : i ∈ S
    · exact ha i (mem_filter.mpr ⟨active_free G S X hS hi,hadj⟩) hi
    · exact h i (mem_sdiff.mpr ⟨hi,hS⟩) hadj

theorem vacant_indicator (E X : Finset (Fin n)) :
    (∏ i ∈ E, vacant X i) = if ∀ i ∈ E, i ∉ X then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => if_neg (h i hi)
  · push_neg at h
    obtain ⟨i,hi,hX⟩ := h
    exact prod_eq_zero hi (if_pos hX)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.split_product
#print axioms Transition.EscapeMarks.available_candidate
