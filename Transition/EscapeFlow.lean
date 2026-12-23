import Transition.EscapeCorrection

namespace Transition.EscapeMarks
noncomputable section
open Finset Classical P8Hardcore
variable {n d : ℕ} (G : Graph n) (S : Finset (Fin n)) (w : ℝ)
    (T : Finset (Fin n) → Fin n → ℝ)

def outside (i : Fin n) (X : State G) :=
  if i ∈ S then 0 else T ((X.val \ S).erase i) i

def scoreFlow (hw : 0 ≤ w) (i : Fin n) (X : State G) :=
  outside G S T i X + w * inside G S w hw T i X

def deaths (B : Finset (Fin n)) := ∑ v ∈ B, T (B.erase v) v
def births (B : Finset (Fin n)) :=
  ∑ v ∈ candidates G S true B, T B v * rho w^(freeAdj G S B v).card

theorem outside_edge (i : Fin n) (X : State G) :
    signedEdge G w (outside G S T) i X =
      (if i ∈ X.val \ S then T ((X.val \ S).erase i) i else 0) -
      w*(if i ∈ candidates G S true (X.val \ S) then T (X.val \ S) i *
        (∏ j ∈ freeAdj G S (X.val \ S) i, vacant X.val j) else 0) := by
  unfold signedEdge
  congr 1
  · simp only [outside,mem_sdiff]
    split_ifs <;> first | rfl | tauto
  · rw [vacant_indicator]
    have hh := available_candidate G S X i
    by_cases hi : Available G X i
    · have he : ((insertState G X i hi).val \ S).erase i = X.val \ S := by
        ext j
        by_cases h : j=i <;> simp [insertState,h,hi.1]
      simp only [dif_pos hi,outside,he]
      split_ifs <;> first | ring1 | tauto
    · rw [dif_neg hi]
      split_ifs <;> first | ring1 | tauto

theorem score_flow_sum (hw : 0 ≤ w) (hS : G.IsIndepSet (S : Set (Fin n))) (X : State G) :
    (∑ i, signedEdge G w (scoreFlow G S w T hw) i X) =
      deaths T (X.val \ S) - w*births G S w T (X.val \ S) := by
  let B := X.val \ S
  have he (i : Fin n) : signedEdge G w (scoreFlow G S w T hw) i X =
      signedEdge G w (outside G S T) i X + w*signedEdge G w (inside G S w hw T) i X := by
    unfold signedEdge scoreFlow
    split_ifs <;> ring
  simp_rw [he,outside_edge,inside_edge G S w hS hw T]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,
    correction_sum G S B w hw T X.val]
  unfold births deaths
  simp only [mul_sub,sum_sub_distrib]
  ring

theorem score_flow_bound (hw : 0 ≤ w) (hu : w ≤ 1.05)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ U v, |T U v| ≤ M)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (i : Fin n) (X : State G) :
    |scoreFlow G S w T hw i X| ≤ (1+2*d)*M := by
  have h₁ : |outside G S T i X| ≤ M := by
    unfold outside
    split
    · simpa using hM
    · exact ht _ _
  have h₂ : |inside G S w hw T i X| ≤ (d:ℝ)*M := by
    unfold inside
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (rho_bound _ hw)).trans
      (correction_bound G S _ w hw T hM ht hG _ _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw]
  exact (add_le_add h₁ (mul_le_mul (by linarith : w ≤ 2) h₂
    (abs_nonneg _) (by norm_num))).trans_eq (by ring)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.score_flow_sum
