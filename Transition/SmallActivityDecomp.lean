import Transition.SmallActivityFreeze
import Transition.SmallActivityAdjCost
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part
variable (A : Finset (Fin n)) (L : Fin n → Fin n) (X : State G)

def together (i j : Fin n) := i ∈ A ∧ j ∈ A ∧ L i = L j

theorem pair_flag (i j : Fin n) :
    (∑ B : Finset (Fin n), if i ∈ B ∧ j ∈ B then flag A L B else 0) =
      if together A L i j then 1 else 0 := by
  rw [sum_eq_single (block A L i)]
  · by_cases hi : i ∈ A
    · have h : selected A L (block A L i) := ⟨i,hi,rfl⟩
      simp [flag,block_self A L hi,h,together,block_mem,hi,eq_comm]
    simp [block,hi,together]
  · intro B _ hne
    by_cases hi : i ∈ B
    · simp [flag,hi,selected_iff A L hi,Ne.symm hne]
    simp [hi]
  simp

def blockK := ∑ B, flag A L B * kInside G B u g X
def pointK := ∑ i, ∑ j, polar G u g g X i j
def adjProd (i j : Fin n) := u i * u j * (g i X * g j X)
def removedCost (i j : Fin n) :=
  if G.Adj i j ∧ ¬ together A L i j then |adjProd G u g X i j| else 0

theorem inside_sum : blockK G u g A L X =
    ∑ i, ∑ j, if together A L i j then polar G u g g X i j else 0 := by
  have he (B : Finset (Fin n)) : flag A L B * kInside G B u g X =
      ∑ i, ∑ j, (if i ∈ B ∧ j ∈ B then flag A L B else 0) * polar G u g g X i j := by
    unfold kInside
    simp only [ite_and,ite_mul,zero_mul,mul_sum]
    rw [← filter_univ_mem B, sum_filter]
    simp only [filter_univ_mem]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [hi,← sum_filter]
  simp only [blockK,he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,pair_flag,ite_mul,one_mul,zero_mul]

theorem retained (hu : ∀ i, 0 < u i) :
    blockK G u g A L X ≤ pointK G u g X + ∑ i, ∑ j, removedCost G u g A L X i j := by
  rw [inside_sum,pointK,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases ht : together A L i j
  · simp [removedCost,ht]
  rw [if_neg ht]
  by_cases he : i = j
  · subst j
    have hp := hu i
    simp only [removedCost,SimpleGraph.irrefl,false_and,if_false,add_zero,polar,if_pos rfl,← sq]
    positivity
  by_cases ha : G.Adj i j
  · rw [polar,if_neg he,if_pos ha,removedCost,if_pos ⟨ha,ht⟩]
    exact neg_le_iff_add_nonneg.mp (neg_abs_le (adjProd G u g X i j))
  rw [polar,if_neg he,if_neg ha,removedCost,if_neg (fun h => ha h.1),add_zero,← sq]
  exact mul_nonneg (mul_nonneg (hu i).le (hu j).le) (sq_nonneg _)
end
end Transition.Amp
#print axioms Transition.Amp.retained
