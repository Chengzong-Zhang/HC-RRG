import Transition.SmallActivityBands
import Transition.SmallActivityFreeze
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part
variable (R : ℕ) (α : ℝ)

def marks (k : ℤ) := marked G u g (α * (level W k)^2) R

def lost (k : ℤ) (X : State G) :=
  ∑ i, if i ∉ marks G u g W R α k X then u i * (band G u g W k i X)^2 else 0

theorem level_lost (hw : 0 < W) (hu : ∀ i, 0 < u i) (ha : 0 < α)
    (i : Fin n) (X : State G) :
    (∑ k ∈ active G u g W, if i ∉ marks G u g W R α k X then
        u i * (band G u g W k i X)^2 else 0) ≤
      if labelMean G u g (ball G R) i X < α * (u i * (g i X)^2)
      then u i * (g i X)^2 else 0 := by
  split
  · rw [← band_sq G u g W i X,mul_sum]
    refine sum_le_sum fun k _ => ?_
    split
    · rfl
    exact mul_nonneg (hu i).le (sq_nonneg _)
  next h =>
    refine le_of_eq (sum_eq_zero fun k _ => ?_)
    by_cases hk : band G u g W k i X = 0
    · simp [hk]
    have hi : i ∈ marks G u g W R α k X := mem_filter.mpr ⟨mem_univ _,
      (mul_le_mul_of_nonneg_left (field_level G u g W hw hu hk).1 ha.le).trans (le_of_not_gt h)⟩
    simp [hi]

theorem all_lost (hw : 0 < W) (hu : ∀ i, 0 < u i) (ha : 0 < α) :
    (∑ k ∈ active G u g W, mean (hardCore G u) (lost G u g W R α k)) ≤
      tailMass G u g (ball G R) α := by
  unfold tailMass mean lost
  rw [sum_comm,sum_comm (s:=univ) (t:=univ)]
  refine sum_le_sum fun X _ => ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  rw [sum_comm]
  exact sum_le_sum fun i _ => level_lost G u g W R α hw hu ha i X

theorem lost_marked (k : ℤ) (X : State G) :
    (∑ i ∈ marks G u g W R α k X, u i * (band G u g W k i X)^2) +
       lost G u g W R α k X = ∑ i, u i * (band G u g W k i X)^2 := by
  unfold lost
  rw [← sum_filter,← sum_filter_add_sum_filter_not (s:=univ)
    (p:=fun i => i ∈ marks G u g W R α k X) (f:=fun i => u i * (band G u g W k i X)^2)]
  simp
end
end Transition.Amp
#print axioms Transition.Amp.all_lost
