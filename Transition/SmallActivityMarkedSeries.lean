import Transition.SmallActivityLost
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part

theorem level_step (hw : 0 < W) {k l : ℤ} (h : k < l) :
    level W k ^ 2 ≤ exp (-2*W) * level W l ^ 2 := by
  have hkl : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
  simp only [level,sq,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hkl hw.le]

theorem geometric (hw : 0 < W) (S : Finset ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ∈ S, level W k ^ 2 ≤ B) :
    (1-exp (-2*W)) * (∑ k ∈ S, level W k ^ 2) ≤ B := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let m := S.max' hs
      have hm : m ∈ S := S.max'_mem hs
      have hle (k) (hk : k ∈ S.erase m) :
          level W k ^ 2 ≤ exp (-2*W) * level W m ^ 2 :=
        level_step W hw (lt_of_le_of_ne (S.le_max' _ (mem_erase.mp hk).2) (mem_erase.mp hk).1)
      have hh := ih (S.erase m) (erase_ssubset hm) _ (by positivity) hle
      rw [← add_sum_erase _ _ hm]
      linarith [hb m hm]
    simp [not_nonempty_iff_eq_empty.mp hs,hB]

variable (R : ℕ) (α : ℝ)
theorem label_nonneg (hu : ∀ i, 0 < u i) (X : State G) (i : Fin n) :
    0 ≤ labelMean G u g (ball G R) i X := by
  unfold labelMean condSq
  exact div_nonneg (sum_nonneg fun Y _ => mul_nonneg (hardCore_pos G u hu Y).le
    (sq_nonneg _)) (sum_nonneg fun Y _ => (hardCore_pos G u hu Y).le)

theorem marked_sum (hw : 0 < W) (ha : 0 < α) (hu : ∀ i, 0 < u i)
    (X : State G) (S : Finset ℤ) :
    α * (1-exp (-2*W)) * (∑ k ∈ S, (level W k)^2 * (marks G u g W R α k X).card) ≤
      ∑ i, labelMean G u g (ball G R) i X := by
  have he (k) : (level W k)^2 * (marks G u g W R α k X).card =
      ∑ i, if i ∈ marks G u g W R α k X then (level W k)^2 else 0 := by
    rw [← sum_filter,filter_univ_mem,sum_const,nsmul_eq_mul,mul_comm]
  simp only [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,mul_assoc,mul_comm α,← le_div_iff₀ ha]
  apply geometric W hw _ _ (div_nonneg (label_nonneg G u g R hu X i) ha.le)
  intro k hk
  rw [le_div_iff₀ ha,mul_comm]
  exact (mem_filter.mp (mem_filter.mp hk).2).2
end
end Transition.Amp
#print axioms Transition.Amp.marked_sum
