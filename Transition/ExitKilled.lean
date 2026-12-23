import Transition.RootSpec
import Transition.RelaxedKernel
import Transition.SmallActivityBridge

namespace Transition.ExitPath
open P8Hardcore Finset Real Relaxed
noncomputable section
open Classical
variable {n : ℕ} [NeZero n] (G : Graph n) (d : ℕ) (S : State G) {z : ℝ}

theorem heat_kernel (hz : 0 < z) : IsKernel (heatBath G z) := by
  rw [← bath_eq_heatBath G hz]
  exact scan_kernel (fun _ => hz) _

theorem stay_unit (hz : 0 < z) (t : ℕ) (X : State G) :
    0 ≤ stay G d z S t X ∧ stay G d z S t X ≤ 1 := by
  have hk := heat_kernel G hz
  induction t generalizing X with
  | zero => rw [stay]; split <;> simp
  | succ t ih =>
    rw [stay]
    split
    · exact ⟨sum_nonneg fun y _ => mul_nonneg (hk.1 X y) (ih y).1,
        (sum_le_sum fun y _ => mul_le_of_le_one_right (hk.1 X y) (ih y).2).trans_eq (hk.2 X)⟩
    · simp

theorem stay_decreasing (hz : 0 < z) (t : ℕ) (X : State G) :
    stay G d z S (t+1) X ≤ stay G d z S t X := by
  induction t generalizing X with
  | zero =>
    rw [stay,stay]
    split
    · next h =>
      have hu := (stay_unit G d S hz 1 X).2
      rw [stay,if_pos h] at hu
      exact hu
    · exact le_rfl
  | succ t ih =>
    rw [stay,stay]
    split
    · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) ((heat_kernel G hz).1 X y)
    · exact le_rfl

theorem stay_out (z : ℝ) (t : ℕ) (X : State G) (hx : ¬ inRegion G d S X) :
    stay G d z S t X = 0 := by
  cases t <;> rw [stay,if_neg hx]

/-- Pointwise monotonicity of survival suffices for this L² bound. -/
theorem stay_decay (hz : 0 < z) {γ : ℝ}
    (hd : ∀ f, (∀ X, ¬ inRegion G d S X → f X = 0) →
      γ * normSq (law G z) f ≤ dirichlet (law G z) (heatBath G z) f) (t : ℕ) :
    normSq (law G z) (stay G d z S t) ≤ exp (-γ * t) := by
  have hμ (X) : 0 < law G z X := hardCore_pos G _ (fun _ => hz) X
  induction t with
  | zero =>
    rw [Nat.cast_zero,mul_zero,exp_zero]
    have hsum : ∑ X, law G z X = 1 := by
      have he := congrArg (fun a : Fintype (State G) => ∑ X ∈ @Finset.univ _ a, law G z X)
        (Small.stateFintype_eq G)
      exact he.trans (hardCore_sum G (fun _ => z) (fun _ => hz.le))
    refine le_trans ?_ hsum.le
    unfold normSq mean
    refine sum_le_sum fun X _ => mul_le_of_le_one_right (hμ X).le ?_
    simp only [stay]
    split <;> norm_num
  | succ t ih =>
    let f := stay G d z S t
    have hstep : normSq (law G z) (stay G d z S (t+1)) ≤
        normSq (law G z) f - dirichlet (law G z) (heatBath G z) f := by
      rw [normSq,normSq,mean,mean,dirichlet,mean,← sum_sub_distrib]
      refine sum_le_sum fun X _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hμ X).le
      have hm := mul_le_mul_of_nonneg_right (stay_decreasing G d S hz t X)
        (stay_unit G d S hz (t+1) X).1
      by_cases hx : inRegion G d S X
      · rw [stay,if_pos hx] at hm ⊢
        unfold f
        linarith
      · rw [stay_out G d S z (t+1) X hx,show f X = 0 from stay_out G d S z _ X hx]
        simp
    have hn : 0 ≤ normSq (law G z) f := by
      unfold normSq mean
      exact sum_nonneg fun X _ => mul_nonneg (hμ X).le (sq_nonneg (f X))
    have hdir := hd f (stay_out G d S z t)
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-γ)) hn
    rw [Nat.cast_succ,mul_add,mul_one,exp_add]
    exact hstep.trans ((show normSq (law G z) f - dirichlet (law G z) (heatBath G z) f ≤
      normSq (law G z) f * exp (-γ) by linarith).trans
      (mul_le_mul_of_nonneg_right ih (exp_nonneg _)))

theorem stay_point (hz : 0 < z) {γ : ℝ}
    (hd : ∀ f, (∀ X, ¬ inRegion G d S X → f X = 0) →
      γ * normSq (law G z) f ≤ dirichlet (law G z) (heatBath G z) f) (t : ℕ) (X : State G) :
    law G z X * stay G d z S t X ^ 2 ≤ exp (-γ * t) :=
  le_trans (single_le_sum (f:=fun Y => law G z Y * stay G d z S t Y ^ 2)
    (fun Y _ => mul_nonneg (hardCore_pos _ _ (fun _ => hz) Y).le (sq_nonneg _)) (mem_univ X))
    (stay_decay G d S hz hd t)
end
end Transition.ExitPath
