import Transition.GeometryVacancyFineNearCrop
import Transition.GeometryVacancyFineNearUniform
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {x y : Fin n → ℝ}
theorem avg_mono (d : ℕ) (h : ∀ i, x i ≤ y i) : avg d x ≤ avg d y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by unfold N; positivity)
theorem avg_add (d : ℕ) (x y : Fin n → ℝ) :
    avg d (fun i => x i + y i) = avg d x + avg d y := by
  rw [avg,avg,avg,sum_add_distrib,add_div]
theorem avg_mul (d : ℕ) (a : ℝ) (x : Fin n → ℝ) :
    avg d (fun i => a*x i) = a*avg d x := by rw [avg,avg,← mul_sum,mul_div_assoc]

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem m_square :
    avg d (fun i => (Field.low (· ∈ H) p i)^2) ≤ power d (-0.489) := by
  let x := Field.low (· ∈ H) p
  let y := crop d G H p
  let D := power d (-0.245)
  have h₁ (i) : (x i)^2 ≤ 2*(y i)^2 + if bad d G p i then D^2 else 0 := by
    by_cases hi : i ∈ H
    · rw [show x i = 0 from if_pos hi]
      rw [zero_pow (by decide : 2 ≠ 0)]
      split <;> positivity
    by_cases hb : bad d G p i
    · rw [if_pos hb]
      exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (W.m_bounds i).1 (W.m_bounds i).2 _)
    rw [if_neg hb,add_zero,show x i = p i from if_neg hi]
    have hh := (W.above hi hb).trans (mul_le_mul_of_nonneg_right W.e.bounded (W.R_bounds i).1)
    change p i ≤ 1.05*y i at hh
    linarith only [pow_le_pow_left₀ (W.e.sites i).1.le hh 2,sq_nonneg (y i)]
  have h₂ := avg_mono d h₁
  rw [avg_add,avg_mul] at h₂
  have h₃ := W.exceptional_cost (sq_nonneg D)
  have h₄ : D^2 = power d (-0.490) := by
    unfold D
    rw [pow_two,W.q.prod,show (-0.245:ℝ)+ -0.245 = -0.490 by norm_num]
  rw [h₄] at h₃
  rw [h₄] at h₂
  refine h₂.trans ?_
  have h₅ := W.q.absorb (j:=4) (by decide) (by norm_num : (2:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.490-0.489)
  have h₆ := W.q.absorb (j:=0) (by decide) (by norm_num : (4:ℝ) ≤ 1000000000)
    (by norm_num : (0.0001:ℝ) ≤ 0.492-0.489)
  unfold y
  linarith only [h₃,h₅,h₆,W.crop_mean.2]

theorem admissible_m : admissible d (Field.low (· ∈ H) p) := by
  refine ⟨W.m_bounds,?_,W.m_square⟩
  rw [avg_mass]
  exact W.small_mass.2.trans (by nlinarith only [W.q.hl])

theorem crop_bound : avg d (crop d G H p) ≤ 3 := by
  have h := exp_le_exp.mpr (show -B d H p ≤ -L d+0.1 by linarith only [W.mass.1])
  rw [exp_add,exp_neg (L d),L,exp_log W.q.hp] at h
  have h₁ := mul_le_mul_of_nonneg_left h W.q.hp.le
  rw [← mul_assoc,mul_inv_cancel₀ W.q.hp.ne',one_mul] at h₁
  have h₂ : exp 0.1 ≤ 2 := by
    have h₃ := add_one_le_exp (-0.1)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h₃
    linarith 
  linarith only [h₁,h₂,(abs_le.mp W.crop_mean.1).2,W.q.pay (by norm_num : (0.0001:ℝ) ≤ 0.243)]

end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.m_square
