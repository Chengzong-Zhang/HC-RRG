import Transition.RelaxedMesh
import Transition.FineIteration
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d j : ℕ}

theorem factorial_cost (j : ℕ) :
    0 ≤ Real.log j.factorial - j * Real.log j + j ∧
    Real.log j.factorial - j * Real.log j + j ≤ 1 + Real.log j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases hj : j = 0
    · subst j; norm_num
    have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Real.log_mul (by positivity) hf.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j:ℝ)+1 by positivity) hp)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hp (show 0 < (j:ℝ)+1 by positivity))
    rw [Real.log_div (by positivity) hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h1
    rw [Real.log_div hp.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h2
    constructor <;> linarith

theorem log_reference (hn : 0 < n) (hd : 0 < d)
    (S : Finset (Fin n)) (σ : Bool) (b s : ℝ) :
    (j:ℝ)*b + Real.log (refMass S σ j (N n d) (b - j / N n d)) - S.card*soft b -
      N n d * layerProfile d s (if σ then 1 else 0) (j / N n d) b =
    -(Real.log j.factorial - j * Real.log j + j) +
      ((S.card:ℝ) - N n d*s)*(soft (b-j/N n d)-soft b) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hN : 0 < N n d := div_pos hn' hd'
  have hf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [refMass,Fintype.card_fin,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) hf.ne',
    Real.log_pow,Real.log_exp,Real.log_pow,layerProfile]
  have he : (j:ℝ)*Real.log (j/N n d) = j*(Real.log j - Real.log (N n d)) := by
    by_cases h : j = 0
    · simp [h]
    rw [Real.log_div (by positivity) hN.ne']
  have hN' : Real.log (N n d) = Real.log n - L d := Real.log_div hn'.ne' hd'.ne'
  rw [hN'] at he
  have hs : (if σ then (j:ℝ)^2 else 0) = (if σ then (1:ℝ) else 0)*j^2 := by split <;> ring
  rw [hs]
  unfold soft
  have e1 : N n d * (j / N n d) = j := mul_div_cancel₀ _ hN.ne'
  have e2 : N n d * ((j:ℝ) / N n d)^2 = (j:ℝ)^2 / N n d := by
    rw [sq,← mul_assoc,e1,sq,mul_div_assoc]
  rw [mul_add (N n d),mul_sub (N n d),mul_add (N n d),← mul_assoc,e1,
    ← mul_assoc,e1,← mul_div_assoc (N n d),mul_left_comm (N n d) (if σ then (1:ℝ) else 0),e2]
  linear_combination he
end
end Transition.Relaxed
