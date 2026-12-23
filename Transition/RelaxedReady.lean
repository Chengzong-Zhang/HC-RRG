import Transition.RelaxedMesh
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d j : ℕ} {ε η : ℝ}

def Ready (n d : ℕ) (ε η : ℝ) :=
  0 < n ∧ 2 + Real.log n ≤ N n d * ε ∧ d ≤ N n d * η

theorem ready_eventually (hd : 0 < d) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Ready n d ε η := by
  let c := ε/(2*d)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1-Real.log c)/c)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((d:ℝ)^2/η))] with n hn h1 h2
  refine ⟨hn,?_,?_⟩
  · have h := Real.log_le_sub_one_of_pos (mul_pos hc (Nat.cast_pos.mpr hn))
    rw [Real.log_mul hc.ne' (by positivity)] at h
    have h3 : N n d*ε = 2*c*n := by unfold c N; ring
    rw [h3]
    linarith [(div_le_iff₀ hc).mp h1]
  · rw [N,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d:ℝ))]
    exact (sq _).symm.le.trans ((div_le_iff₀ hη).mp h2)

theorem small_errors (hd : 0 < d) (hr : Ready n d ε η) (hj : (j:ℝ) ≤ N n d) :
    1 ≤ N n d*ε ∧ 1 + Real.log j ≤ N n d*ε ∧ Real.log 2 ≤ N n d*ε ∧
    2*(j:ℝ) ≤ exp (N n d*ε) ∧ (n:ℝ)/(8*(N n d)^2) ≤ η := by
  have hn := hr.1
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < N n d := by unfold N; positivity
  have h2 : N n d ≤ n := div_le_self (by positivity) (by exact_mod_cast hd)
  have h3 := hr.2.1
  have h4 := Real.log_nonneg h1
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨by linarith,?_,by linarith,?_,?_⟩
  · by_cases hj0 : j = 0
    · simp only [hj0,Nat.cast_zero,Real.log_zero]; linarith
    linarith [Real.log_le_log (by positivity : 0 < (j:ℝ)) (hj.trans h2)]
  · refine le_trans (mul_le_mul_of_nonneg_left (hj.trans h2) (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h : N n d*d = n := div_mul_cancel₀ _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hr.2.2 hn'.le
    linarith [Nat.cast_nonneg (α:=ℝ) n]
end
end Transition.Relaxed
