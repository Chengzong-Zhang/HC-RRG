import Transition.BranchCubeTrace

namespace Transition.BranchCube
noncomputable section
open Real Finset BranchTrace
variable {q l D : ℝ} {b : ℕ}

theorem reciprocal_le_one (hq : 0 ≤ q) (hu : q ≤ 1) :
    reciprocal b q 0 ≤ 1 := by
  have h := meanBin_mono b hq hu (f:=fun j => 1/((0:ℕ)+ (j:ℝ))) (g:=fun _ => 1)
    (fun j => by
      simp only [Nat.cast_zero,zero_add]
      by_cases hj : j = 0
      · simp [hj]
      · exact (div_le_one (show (0:ℝ)<j by exact_mod_cast Nat.pos_of_ne_zero hj)).mpr (by exact_mod_cast Nat.pos_of_ne_zero hj))
  simpa only [meanBin,mul_one,P8Hardcore.binomialMass_sum] using h

theorem reciprocal_le_two (hq : 0 < q) (hu : q ≤ 1) :
    reciprocal b q 0 ≤ 2*(1/(((b:ℝ)+1)*q)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverse_first b hq hu) (by norm_num : (0:ℝ) ≤ 2))
  unfold reciprocal meanBin
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (BranchTrace.mass_nonneg b j hq.le hu)
  simp only [Nat.cast_zero,zero_add]
  by_cases hj : j = 0
  · norm_num [hj]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hj0 : (0:ℝ) < j := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ hj0 (by positivity)]
  linarith

theorem branch_factor (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : l*(1-q)^(b+1) = q) :
    2*l*reciprocal b q 0 ≤ 1/2 := by
  rcases le_or_gt l (1/4) with h|h
  · linarith only [mul_le_mul_of_nonneg_left (reciprocal_le_one (b:=b) hq hq') hl,h]
  have hb' : 128 ≤ (b:ℝ) := by linarith only [hb,add_one_le_exp 32]
  have hy : 16 ≤ ((b:ℝ)+1)*q := by
    by_contra! hy
    have hhalf : q ≤ 1/2 := by
      by_contra! hn
      linarith only [hy,mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg b),hb',hq]
    have h0 : 0 < 1-q := by linarith
    have hx := log_le_sub_one_of_pos (inv_pos.mpr h0)
    rw [log_inv] at hx
    have hr : (1-q)⁻¹ - 1 ≤ 2*q := by
      rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ h0]
      nlinarith only [mul_nonneg hq (show 0 ≤ 1-2*q by linarith)]
    have hr' : -32 ≤ ((b+1:ℕ):ℝ)*log (1-q) := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left (show -2*q ≤ log (1-q) by linarith)
        (show 0 ≤ (b:ℝ)+1 by positivity),hy]
    have hp := exp_le_exp.mpr hr'
    rw [exp_nat_mul,exp_log h0] at hp
    have hl' := mul_le_mul h.le hp (exp_nonneg _) hl
    rw [he] at hl'
    have h₁ := mul_le_mul hb hl' (by positivity) (Nat.cast_nonneg _)
    rw [show 128*exp 32*(1/4*exp (-32)) = 32 by
      rw [exp_neg]; field_simp; ring] at h₁
    linarith
  have hp : 0 < q := pos_of_mul_pos_right (by linarith : 0 < ((b:ℝ)+1)*q) (by positivity)
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) hy
  have hc := reciprocal_le_two (b:=b) hp hq'
  linarith only [mul_le_mul_of_nonneg_left (show reciprocal b q 0 ≤ 1/8 by linarith) hl,hu]

theorem root_step (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : l*(1-q)^(b+1) = q)
    (f : Cube b → ℝ) (u : ℝ) (hD : q*(u - f (fun _ => false))^2 ≤ D) :
    q*(1-q)*(u-expect b q f)^2 ≤ 2*D+(1/2)*(1-q)*energy b q f := by
  have h₀ := sub_nonneg.mpr hq'
  have hh := centered_trace hq hq' f
  have hf := branch_factor hb hl hu hq hq' he
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*l*(1-q) by positivity)
  rw [pow_succ] at he
  have h₂ := mul_le_mul_of_nonneg_right hf (mul_nonneg h₀ (energy_nonneg hq hq' f))
  have h₃ := mul_le_mul_of_nonneg_left
    (sq_nonneg ((u-f (fun _ => false))-(f (fun _ => false)-expect b q f)))
    hq
  have h₄ := mul_nonneg (sq_nonneg q) (sq_nonneg (u-expect b q f))
  linarith only [hD,h₁,h₂,h₃,h₄,
    congrArg (fun x => 2*x*(f (fun _ => false)-expect b q f)^2) he]

end
end Transition.BranchCube
#print axioms Transition.BranchCube.root_step
