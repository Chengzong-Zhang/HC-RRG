import Transition.BranchCubeRoot

namespace Transition.BranchCube
noncomputable section
open Real Finset BranchTrace
variable {q δ : ℝ} {b : ℕ}

def inverseBound (b : ℕ) (q : ℝ) :=
  1/(((b:ℝ)+1)*q) + 3*(1/(((b:ℝ)+1)*q)^2)

theorem reciprocal_sharp (hq : 0 < q) (hu : q ≤ 1) :
    reciprocal b q 0 ≤ inverseBound b q := by
  have hh : 0 ≤ (1:ℝ) := zero_le_one
  let F := fun j : ℕ => 1/((j:ℝ)+1)
  let G := fun j : ℕ => 1/(((j:ℝ)+1)*(j+2))
  refine le_trans (meanBin_mono b hq.le hu (f:=fun j => 1/((0:ℕ)+(j:ℝ)))
    (g:=fun j => 1*F j+3*G j) ?_) ?_
  · intro j
    simp only [Nat.cast_zero,zero_add,one_mul,F,G]
    by_cases hj : j = 0
    · norm_num [hj]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hj₀ : (0:ℝ) < j := by linarith
    field_simp
    rw [div_le_div_iff₀ hj₀ (by positivity)]
    linarith
  · rw [meanBin_linear,one_mul]
    exact add_le_add (inverse_first b hq hu)
      (mul_le_mul_of_nonneg_left (inverse_second b hq hu) (by norm_num))

theorem expect_const (b : ℕ) (q a : ℝ) : expect b q (fun _ => a) = a := by
  induction b with
  | zero => exact expect_empty _ _
  | succ b ih =>
    rw [expect_mix]
    convert ih using 2
    funext x
    simp only [mix,slice]
    ring

theorem expect_le_sqNorm (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    (expect b q f)^2 ≤ sqNorm b q f := by
  let m := expect b q f
  have h := sqNorm_nonneg hq hu (fun x => f x-m)
  have he : sqNorm b q (fun x => f x-m) =
      sqNorm b q f - 2*m*expect b q f + expect b q (fun _ => m^2) := by
    simp only [sqNorm,expect,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [he,expect_const] at h
  unfold m at h
  linarith

theorem scaled_young (hδ : 0 < δ) (u v : ℝ) :
    (u+v)^2 ≤ (1+δ)*u^2 + (1+1/δ)*v^2 := by
  field_simp
  rw [le_div_iff₀ hδ]
  linarith only [sq_nonneg (δ*u-v)]

theorem trace_unrestricted (hq : 0 ≤ q) (hu : q ≤ 1) (hδ : 0 < δ) (f : Cube b → ℝ) :
    (1-q)^b*(f (fun _ => false))^2 ≤
      (1+δ)*reciprocal b q 0 * energy b q f +
      (1+1/δ)*(1-q)^b * sqNorm b q f := by
  have hc := centered_trace hq hu f
  have hv := expect_le_sqNorm hq hu f
  have h := scaled_young hδ (f (fun _ => false)-expect b q f) (expect b q f)
  rw [sub_add_cancel] at h
  have ha := pow_nonneg (sub_nonneg.mpr hu) b
  linarith only [mul_le_mul_of_nonneg_left h ha,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+δ),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1+1/δ)*(1-q)^b)]

end
end Transition.BranchCube
#print axioms Transition.BranchCube.reciprocal_sharp
#print axioms Transition.BranchCube.trace_unrestricted
