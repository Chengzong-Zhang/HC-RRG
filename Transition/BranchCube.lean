import Transition.BranchReciprocal
import Mathlib.Data.Fin.Tuple.Basic

namespace Transition.BranchCube
open Classical Finset Function
noncomputable section
variable {b : ℕ} {q : ℝ}

abbrev Cube (b : ℕ) := Fin b → Bool

def mass (b : ℕ) (q : ℝ) (x : Cube b) : ℝ :=
  ∏ i, if x i then q else 1-q

def expect (b : ℕ) (q : ℝ) (f : Cube b → ℝ) := ∑ x, mass b q x * f x

def cost (q : ℝ) (f : Cube b → ℝ) (i : Fin b) (x : Cube b) :=
  q*(1-q)*(f (update x i true)-f (update x i false))^2

def energy (b : ℕ) (q : ℝ) (f : Cube b → ℝ) := ∑ i, expect b q (cost q f i)

def sqNorm (b : ℕ) (q : ℝ) (f : Cube b → ℝ) := expect b q (fun x => f x ^ 2)

def slice (f : Cube (b+1) → ℝ) (i : Bool) (x : Cube b) :=
  f (Fin.cons i x)

def mix (q : ℝ) (f : Cube (b+1) → ℝ) (x : Cube b) :=
  (1-q)*slice f false x + q*slice f true x

def diff (f : Cube (b+1) → ℝ) (x : Cube b) := slice f true x - slice f false x

theorem expect_mix (q : ℝ) (f : Cube (b+1) → ℝ) :
    expect (b+1) q f = expect b q (mix q f) := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Bool)),Fintype.sum_prod_type,
    Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Fin.consEquiv_apply,mass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Bool.false_eq_true,if_false,if_true,mix,slice]
  have he (z : Bool) : (Fin.consEquiv (fun _ : Fin (b+1) => Bool)) (z,x) =
      (Fin.cons z x : Cube (b+1)) := rfl
  rw [he,he]
  ring

theorem expect_empty (q : ℝ) (f : Cube 0 → ℝ) :
    expect 0 q f = f (fun _ => false) := by
  rw [expect,Fintype.sum_unique]
  simp [mass]
  exact congrArg f (Subsingleton.elim _ _)

theorem expect_linear (q a c : ℝ) (f g : Cube b → ℝ) :
    expect b q (fun x => a*f x+c*g x) = a*expect b q f+c*expect b q g := by
  simp only [expect,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_nonneg (hq : 0 ≤ q) (hu : q ≤ 1) (x : Cube b) : 0 ≤ mass b q x :=
  prod_nonneg fun _ _ => by split <;> linarith

theorem sqNorm_nonneg (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    0 ≤ sqNorm b q f :=
  sum_nonneg fun x _ => mul_nonneg (mass_nonneg hq hu x) (sq_nonneg _)

theorem energy_nonneg (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    0 ≤ energy b q f :=
  sum_nonneg fun _ _ => sum_nonneg fun x _ => mul_nonneg (mass_nonneg hq hu x)
    (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hu)) (sq_nonneg _))

theorem norm_mix (q : ℝ) (f : Cube (b+1) → ℝ) :
    sqNorm (b+1) q f = sqNorm b q (mix q f) + q*(1-q)*sqNorm b q (diff f) := by
  simp only [sqNorm,expect_mix]
  simp only [expect,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold mix diff slice
  ring

theorem cost_mix (q : ℝ) (f : Cube (b+1) → ℝ) (i : Fin b) :
    expect (b+1) q (cost q f i.succ) =
    expect b q (cost q (mix q f) i) + q*(1-q)*expect b q (cost q (diff f) i) := by
  rw [expect_mix]
  simp only [expect,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [cost,mix,diff,slice,← Fin.cons_update]
  ring

theorem cost_first (q : ℝ) (f : Cube (b+1) → ℝ) :
    expect (b+1) q (cost q f 0) = q*(1-q)*sqNorm b q (diff f) := by
  rw [expect_mix]
  simp only [sqNorm,expect,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [cost,mix,diff,slice,Fin.update_cons_zero]
  ring

theorem energy_mix (q : ℝ) (f : Cube (b+1) → ℝ) :
    energy (b+1) q f = energy b q (mix q f) +
      q*(1-q)*(energy b q (diff f)+sqNorm b q (diff f)) := by
  unfold energy
  rw [Fin.sum_univ_succ,cost_first]
  simp only [cost_mix,sum_add_distrib,← mul_sum]
  ring

theorem efron_stein (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    sqNorm b q f - (expect b q f)^2 ≤ energy b q f := by
  induction b with
  | zero => simp [sqNorm,energy,expect_empty]
  | succ b ih =>
    rw [norm_mix,expect_mix,energy_mix]
    linarith only [ih (mix q f),mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hu))
      (energy_nonneg hq hu (diff f))]

end
end Transition.BranchCube
#print axioms Transition.BranchCube.efron_stein
