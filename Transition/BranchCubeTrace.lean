import Transition.BranchCube
namespace Transition.BranchCube
noncomputable section
open Classical Finset BranchTrace
variable {q : ℝ} {b : ℕ}

theorem combine {a u v C D S T : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (h₁ : a*u^2 ≤ C*S) (h₂ : a*v^2 ≤ D*T) :
    (1-q)*a*(u-q*v)^2 ≤ ((1-q)*C+q*D)*(S+q*(1-q)*T) := by
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hh : -(2*(1-q)*a*u*v) ≤ (1-q)^2*C*T+D*S := by
    have hn : 0 ≤ (1-q)^2*C*T+D*S := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (1-q)),hn,
      sq_nonneg ((1-q)^2*C*T-D*S)]
  have hq' := sub_nonneg.mpr hu
  linarith only [mul_le_mul_of_nonneg_left h₁ hq',
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ q^2*(1-q)),
    mul_le_mul_of_nonneg_left hh hq]

def reciprocal (b : ℕ) (q : ℝ) (k : ℕ) :=
  meanBin b q (fun j => 1/((k:ℝ)+j))

def evaluation (q : ℝ) (k : ℕ) (f : Cube b → ℝ) :=
  f (fun _ => false) - if k=0 then expect b q f else 0

theorem reciprocal_pos (hq : 0 ≤ q) (hu : q ≤ 1) (b k : ℕ) :
    0 ≤ reciprocal b q k :=
  by
    unfold reciprocal meanBin
    apply sum_nonneg
    intro j _
    exact mul_nonneg (BranchTrace.mass_nonneg b j hq hu) (by positivity)

theorem reciprocal_next (q : ℝ) (b k : ℕ) :
    reciprocal (b+1) q k = (1-q)*reciprocal b q k + q*reciprocal b q (k+1) := by
  unfold reciprocal
  rw [meanBin_next]
  simp only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)]

theorem eval_mix (q : ℝ) (k : ℕ) (f : Cube (b+1) → ℝ) :
    evaluation q k f = evaluation q k (mix q f) - q * evaluation q (k+1) (diff f) := by
  have hz : (Fin.cons false (fun _ : Fin b => false) : Cube (b+1)) = fun _ => false := by
    ext i
    cases i using Fin.cases <;> simp
  simp only [evaluation,expect_mix,Nat.succ_ne_zero,if_false,sub_zero,mix,diff,slice,hz]
  ring

theorem vacant_trace (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) (k : ℕ) :
    (1-q)^b * (evaluation q k f)^2 ≤ reciprocal b q k * (energy b q f + k*sqNorm b q f) := by
  induction b generalizing k with
  | zero =>
    by_cases hk : k = 0
    · simp [hk,evaluation,expect_empty,energy]
    · simp [evaluation,hk,sqNorm,energy,expect_empty,reciprocal,meanBin,P8Hardcore.binomialMass]
  | succ b ih =>
    rw [pow_succ',eval_mix,reciprocal_next,energy_mix,norm_mix]
    have h := combine (pow_nonneg (sub_nonneg.mpr hu) b) hq hu
      (reciprocal_pos hq hu _ _) (reciprocal_pos hq hu _ _)
      (add_nonneg (energy_nonneg hq hu _) (mul_nonneg (Nat.cast_nonneg _) (sqNorm_nonneg hq hu _)))
      (add_nonneg (energy_nonneg hq hu _) (mul_nonneg (Nat.cast_nonneg _) (sqNorm_nonneg hq hu _)))
      (ih (mix q f) k) (ih (diff f) (k+1))
    refine h.trans_eq ?_
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem centered_trace (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    (1-q)^b * (f (fun _ => false) - expect b q f)^2 ≤ reciprocal b q 0 * energy b q f := by
  simpa only [evaluation,if_true,Nat.cast_zero,zero_mul,add_zero] using vacant_trace hq hu f 0

end
end Transition.BranchCube
#print axioms Transition.BranchCube.centered_trace
