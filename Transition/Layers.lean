import P8Hardcore.Model
namespace Transition
open Real
noncomputable section

/-- §5.2: the additive failures are not divided by a potentially tiny layer.
No positivity is required of u i - err. -/
theorem layer_lower (u : ℕ → ℝ) (j : ℕ) {x err : ℝ}
    (hx : 0 ≤ x) (hsmall : x ≤ 1/2) (he : 0 ≤ err)
    (base : u 0 = 1)
    (rec : ∀ i < j, (1-x)*(u i - err) ≤ u (i+1)) :
    exp (-2*j*x) - j*err ≤ u j := by
  have hexp : exp (-2*x) ≤ 1-x := by
    rw [show -2*x = -(2*x) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
    nlinarith
  induction j with
  | zero => simp [base]
  | succ j ih =>
    have a := ih (fun i hi => rec i (Nat.lt_succ_of_lt hi))
    have b := rec j (Nat.lt_succ_self _)
    have hh := mul_le_mul_of_nonneg_right hexp (exp_pos (-2*(j:ℝ)*x)).le
    rw [Nat.cast_succ, show -2*((j:ℝ)+1)*x = -2*x + -2*j*x by ring, exp_add]
    have ha := mul_le_mul_of_nonneg_left a (show 0 ≤ 1-x by linarith)
    have hx' := mul_nonneg hx (mul_nonneg (Nat.cast_nonneg j) he)
    nlinarith [mul_nonneg hx he]

theorem layer_half (u : ℕ → ℝ) (j : ℕ) {x B : ℝ}
    (hx : 0 ≤ x) (hsmall : x ≤ 1/2)
    (margin : 2*(j:ℝ) ≤ exp (B - 2*j*x))
    (base : u 0 = 1)
    (rec : ∀ i < j, (1-x)*(u i - exp (-B)) ≤ u (i+1)) :
    exp (-2*j*x)/2 ≤ u j := by
  have h := layer_lower u j hx hsmall (exp_pos (-B)).le base rec
  have a := mul_le_mul_of_nonneg_right margin (exp_pos (-B)).le
  rw [← exp_add, show B-2*j*x + -B = -2*j*x by ring] at a
  linarith

/-- §7 transition between the two cutoffs. -/
theorem old_exponent {C : ℝ} (hc : 0 ≤ C) :
    (10:ℝ)^(-10:ℤ)/(C+1) < (10:ℝ)^(-9:ℤ) := by
  rw [div_lt_iff₀ (by linarith : 0 < C+1)]
  norm_num
  linarith

theorem high_inclusion {V : Type*} (p : V → ℝ) {d β γ : ℝ}
    (hd : 1 ≤ d) (h : β ≤ γ) :
    {i | d ^ (-β) < p i} ⊆ {i | d ^ (-γ) < p i} :=
  fun _ hi => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg h)) hi

/-- A finite quantitative instance of the implication at lines 1884–1889.
The conditions on s and on the additive error follow eventually from s~2L. -/
theorem high_activity {B L s z err : ℝ} (hz : 0 < z) (hL : 1000 ≤ L)
    (hs : s ≤ 2*L) (he : err ≤ 0.1)
    (hl : L-0.1 ≤ B) (hu : B ≤ z/(1+z)*s+err) : 0.999 ≤ z := by
  by_contra! h
  have ht : z/(1+z) < 0.4998 := by
    rw [div_lt_iff₀ (by linarith : 0 < 1+z)]
    linarith
  have a := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ z/(1+z))
  have b := mul_lt_mul_of_pos_right ht (show 0 < 2*L by linarith)
  linarith

end
end Transition
