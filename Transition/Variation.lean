import Transition.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Transition
open Real Finset
noncomputable section
variable {S : Type} [Fintype S] {m : S → ℝ} {n : ℝ}

theorem tilt_compare (hm : ∀ x, 0 ≤ m x ∧ m x ≤ n) {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    (b c : ℝ) : tilt m w b ≤ exp (n*|b-c|) * tilt m w c := by
  unfold tilt
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (hw x)
  apply exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (b-c)) (hm x).1
  have h2 := mul_le_mul_of_nonneg_left (hm x).2 (abs_nonneg (b-c))
  linarith

def spread (m f : S → ℝ) (b : ℝ) :=
  tilt m (fun x => f x ^ 2) b - (tilt m f b)^2 / tilt m (fun _ => 1) b

theorem complete_square (f : S → ℝ) (b a : ℝ) (hz : 0 < tilt m (fun _ => 1) b) :
    tilt m (fun x => (f x - a)^2) b =
      spread m f b + tilt m (fun _ => 1) b *
        (a - tilt m f b / tilt m (fun _ => 1) b)^2 := by
  have he : tilt m (fun x => (f x - a)^2) b =
      tilt m (fun x => f x^2) b - 2*a * tilt m f b + a^2 * tilt m (fun _ => 1) b := by
    unfold tilt
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he,spread]
  field_simp
  ring

theorem spread_compare (hm : ∀ x, 0 ≤ m x ∧ m x ≤ n) (f : S → ℝ)
    (b c : ℝ) (hb : 0 < tilt m (fun _ => 1) b) (hc : 0 < tilt m (fun _ => 1) c) :
    spread m f b ≤ exp (n*|b-c|) * spread m f c := by
  let a := tilt m f c / tilt m (fun _ => 1) c
  have he := tilt_compare hm (w := fun x => (f x - a)^2) (fun _ => sq_nonneg _) b c
  rw [complete_square f b a hb,complete_square f c a hc,
    show a - tilt m f c / tilt m (fun _ => 1) c = 0 from sub_self _,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero] at he
  exact (le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _))).trans he

/-- One-sided bound suffices at an active trial at b. It is unnecessary
to select any differentiable branch of optimizers. -/
theorem trial_compare (hm : ∀ x, 0 ≤ m x ∧ m x ≤ n) (f e : S → ℝ)
    (he : ∀ x, 0 ≤ e x) (b c : ℝ)
    (hz : ∀ t, 0 < tilt m (fun _ => 1) t)
    (hf : ∀ t, 0 < spread m f t) (hg : ∀ t, 0 < tilt m e t) :
    trial m f e b - trial m f e c ≤ (2*n+1)*|b-c| := by
  have hi := Real.log_le_log (hf b) (spread_compare hm f b c (hz b) (hz c))
  have hj := Real.log_le_log (hg c) (tilt_compare hm he c b)
  rw [Real.log_mul (exp_pos _).ne' (hf c).ne',Real.log_exp] at hi
  rw [Real.log_mul (exp_pos _).ne' (hg b).ne',Real.log_exp,abs_sub_comm c b] at hj
  unfold trial
  unfold spread at hi
  linarith [neg_le_abs (b-c)]

end
end Transition
