import Transition.RelaxedStirling
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

variable {n d j : ℕ} (G : Graph n) (S : State G) (σ : Bool) {b s B η e : ℝ}

theorem log_sandwich [NeZero n] (hn : 0 < n) (hd : 0 < d)
    (hs : S.val.card/(8*(N n d)^2) ≤ η)
    (hη : 0 ≤ η) (he : 6*η ≤ 1/2)
    (margin : 2*(j:ℝ) ≤ exp (B - 2*j*(6*η)))
    (hbad : ∀ i < j, badMass G S.val σ i (N n d) η (b-j/N n d+((i:ℝ)+1)/N n d) ≤
      exp (-B) * refMass S.val σ i (N n d) (b-j/N n d))
    (hupper : H G S.val σ j (exp b) ≤
      exp e * refMass S.val σ j (N n d) (b-j/N n d)) :
    0 < W G S σ j (exp b) ∧
    ∀ y : ℝ, 12*j*η+Real.log 2 ≤ y → e ≤ y →
      |Real.log (W G S σ j (exp b)) -
      N n d * layerProfile d s (if σ then 1 else 0) (j/N n d) b| ≤
      y + (1 + Real.log j) + |(S.val.card:ℝ) - N n d*s| *(j/N n d) := by
  have hp : 0 < N n d := by unfold N; positivity
  have hr := ref_pos S.val σ j (N n d) (b-j/N n d)
  have hlow := fine_iteration G S.val σ j (b-j/N n d) B hp hη he hs margin hbad
  rw [sub_add_cancel,le_div_iff₀ hr] at hlow
  have hh := lt_of_lt_of_le (by positivity) hlow
  rw [W_eq G S σ j (by positivity : 0 < 1 + exp b)]
  refine ⟨by positivity,fun y hy hu => ?_⟩
  have hc := Real.log_le_log (by positivity) hlow
  have hd' := Real.log_le_log hh hupper
  rw [Real.log_mul (by positivity) hr.ne',Real.log_div (by positivity) (by norm_num),
    Real.log_exp] at hc
  rw [Real.log_mul (by positivity) hr.ne',Real.log_exp] at hd'
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hh.ne',
    Real.log_pow,Real.log_pow,Real.log_exp]
  have hg := log_reference (j:=j) hn hd S.val σ b s
  have hw := soft_lip (b-j/N n d) b
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/N n d)] at hw
  have ht := mul_le_mul_of_nonneg_left hw (abs_nonneg ((S.val.card:ℝ) - N n d*s))
  rw [← abs_mul,abs_le] at ht
  unfold soft at ht hg
  rw [abs_le]
  constructor <;> linarith [factorial_cost j]
end
end Transition.Relaxed
