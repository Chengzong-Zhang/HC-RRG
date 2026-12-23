import Transition.RelaxedMesh
import Transition.ScaleRoot

namespace Transition.Relaxed
open Real
noncomputable section
variable {d : ℕ} {s a b R : ℝ}

theorem compact_identity (d : ℕ) (s b : ℝ) :
    layerProfile d s 0 b b = -L d * I (exp b) +
      (2*L d-s) * Real.log ((1+exp b)/2) + b*(1+b-Real.log b) := by
  unfold layerProfile soft I
  rw [sub_self,exp_zero,show (1:ℝ)+1 = 2 by norm_num,
    Real.log_div (by positivity : (1+exp b)^2 ≠ 0) (by positivity),
    Real.log_div (by positivity) (by norm_num),Real.log_pow,
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (exp_pos _).ne',Real.log_exp,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num
  ring

theorem entropy_bound (hb : 0 ≤ b) : b * (1+b-Real.log b) ≤ 1+b^2 := by
  rcases hb.eq_or_lt with h|h
  · rw [← h]; norm_num
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) hb
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at ht
  linarith

theorem compact_profile (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hb : 0 ≤ b) :
    layerProfile d s 0 b b ≤ -L d * I (exp b) + 2 * Real.log (L d) * b + (1+b^2) := by
  obtain ⟨s',hs',_,hu⟩ := scale_exists_bounds hd hL
  have he := scale_unique hd hs hs'
  subst s'
  have hLp : 0 < L d := by linarith
  have hlog := Real.log_le_log hs.1 hu
  rw [Real.log_mul (by norm_num) hLp.ne'] at hlog
  have hsl : 2*L d - s ≤ 2*Real.log (L d) := by
    linarith [(scale_eq hd hs.1).mp hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := soft_diff hb
  unfold soft at h1
  rw [exp_zero,show (1:ℝ)+1=2 by norm_num,sub_zero] at h1
  rw [compact_identity,Real.log_div (by positivity) (by norm_num)]
  exact add_le_add (add_le_add (le_refl _) (mul_le_mul hsl h1.2 h1.1
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))) (entropy_bound hb)

theorem entropy_round (ha : 0 ≤ a) (hab : a ≤ b) :
    b * Real.log b - a * Real.log a ≤ (b-a) * (1+Real.log b) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h] at hab ⊢
    linarith
  have hb := h.trans_le hab
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) ha
  rw [Real.log_div hb.ne' h.ne',mul_sub a (b/a) 1,mul_div_cancel₀ _ h.ne'] at ht
  linarith

/-- A one-sided estimate avoids differentiating x log x at the origin. -/
theorem round_profile (hL : 0 ≤ L d) (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    layerProfile d s 0 a b ≤ layerProfile d s 0 b b + s * (b-a) := by
  have hlog : Real.log b ≤ b := by
    rcases (ha.trans hab).eq_or_lt with h|h
    · rw [← h,Real.log_zero]
    · linarith [Real.log_le_sub_one_of_pos h]
  have hh := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hlog)
  have h1 := (soft_diff (sub_nonneg.mpr hab)).2
  rw [sub_zero] at h1
  unfold layerProfile
  rw [sub_self]
  linarith [entropy_round ha hab,mul_le_mul_of_nonneg_left h1 hs,
    mul_nonneg hL (sub_nonneg.mpr hab)]

theorem floor_profile (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hb : 0 ≤ b) (hR : 0 < R) :
    layerProfile d s 0 (⌊b*R⌋₊ / R) b ≤
      -L d * I (exp b) + 2 * Real.log (L d) * b + (1+b^2) + s/R := by
  have hu : (⌊b*R⌋₊:ℝ) / R ≤ b := (div_le_iff₀ hR).mpr (Nat.floor_le (by positivity))
  have hl : b - (⌊b*R⌋₊:ℝ) / R ≤ 1/R := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hR]
    linarith [Nat.lt_floor_add_one (b*R)]
  refine le_trans (round_profile (by linarith : 0 ≤ L d) hs.1.le (by positivity) hu)
    (add_le_add (compact_profile hd hL hs hb) ?_)
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hl hs.1.le
end
end Transition.Relaxed
