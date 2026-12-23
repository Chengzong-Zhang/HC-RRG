import Transition.RelaxedWeight
import Transition.BarrierProfile

namespace Transition.Relaxed
open P8Hardcore Finset Real
noncomputable section
open Classical

theorem soft_diff {x y : ℝ} (h : x ≤ y) :
    0 ≤ soft y - soft x ∧ soft y - soft x ≤ y - x := by
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) (add_le_add_left (exp_le_exp.mpr h) _)),?_⟩
  unfold soft
  rw [← Real.log_div (by positivity) (by positivity),Real.log_le_iff_le_exp (by positivity),
    div_le_iff₀ (by positivity),mul_add,mul_one,← exp_add,sub_add_cancel]
  exact add_le_add_right (one_le_exp_iff.mpr (sub_nonneg.mpr h)) _

theorem soft_lip (x y : ℝ) : |soft x - soft y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (soft_diff h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (soft_diff h).2
  · rw [abs_of_nonneg (soft_diff h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (soft_diff h).2

theorem profile_lip (d : ℕ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (σ x y : ℝ) :
    |layerProfile d s σ a x - layerProfile d s σ a y| ≤ (a+s) * |x-y| := by
  have aux (b c : ℝ) (h : c ≤ b) :
      |layerProfile d s σ a b - layerProfile d s σ a c| ≤ (a+s) * |b-c| := by
    have h2 := soft_diff h
    have h3 := soft_diff (sub_le_sub_right h a)
    have h4 := mul_le_mul_of_nonneg_left h3.2 hs
    have h5 := mul_le_mul_of_nonneg_left h2.2 hs
    have h6 := mul_nonneg hs h2.1
    have h7 := mul_nonneg hs h3.1
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    unfold layerProfile
    constructor <;> linarith [mul_nonneg ha (sub_nonneg.mpr h)]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact aux y x h
  · exact aux x y h

variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G) (σ : Bool)

theorem W_move (j : ℕ) (x y : ℝ) :
    W G S σ j (exp x) ≤ exp (((j:ℝ)+S.val.card)*|x-y|) * W G S σ j (exp y) := by
  rw [W,W,mul_sum]
  refine sum_le_sum fun B _ => ?_
  have hc : ((hits G S B).card:ℝ) ≤ S.val.card := Nat.cast_le.mpr (card_filter_le _ _)
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Nat.cast_nonneg (α:=ℝ) j)
  have h2 := mul_le_mul (le_trans (neg_le_abs (soft x - soft y)) (soft_lip x y))
    hc (Nat.cast_nonneg _) (abs_nonneg _)
  unfold soft at h2
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Real.log_exp,Real.log_inv]
  linarith

theorem log_W_lip (j : ℕ) (x y : ℝ) (hy : 0 < W G S σ j (exp y)) :
    0 < W G S σ j (exp x) ∧
    |Real.log (W G S σ j (exp x)) - Real.log (W G S σ j (exp y))| ≤
      ((j:ℝ)+S.val.card)*|x-y| := by
  have hyx := W_move G S σ j y x
  rw [abs_sub_comm y x] at hyx
  have hx := pos_of_mul_pos_right (hy.trans_le hyx) (exp_nonneg _)
  have h1 := Real.log_le_log hx (W_move G S σ j x y)
  have h2 := Real.log_le_log hy hyx
  rw [Real.log_mul (exp_pos _).ne' hy.ne',Real.log_exp] at h1
  rw [Real.log_mul (exp_pos _).ne' hx.ne',Real.log_exp] at h2
  exact ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem interpolate (d : ℕ) {s a R ε δ : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hR : 0 < R)
    (j : ℕ) (x y : ℝ) (hxy : |x-y| ≤ δ)
    (hy : 0 < W G S σ j (exp y))
    (h : |Real.log (W G S σ j (exp y)) / R -
      layerProfile d s (if σ then 1 else 0) a y| ≤ ε) :
    0 < W G S σ j (exp x) ∧
    |Real.log (W G S σ j (exp x)) / R - layerProfile d s (if σ then 1 else 0) a x| ≤
      ε + (((j:ℝ)+S.val.card)/R + (a+s)) * δ := by
  obtain ⟨hx,hh⟩ := log_W_lip G S σ j x y hy
  have h1 := div_le_div_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left hxy (by positivity))) hR.le
  have hdiv (v : ℝ) : |v| / R = |v/R| := by rw [abs_div,abs_of_pos hR]
  rw [hdiv,sub_div] at h1
  have h2 := (profile_lip d hs ha (if σ then 1 else 0) x y).trans
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  rw [mul_div_right_comm] at h1
  exact ⟨hx,abs_le.mpr ⟨by linarith [(abs_le.mp h1).1,(abs_le.mp h2).2,(abs_le.mp h).1],
    by linarith [(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h).2]⟩⟩
end
end Transition.Relaxed
