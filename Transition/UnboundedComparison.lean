import Transition.RelaxedAnchorChoice
import Transition.LayerProfileProved
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {v b : ℝ}

theorem wide_scaling (hL : 100000000 ≤ L d) (hv : 0 < v) (hu : v ≤ 0.01/L d) :
    Real.sqrt (v/L d) ≤ 0.1/L d ∧ height d v ≤ 0.001/L d := by
  have hl : 0 < L d := by linarith
  have h1 := stripRadius_upper hl hv hu
  have h2 := stripRadius_zoom hl hv
  have h3 : Real.sqrt (v/L d) ≤ 0.1/L d := by
    unfold stripRadius at h1
    rw [show (0.1:ℝ)/L d = 5*(0.02/L d) by ring]
    linarith only [h1]
  have h4 : zoom d v ≤ 0.2/L d := by
    rw [show (0.2:ℝ)/L d = 10*(0.02/L d) by ring]
    linarith only [h1,h2]
  have h5 : L d*v ≤ 0.01 := by linarith [(le_div_iff₀ hl).mp hu]
  have h6 := mul_le_mul h4 h5 (by positivity) (by positivity)
  rw [show 0.2/L d*0.01=2*(0.001/L d) by ring] at h6
  exact ⟨h3,by linarith only [h6,zoom_height hl hv]⟩

theorem wide_sizes (n : ℕ) (hL : 100000000 ≤ L d) (hv : 0 < v) (hu : v ≤ 0.01/L d) :
    (1/20)*Real.sqrt (v/L d)*N n d ≤ 0.005*N n d ∧
      (1/320)*N n d*height d v ≤ 0.00001*(N n d*L d) := by
  obtain ⟨h₁,h₂⟩ := wide_scaling hL hv hu
  have hL' : 1 ≤ L d := by linarith
  have ht : Real.sqrt (v/L d) ≤ 0.1 := h₁.trans (div_le_self (by norm_num) hL')
  have hh : height d v ≤ 0.001 := h₂.trans (div_le_self (by norm_num) hL')
  have hn : 0 ≤ N n d := by unfold N; positivity
  refine ⟨mul_le_mul_of_nonneg_right (by linarith) hn,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh hn,mul_le_mul_of_nonneg_right hL' hn,hn]

theorem shrink_thin_cut {A : Type} [Fintype A] {μ : A → ℝ} {J K : A → A → Prop} {E F : ℝ}
    (hp : IsProbability μ) (hc : ThinCut μ J E) (hj : ∀ X Y, K X Y → J X Y) (hf : F ≤ E) :
    ThinCut μ K F := by
  obtain ⟨B,hpos,hsmall,hb⟩ := hc
  refine ⟨B,hpos,hsmall,?_⟩
  have h : Transition.mass μ (inner K B) ≤ Transition.mass μ (inner J B) := by
    unfold Transition.mass mean
    refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hp.1 X)
    dsimp only
    by_cases hx : inner K B X
    · have hy : inner J B X := by
        obtain ⟨hx,Y,hy,hn⟩ := hx
        exact ⟨hx,Y,hj X Y hy,hn⟩
      rw [if_pos hx,if_pos hy]
    · rw [if_neg hx]
      split <;> norm_num
  exact h.trans (hb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hf)) (by norm_num)) hpos.le))

def wideCuts (G : Graph n) (d : ℕ) :=
  ∀ z : ℝ, 1.05 ≤ z →
    ThinCut (law G z) (jumpBound G (0.005*N n d)) (0.00001*(N n d*L d))

set_option maxHeartbeats 600000 in
theorem wide_to_bounded [NeZero n] (G : Graph n) (hL : 100000000 ≤ L d) (hv : 0 < v) (hu : v ≤ 0.01/L d)
    (hb : Real.log 1.05 ≤ b) (hc : wideCuts G d) : boundedCut G d v b := by
  have hz : 1.05 ≤ exp b := (Real.log_le_iff_le_exp (by norm_num)).mp hb
  have hp := probability_law G (exp_pos b)
  have h := hc (exp b) hz
  rw [jump_eq] at h
  obtain ⟨hj,hf⟩ := wide_sizes n hL hv hu
  exact ⟨hp,shrink_thin_cut hp h (fun _ _ hr => le_trans hr hj) hf⟩

theorem wide_slow [NeZero n] (G : Graph n) (hL : 100000000 ≤ L d) (hv : 0 < v) (hu : v ≤ 0.01/L d)
    (hb : Real.log 1.05 ≤ b) (hc : wideCuts G d) : boundedSlow G d v b := by
  obtain ⟨hp,ht⟩ := wide_to_bounded G hL hv hu hb hc
  intro P hk hstat hstep
  simpa only [neg_mul] using thin_cut_slow hp hk hstat hstep ht

theorem wide_size_ready (hd : 0 < d) (hL : 100000000 ≤ L d) :
    ∀ᶠ n : ℕ in atTop, Real.log 16 ≤ 0.00001*(N n d*L d) ∧
      Real.log ((n:ℝ)+1) ≤ 0.00001*(N n d*L d) := by
  filter_upwards [budget_size hd (by linarith),eventually_gt_atTop d] with n hh hn
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 1 ≤ N n d := (one_le_div (by positivity : (0:ℝ)<d)).mpr (Nat.cast_le.mpr hn.le)
  have hpos := zero_le_one.trans hN
  have hz : zeta d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_mul_of_one_le_of_one_le hD (by linarith)) (by norm_num)
  have h := mul_le_mul_of_nonneg_left hL hpos
  refine ⟨by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),h,hN],?_⟩
  have h₁ := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ 4*(n+1) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith only [h₁,hh.1,mul_le_of_le_one_right hpos hz,h,hpos]

end
end Transition.Relaxed
