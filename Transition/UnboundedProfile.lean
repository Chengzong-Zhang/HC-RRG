import Transition.UnboundedActivity
import Transition.LayerProfileProved

namespace Transition.Relaxed
noncomputable section
open Classical P8Hardcore Real Filter

private theorem end_activity_log_bounds : 0.047 ≤ Real.log 1.05 ∧ Real.log 1.05 ≤ 0.05 := by
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)
  have h₂ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (1.05:ℝ)⁻¹)
  rw [Real.log_inv] at h₂
  norm_num at h₁ h₂
  constructor <;> linarith

/-- The exterior strip exponent at the bounded endpoint of the activity
interval. The uniform slack also forces at least two anchor hits per point. -/
theorem exterior_profile_at_105 {d : ℕ} {s x : ℝ} (hL : 100000000 ≤ L d)
    (hs : 1.99*L d ≤ s) (hx : 0.005 ≤ x) (hu : x ≤ 0.01) :
    layerProfile d s 0 x (Real.log 1.05) ≤ -0.00004 * L d := by
  let b := Real.log 1.05
  have hb : 0.047 ≤ b ∧ b ≤ 0.05 := end_activity_log_bounds
  have hderiv (v : ℝ) : HasDerivAt soft (h v) v :=
    ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)
  have hsoft : soft (b-x)-soft b ≤ -0.508*x := by
    have hn : b-x < b := by linarith
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope soft h hn
      (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
      (fun v _ => hderiv v)
    have hθ : 0.508 ≤ h t := by
      have ht' : 0.037 ≤ t := by linarith [ht.1,hb.1]
      unfold h
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp t]
    rw [eq_div_iff (by linarith : b-(b-x) ≠ 0)] at he
    linarith [mul_le_mul_of_nonneg_right hθ (show 0 ≤ x by linarith)]
  have hlogx : -Real.log x ≤ 199 := by
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (0.005:ℝ)⁻¹)
    rw [Real.log_inv] at h₁
    norm_num at h₁
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 0.005) hx]
  have hcost : x*(1+b-Real.log x) ≤ 3 := by
    have h₁ := mul_le_mul_of_nonneg_left (show 1+b-Real.log x ≤ 201 by
      linarith [hb.2,hlogx]) (show 0 ≤ x by linarith)
    linarith only [h₁, mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 201)]
  have hneg := mul_le_mul_of_nonneg_left hsoft (show 0 ≤ s by linarith)
  have hscaled := mul_le_mul_of_nonneg_right hs (show 0 ≤ 0.508*x by positivity)
  change layerProfile d s 0 x b ≤ _
  unfold layerProfile
  simp only [zero_mul,zero_div,sub_zero]
  have hxL := mul_le_mul_of_nonneg_right hx (show 0 ≤ L d by linarith)
  nlinarith only [hL,hcost,hneg,hscaled,hxL]

theorem wide_exterior_layer {n d : ℕ} (G : Graph n) (S : State G) {s D z : ℝ} {j : ℕ}
    (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s) (hN : 0 < N n d)
    (hS : S.val.card = coarseSize n d s) (hp : coarseLayers G d s D)
    (he : D*power d (-0.302) ≤ 1) (hz : 1.05 ≤ z)
    (hj : 0.005*N n d ≤ j) (hk : (j:ℝ) ≤ 0.01*N n d) :
    W G S false j z ≤ exp (-0.00003*(N n d*L d)) := by
  let u : ℝ := 1.05
  have hu : 1 ≤ u := by norm_num
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hscale := (scale_sandwich hd hL hs).1
  have h₀ : (j:ℝ) ≤ 0.09*N n d := by linarith [hN.le]
  obtain ⟨hW,hprof⟩ := hp false S hS (Real.log u)
    (log_nonneg hu) (by rfl) j h₀
  rw [exp_log hu'] at hW hprof
  have hx : 0.005 ≤ (j:ℝ)/N n d := (le_div_iff₀ hN).mpr hj
  have hx' : (j:ℝ)/N n d ≤ 0.01 := (div_le_iff₀ hN).mpr hk
  have hlim := exterior_profile_at_105 hL hscale hx hx'
  have h₁ := (abs_le.mp hprof).2
  have h₂ : Real.log (W G S false j u)/N n d ≤ -0.00003*L d := by
    simp only [Bool.false_eq_true,if_false] at h₁
    linarith only [h₁,hlim,he,hL]
  have hb : W G S false j u ≤ exp (-0.00003*(N n d*L d)) := by
    apply (Real.log_le_log_iff hW (exp_pos _)).mp
    rw [Real.log_exp]
    linarith only [(div_le_iff₀ hN).mp h₂]
  refine (layer_weight_antitone_above G S false j hu hz (hb.trans ?_)).trans hb
  have hu₀ : 0 < u*((1+u)⁻¹)^2 := by positivity
  apply (Real.log_le_log_iff (exp_pos _) (pow_pos hu₀ _)).mp
  rw [Real.log_exp,Real.log_pow,Real.log_mul hu'.ne' (by positivity),Real.log_pow,Real.log_inv]
  have hl₁ : 0 ≤ log u := log_nonneg hu
  have hl₂ : log (1+u) ≤ 1.05 := by
    have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1.05)
    dsimp [u]
    linarith only [hlog]
  have hj₀ := Nat.cast_nonneg (α:=ℝ) j
  have hθ : -2.1 ≤ log u + (2:ℝ)*(-log (1+u)) := by
    calc
      _ = 0+2*(-1.05) := by norm_num
      _ ≤ _ := add_le_add hl₁ (mul_le_mul_of_nonneg_left (neg_le_neg hl₂) (by norm_num))
  rw [Nat.cast_ofNat]
  calc
    _ ≤ -0.021*N n d := by linarith only [mul_le_mul_of_nonneg_right hL hN.le,hN.le]
    _ ≤ (j:ℝ)*(-2.1) := by linarith only [hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ hj₀

end
end Transition.Relaxed
