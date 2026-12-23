import Transition.SmallActivityTiny
open P8Hardcore Real Filter
open scoped Topology
namespace Transition.Small
noncomputable section
open Classical
attribute [local instance high] stateFintype
variable {n d : ℕ}

theorem survival_exp (hn : 2 ≤ n) (t : ℕ) :
    exp (-(2*(t:ℝ)) / n) ≤ survival n ^ t := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have ht : (0:ℝ) ≤ t := by positivity
  have hs : 0 < survival n := by
    unfold survival
    exact sub_pos.mpr ((div_lt_one hn').mpr (by linarith))
  have hlow : -(2:ℝ)/n ≤ Real.log (survival n) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hs)
    have ha : survival n = ((n:ℝ)-1)/n := by unfold survival; field_simp
    rw [ha,inv_div,le_sub_iff_add_le]
    have h1 : (0:ℝ) < n-1 := by linarith
    field_simp
    exact (div_le_one (mul_pos hn' h1)).mpr (by linarith)
  rw [← Real.exp_log (pow_pos hs t),Real.log_pow,Real.exp_le_exp]
  convert mul_le_mul_of_nonneg_left hlow ht using 1
  ring

theorem survival_at_log (hn : 2 ≤ n) {t : ℕ} (ht : (t:ℝ) ≤ n * Real.log n / 32) :
    (n:ℝ)^(-(1/16):ℝ) ≤ survival n ^ t := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine le_trans ?_ (survival_exp hn t)
  rw [Real.rpow_def_of_pos hn',Real.exp_le_exp]
  apply (le_div_iff₀ hn').mpr
  linarith

theorem tiny_separation [Nonempty (Fin n)] (G : Graph n) (hn : 2 ≤ n)
    (hd : ∀ i, degreeInto G Finset.univ i ≤ d) {z : ℝ} (hz : 0 < z)
    (hsmall : z ≤ (n:ℝ) ^ (-(1/8):ℝ)) {t : ℕ} (ht : (t:ℝ) ≤ n * Real.log n / 32) :
    ∃ X, 1 - 6 * (d + 1:ℝ) * (n:ℝ) ^ (-(1/16):ℝ) ≤ distAt G z t X := by
  obtain ⟨X,hX⟩ := exists_dense_state G hd
  let r := (n:ℝ)^(-(1/16):ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hsurv : r ≤ survival n ^ t := survival_at_log hn ht
  have hsq : r ^ 2 = (n:ℝ)^(-(1/8):ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hs : z ≤ r^2 := hsmall.trans hsq.ge
  have h1 : 1 ≤ (n:ℝ) * r^2 := by
    rw [hsq]
    have he : (n:ℝ) * (n:ℝ)^(-(1/8):ℝ) = (n:ℝ)^(1 + -(1/8):ℝ) := by
      rw [Real.rpow_add hn0,Real.rpow_one]
    rw [he]
    exact Real.one_le_rpow hn' (by norm_num)
  let m := draw^[t] count X.val
  have hm : (n:ℝ) * r ≤ (d + 1:ℝ) * m := by
    unfold m
    rw [missed_mean (by omega)]
    have hc : 0 ≤ count X.val := Nat.cast_nonneg _
    refine (mul_le_mul_of_nonneg_right hX hr.le).trans ?_
    rw [mul_assoc,mul_comm (count X.val)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsurv hc) (by positivity)
  have hm0 : 0 < m := pos_of_mul_pos_right ((mul_pos hn0 hr).trans_le hm) (by positivity)
  refine ⟨X,le_trans ?_ (coupon_tv G hn hz t X m hm0 rfl)⟩
  rw [sub_le_sub_iff_left]
  apply (div_le_iff₀ hm0).mpr
  change _ ≤ 6 * (d+1:ℝ) * r * m
  nlinarith only [h1,mul_le_mul_of_nonneg_left hs hn0.le,mul_le_mul_of_nonneg_right hm hr.le]

theorem tiny_lower (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, (∀ i, degreeInto G Finset.univ i ≤ d) →
      ∀ z : ℝ, 0 < z → z ≤ (n:ℝ) ^ (-(1/8):ℝ) →
      ∀ ε : ℝ, ε ≤ 1/2 → ∀ t, Hit (law G z) (heatBath G z) ε t →
      n * Real.log n / 32 < (t:ℝ) := by
  have h : Tendsto (fun n : ℕ => 6 * (d+1:ℝ) * (n:ℝ)^(-(1/16):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_mul (6 * (d + 1:ℝ))
  filter_upwards [eventually_ge_atTop 2, h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hn'
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro G hd z hz hs ε he t hit
  by_contra! ht
  obtain ⟨X,hX⟩ := tiny_separation G hn hd hz hs ht
  rw [dist_bridge] at hX
  have hw := hX.trans (hit X)
  linarith

end
end Transition.Small
