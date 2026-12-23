import Transition.GeometryJoint
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

theorem log_power_small {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d => L d * power d (-x)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_atTop hx).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ht.congr (fun d => ?_)
  unfold L power
  rw [Real.rpow_neg (Nat.cast_nonneg d),← div_eq_mul_inv]
  rfl

theorem internal_error {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ d in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 2.02*L d →
      power d (-κ)*r^2/2 ≤ 0.1*L d*power d (-κ/3) := by
  filter_upwards [large_degree,(log_power_small (by positivity : 0 < 2*κ/3)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01))]
    with d hd ht r hr hu
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hl : 0 < L d := by linarith [hd.2]
  have h1 : 0 < power d (-κ/3) := by unfold power; positivity
  have h2 : 0 < power d (-(2*κ/3)) := by unfold power; positivity
  have he : power d (-κ) = power d (-(2*κ/3)) * power d (-κ/3) := by
    unfold power
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hh : L d*power d (-(2*κ/3)) ≤ 0.01 := le_of_lt ht
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (mul_pos h2 h1).le,
    mul_le_mul_of_nonneg_right hh (mul_pos hl h1).le,mul_pos hl h1]

theorem joint_exponent {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 0.01) :
    ∀ᶠ d in atTop, ∀ s r u t : ℝ, Scale d s → 1.9*L d ≤ r → r ≤ 2.02*L d →
      0 ≤ u → 0 ≤ t → s+2*κ*t+power d (-κ/3) < r+u/2 →
      jointRate d κ r u t ≤ -(L d)*power d (-κ/3)*3/4 := by
  filter_upwards [large_degree,internal_error hκ] with d hd hsmall s r u t hs hl hu hp ht hviol
  have hL := hd.2
  have h0 : 0 < L d := by linarith
  have hr : 0 < r := by linarith
  have he : power d (-0.02) ≤ power d (-κ/3) := by
    unfold power
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.1 : (1:ℝ) ≤ d)
    linarith
  have hw : 0 ≤ power d (-κ/3) := by unfold power; positivity
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd.1 hd.2 hs
  have h1 : 0.99*L d ≤ 1+s/2 := by linarith
  have h2 : 1+s/2 ≤ 1.1*L d := by linarith
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hκ.le ht)
  have h4 := mul_le_mul_of_nonneg_right h2 hp
  have h5 := mul_le_mul_of_nonneg_left hviol.le (by linarith : 0 ≤ 1+s/2)
  have h6 := mul_le_mul_of_nonneg_right h1 hw
  unfold jointRate
  linarith only [joint_tangent hd.1 hs hr,joint_cross hd.1 h0 hl hp,hsmall r hr.le hu,
    h3,h4,h5,h6,he,mul_le_mul_of_nonneg_right hL hw,mul_nonneg h0.le hp,
    mul_nonneg h0.le (mul_nonneg hκ.le ht),hw]

theorem joint_exponent_with_remainder {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ d in atTop, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
    ∀ᶠ n in atTop, ∀ s r u t : ℝ, Scale d s → 1.9*L d ≤ r → r ≤ 2.02*L d →
      0 ≤ u → 0 ≤ t → s+2*jointKappa C*t+power d (-jointKappa C/3) < r+u/2 →
      jointRate d (jointKappa C) r u t + e n ≤ -(L d)*power d (-jointKappa C/3)/2 := by
  obtain ⟨hk,hk'⟩ := jointKappa_range hC
  filter_upwards [large_degree,joint_exponent hk hk'] with d hd hj e he
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hl : 0 < L d := by linarith [hd.2]
  have hw : 0 < L d * power d (-jointKappa C/3)/4 := by unfold power; positivity
  filter_upwards [he.eventually (gt_mem_nhds hw)] with n hn s r u t hs h1 h2 h3 h4 hv
  linarith only [hn,hj s r u t hs h1 h2 h3 h4 hv]

end
end Transition
#print axioms Transition.joint_exponent_with_remainder
