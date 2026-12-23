import Transition.GeometryDiff

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

theorem geom_log : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem geom_inv : Tendsto (fun d => 1/L d) atTop (𝓝 0) := by
  simpa only [one_div] using geom_log.inv_tendsto_atTop

theorem geom_ll : Tendsto (fun d => Real.log (L d)/L d) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp geom_log

variable {d : ℕ} {s b : ℝ}

theorem scale_sandwich (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) : 1.99*L d ≤ s ∧ s ≤ 2*L d ∧ 2*L d - 2*Real.log (L d) ≤ s := by
  obtain ⟨t,ht,hlo,hhi⟩ := scale_exists_bounds hd hl
  have eq := scale_unique hd ht hs
  subst t
  have hL : 0 < L d := by linarith
  have hlog := Real.log_le_log hs.1 hhi
  rw [Real.log_mul (by norm_num) hL.ne'] at hlog
  exact ⟨hlo,hhi,by linarith [(scale_eq hd hs.1).mp hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem turn_bound (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) (hb : Turn d s b) :
    b ≤ 20*(1/L d + Real.log (L d)/L d) := by
  have hL : 0 < L d := by linarith
  obtain ⟨hlo,hhi,hlog⟩ := scale_sandwich hd hl hs
  have hu : b ≤ 0.1 := by linarith [hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have hl0 : 0 ≤ Real.log (L d) := Real.log_nonneg (by linarith)
  have hm := hb.2.2.1 (1/L d)
    ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hL.le⟩
  rw [slope,one_div,Real.log_inv,← one_div] at hm
  rw [← add_div,← mul_div_assoc,le_div_iff₀ hL]
  by_cases hx : b ≤ 1/L d
  · linarith [(le_div_iff₀ hL).mp hx]
  have hp : 0 < 1/L d := by positivity
  have hu' : exp (b-1/L d) ≤ 1.05 :=
    (exp_le_exp.mpr (by linarith [hb.2.1] : b-1/L d ≤ Real.log 1.05)).trans_eq
      (Real.exp_log (by norm_num))
  have hlow : 1/2 + (b-1/L d)/8 ≤ h (b-1/L d) := by
    unfold h
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (b-1/L d)]
  have he : 1/L d * L d = 1 := div_mul_cancel₀ _ hL.ne'
  linarith [mul_le_mul_of_nonneg_left hlow hs.1.le,
    mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ b-1/L d)]

theorem scale_limit {S : ℕ → ℝ} (hs : ∀ᶠ d in atTop, Scale d (S d)) :
    Tendsto (fun d => S d/L d) atTop (𝓝 2) := by
  have ht : Tendsto (fun d => 2 - 2 * (Real.log (L d)/L d)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (geom_ll.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [large_degree,hs] with d hd h
    have hp : 0 < L d := by linarith [hd.2]
    rw [le_div_iff₀ hp,sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact (scale_sandwich hd.1 hd.2 h).2.2
  · filter_upwards [large_degree,hs] with d hd h
    exact (div_le_iff₀ (by linarith [hd.2] : 0 < L d)).mpr (scale_sandwich hd.1 hd.2 h).2.1

theorem turn_limit {S B : ℕ → ℝ} (hs : ∀ᶠ d in atTop, Scale d (S d) ∧ Turn d (S d) (B d)) :
    Tendsto B atTop (𝓝 0) := by
  have ht : Tendsto (fun d => 20*(1/L d + Real.log (L d)/L d)) atTop (𝓝 0) := by
    simpa using (geom_inv.add geom_ll).const_mul 20
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hs] with d h using h.2.1.le
  · filter_upwards [large_degree,hs] with d hd h using turn_bound hd.1 hd.2 h.1 h.2

end
end Transition
