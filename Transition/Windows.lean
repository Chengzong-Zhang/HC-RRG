import Transition.Threshold
import Transition.Scales
namespace Transition
open Filter Real
open scoped Topology
noncomputable section

theorem log_times_power {a : ℝ} (ha : 0.001 < a) :
    Tendsto (fun d : ℕ => L d * power d (-a)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds
    (neg_power_limit (a:=a-0.001) (by linarith))
  · filter_upwards [large_degree] with d hd
    exact mul_nonneg (by linarith [hd.2] : 0 ≤ L d) (by unfold power; positivity)
  filter_upwards [large_degree] with d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hl : 0 < L d := by linarith [hd.2]
  unfold power
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hl.ne' (by positivity),Real.log_rpow hp,Real.log_rpow hp,
    show Real.log d = L d by rfl]
  linarith [log_large hd.2]

def NonvacuousWindows : Prop := ∀ K : ℝ, 0 < K → ∀ᶠ d : ℕ in atTop,
  0 < K * width d ∧ K * width d ≤ power d (-0.24) ∧ power d (-0.24) ≤ 0.005/L d ∧
  ∀ s b, Scale d s → Turn d s b →
    0 ≤ b - power d (-0.24) ∧ b + power d (-0.24) < Real.log 1.05

theorem windows_nonvacuous : NonvacuousWindows := by
  intro K hK
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_degree, fast_window_contains_one,
    hl.eventually (eventually_ge_atTop (20 * Real.log K)),
    (log_times_power (a:=0.24) (by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 0.005 by norm_num)),
    (neg_power_limit (a:=0.24) (by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 0.001 by norm_num))]
    with d hd h1 hk hs hsmall
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hL' : 0 < L d := by linarith
  refine ⟨by unfold width power; positivity,?_,?_,?_⟩
  · unfold width power
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul hK.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hp,Real.log_rpow hL',Real.log_rpow hp, show Real.log d = L d by rfl]
    linarith [Real.log_nonneg hL]
  · exact (le_div_iff₀ hL').mpr (by rw [mul_comm]; exact le_of_lt hs)
  intro s b hsb hb
  refine ⟨sub_nonneg.mpr (h1 s b hsb hb),?_⟩
  obtain ⟨t,ht,hlo,hhi⟩ := scale_exists_bounds hd.1 hd.2
  have e := scale_unique hd.1 ht hsb
  subst t
  have hbox : 1/L d ∈ Set.Icc (1/L d) (4/L d) :=
    ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hL'.le⟩
  have hsmall' : 1/L d ≤ 0.001 := (div_le_iff₀ hL').mpr (by linarith [hd.2])
  have hb' : b ≤ 0.04 := by
    by_contra! h
    have hh := hb.2.2.1 _ hbox
    have he : 0.508 ≤ Transition.h (b - 1/L d) := by
      unfold Transition.h
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (b-1/L d)]
    rw [slope, one_div, Real.log_inv] at hh
    rw [one_div] at he
    have hl' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.05 by norm_num)
    linarith [log_large hd.2, hb.2.1, mul_le_mul_of_nonneg_left he hsb.1.le, hd.2,
      inv_nonneg.mpr hL'.le]
  have he := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.05 by norm_num)
  norm_num at he
  change power d (-0.24) < 0.001 at hsmall
  linarith

end
end Transition
#print axioms Transition.windows_nonvacuous
