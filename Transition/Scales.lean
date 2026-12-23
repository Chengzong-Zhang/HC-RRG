import Transition.RootSpec
namespace Transition
open Real Filter
open scoped Topology
noncomputable section

def zeta (d : ℕ) := ((d:ℝ) * L d) ^ (-0.5:ℝ)

theorem delta_ratio {d : ℕ} (hd : 1 < d) {v : ℝ} (hv : power d (-0.24) ≤ v) :
    power d (-0.2405) / v ≤ power d (-0.0005) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold power at *
  calc
    _ ≤ (d:ℝ)^(-0.2405:ℝ) / (d:ℝ)^(-0.24:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hv
    _ = _ := by rw [← Real.rpow_sub hd']; norm_num

theorem height_lower {d : ℕ} (hd : 1 < d) {v a : ℝ} (hv : power d a ≤ v) :
    Real.sqrt (L d) * power d (a * 1.5) ≤ height d v := by
  unfold height power
  rw [Real.rpow_mul (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hv (by norm_num))
    (Real.sqrt_nonneg _)

theorem log_pos_degree {d : ℕ} (hd : 1 < d) : 0 < L d :=
  Real.log_pos (by exact_mod_cast hd)

theorem scale_error {d : ℕ} (hd : 1 < d) {v a e : ℝ} (hv : power d a ≤ v) :
    power d e / height d v ≤ power d (e-a*1.5) / Real.sqrt (L d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl := log_pos_degree hd
  have hh := height_lower hd hv
  unfold power at *
  rw [Real.rpow_sub hd', div_div, mul_comm ((d:ℝ) ^ (a*1.5))]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh

theorem coarse_error {d : ℕ} (hd : 1 < d) {v : ℝ} (hv : power d (-0.1) ≤ v) :
    power d (-0.302) / height d v ≤ power d (-0.152) / Real.sqrt (L d) := by
  simpa only [show (-0.302:ℝ) - -0.1*1.5 = -0.152 by norm_num] using
    scale_error (e := -0.302) hd hv

theorem fine_error {d : ℕ} (hd : 1 < d) {v : ℝ} (hv : power d (-0.24) ≤ v) :
    zeta d / height d v ≤ power d (-0.14) / L d := by
  have hl := log_pos_degree hd
  have a := scale_error (e := -0.5) hd hv
  rw [show (-0.5:ℝ) - -0.24*1.5 = -0.14 by norm_num] at a
  have hz : zeta d = power d (-0.5) / Real.sqrt (L d) := by
    unfold zeta power
    rw [Real.mul_rpow (Nat.cast_nonneg d) hl.le, Real.rpow_neg hl.le,
        show (0.5:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv]
  rw [hz, div_right_comm]
  refine (div_le_div_of_nonneg_right a (Real.sqrt_nonneg _)).trans_eq ?_
  rw [div_div, Real.mul_self_sqrt hl.le]

theorem neg_power_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => power d (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

theorem shift_uniform :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ v : ℝ, power d (-0.24) ≤ v →
      power d (-0.2405) / v < ε := by
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    (neg_power_limit (a := 0.0005) (by norm_num)).eventually (gt_mem_nhds hε)]
    with d hd he v hv
  exact lt_of_le_of_lt (delta_ratio hd hv) he

def layerError (d : ℕ) (v : ℝ) :=
  if v ≤ power d (-0.1) then zeta d else power d (-0.302)

theorem layer_error_uniform :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ v : ℝ, power d (-0.24) ≤ v →
      layerError d v / height d v < ε := by
  intro ε hε
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (neg_power_limit (a := 0.14) (by norm_num)).eventually (gt_mem_nhds hε),
    (neg_power_limit (a := 0.152) (by norm_num)).eventually (gt_mem_nhds hε)]
    with d hd hl hf hc v hv
  change 1 ≤ L d at hl
  unfold layerError
  split
  · refine (fine_error hd hv).trans_lt (lt_of_le_of_lt ?_ hf)
    exact div_le_self (by unfold power; positivity) hl
  · next hn =>
      refine (coarse_error hd (le_of_not_ge hn)).trans_lt (lt_of_le_of_lt ?_ hc)
      exact div_le_self (by unfold power; positivity) (Real.one_le_sqrt.mpr hl)
end
end Transition
