import Transition.BarrierMix
import Transition.RelaxedShort
import Transition.BarrierWidth
import Transition.GeometryWindow

namespace Transition.Relaxed
open P8Hardcore Real
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

variable {n d : ℕ} [Nonempty (Fin n)] (G : Graph n) (S : State G)

set_option maxHeartbeats 1000000

theorem rates_lower_of_layer_drop_general {b D : ℝ} {i j : ℕ}
    (hb : 0 ≤ b) (hN : 0 < N n d)
    (hij : i ≤ j)
    (hsmall : ExitPath.mass (law G (exp b)) (basin G S j) ≤ 1/2)
    (hdrop : W G S true j (exp b) ≤ exp (-D) * W G S true i (exp b)) :
    Rates G d b (fun y => (D - Real.log 4) / N n d ≤ y) := by
  let z := exp b
  have hz : 0 < z := exp_pos _
  have hz₁ : 1 ≤ z := one_le_exp_iff.mpr hb
  obtain ⟨hμ,hk,_,hs⟩ := thermal G hz
  have hg : 0 < gap G z := by
    rw [Small.gap_bridge]
    exact gap_positive_general G hz
  obtain ⟨t,ht,hpos,_⟩ := mixing_from_gap_general G hz₁
  have hboundary := ExitPath.exit_flag hk hμ (basin_boundary G S hz j)
  have hflow : Exit (law G z) (heatBath G z) (ExitPath.flag (basin G S j)) 1 ≤
      exp (-D) * mean (law G z) (ExitPath.flag (basin G S j)) := by
    rw [ExitPath.mean_flag]
    refine hboundary.trans ?_
    rw [rim_eq G S hz j]
    have hfactor : 0 ≤ (1+z)^S.val.card / partition G (fun _ => z) :=
      div_nonneg (pow_nonneg (by linarith only [hz]) _) (partition_pos G _ (fun _ => hz.le)).le
    refine (mul_le_mul_of_nonneg_right hdrop hfactor).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inside_layer G S hij hz) (exp_pos _).le
  have hmean : 0 < mean (law G z) (ExitPath.flag (basin G S j)) := by
    rw [ExitPath.mean_flag]
    exact basin_positive G S hz j
  have hhalf : mean (law G z) (ExitPath.flag (basin G S j)) ≤ 1/2 := by
    rw [ExitPath.mean_flag]
    exact hsmall
  have htime := slow_of_exit hμ hk hs (ExitPath.flag_bool _) hmean hhalf hflow t ((Small.first_bridge G z (1/4) t).mp ht).1
  have hgap := gap_of_exit hμ hk hs (ExitPath.flag_bool _) hmean hhalf (exp_pos _).le hflow
  refine ⟨hg,t,ht,hpos,(div_le_div_iff_of_pos_right hN).mpr ?_,
    (div_le_div_iff_of_pos_right hN).mpr ?_⟩
  · have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) htime
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hpos.ne') (exp_pos _).ne',Real.log_exp,
      Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith only [h]
  · have hg' : 0 < spectralGap (law G z) (heatBath G z) := by
      rwa [Small.gap_bridge] at hg
    have h := Real.log_le_log hg' hgap
    rw [Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at h
    change (D-Real.log 4) ≤ Real.log (1/gap G z)
    rw [Small.gap_bridge,Real.log_div one_ne_zero hg'.ne',Real.log_one]
    have h4 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 4)
    linarith only [h,h4]

theorem rates_lower_of_layer_drop {b D : ℝ} {i j : ℕ}
    (hb : 0 ≤ b) (_hu : b ≤ Real.log 1.05) (hN : 0 < N n d)
    (hij : i ≤ j)
    (hsmall : ExitPath.mass (law G (exp b)) (basin G S j) ≤ 1/2)
    (hdrop : W G S true j (exp b) ≤ exp (-D) * W G S true i (exp b)) :
    Rates G d b (fun y => (D - Real.log 4) / N n d ≤ y) :=
  rates_lower_of_layer_drop_general G S hb hN hij hsmall hdrop

theorem barrier_basin_small (hd : 0 < d) (hL : 1 ≤ L d) (hN : 0 < N n d)
    {z : ℝ} (hz : 1 ≤ z) (hu : z ≤ 1.05)
    (hsize : (S.val.card:ℝ) ≤ 2*L d*N n d) {j : ℕ} (hj : (j:ℝ) ≤ N n d)
    (hZ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1))
    (hlarge : Real.log 2 ≤ N n d*L d) :
    ExitPath.mass (law G z) (basin G S j) ≤ 1/2 := by
  have hZ' := hZ.trans (partition_mono G hz)
  have hj' : j ≤ n := Nat.cast_le.mp <| hj.trans <|
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h := basin_upper G S j (zero_lt_one.trans_le hz)
  rw [Fintype.card_fin] at h
  refine h.trans ((div_le_iff₀ ((exp_pos _).trans_le hZ')).mpr ?_)
  refine (basin_scale hd hL (zero_le_one.trans hz) hj'
    (hj.trans (le_mul_of_one_le_left hN.le hz)) hsize).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ' (by norm_num : (0:ℝ) ≤ 1/2))
  rw [show (1/2:ℝ) = exp (-Real.log 2) by
    rw [exp_neg,exp_log (by norm_num)]; norm_num, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hN.le (by linarith : 0 ≤ L d)),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- A uniform rounding error at either stationary radius of the barrier. -/
theorem stationary_floor_error {R s b x : ℝ} (hL : 1 ≤ L d) (hs : 0 ≤ s)
    (hs' : s ≤ 2*L d) (hb : 0 ≤ b) (hb' : b ≤ 0.05)
    (hx : 0 < x) (hx' : x ≤ 0.09) (hroot : slope d s x b = 0)
    (hR : 0 < R) (hlarge : 2*exp (s+1) ≤ R) :
    |layerProfile d s 1 ((⌊x*R⌋₊:ℝ)/R) b - layerProfile d s 1 x b| ≤ 10*L d/R := by
  let u := (⌊x*R⌋₊:ℝ)/R
  have hu : u ≤ x := (div_le_iff₀ hR).mpr (Nat.floor_le (by positivity))
  have hdist : x-u ≤ 1/R := by
    change x - (⌊x*R⌋₊:ℝ)/R ≤ 1/R
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hR]
    linarith [Nat.lt_floor_add_one (x*R)]
  have hxmin : exp (-(s+1)) ≤ x := by
    rw [← Real.le_log_iff_exp_le hx]
    have hh := mul_le_of_le_one_right hs (h_bounds (b-x)).2.le
    unfold slope at hroot
    linarith
  have hdist' : 1/R ≤ exp (-(s+1))/2 := by
    rw [show exp (-(s+1))/2 = 1/(2*exp (s+1)) by rw [exp_neg]; field_simp <;> ring]
    exact one_div_le_one_div_of_le (by positivity) hlarge
  have humin : exp (-(s+1))/2 ≤ u := by linarith
  have hu₀ : 0 < u := (by positivity : 0 < exp (-(s+1))/2).trans_le humin
  have hf (v : ℝ) (hv : v ∈ Set.Icc u x) :
      HasDerivAt (fun v => layerProfile d s 1 v b) (slope d s v b) v :=
    layerProfile_x d s b (hu₀.trans_le hv.1)
  have hsl (v : ℝ) (hv : v ∈ Set.Icc u x) : |slope d s v b| ≤ 10*L d := by
    have hv₀ := hu₀.trans_le hv.1
    have hv₁ := hv.2.trans hx'
    have hl₀ := log_nonpos hv₀.le (hv₁.trans (by norm_num))
    have hl₁ := log_le_log (by positivity : 0 < exp (-(s+1))/2) (humin.trans hv.1)
    rw [Real.log_div (exp_pos _).ne' (by norm_num),Real.log_exp] at hl₁
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hh := h_bounds (b-v)
    unfold slope
    exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_right hs hh.2.le],
      by linarith [mul_nonneg hs hh.1.le]⟩
  rcases hu.eq_or_lt with he|hlt
  · change |layerProfile d s 1 u b-layerProfile d s 1 x b| ≤ _
    rw [he,sub_self,abs_zero]
    positivity
  · obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope _ (slope d s · b) hlt
      (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
      (fun v hv => hf v (Set.Ioo_subset_Icc_self hv))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hv'
    change |layerProfile d s 1 u b-layerProfile d s 1 x b| ≤ _
    rw [abs_sub_comm, ← hv', abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_mul (hsl v (Set.Ioo_subset_Icc_self hv)) hdist
      (sub_nonneg.mpr hu) (by positivity)).trans_eq (by ring)

/-- Lower bound for both logarithmic rates from the two stationary layers,
including the finite-size error from rounding the two radii down. -/
theorem rates_lower_of_stationary_layers {s b l r δ J : ℝ} (hd : 0 < d)
    (hL : 1 ≤ L d) (hs : 0 ≤ s) (hs' : s ≤ 2*L d)
    (hb : 0 ≤ b) (hu : b ≤ Real.log 1.05) (hr : ValleyRoots d s b l r)
    (hN : 0 < N n d) (hn : 2*exp (s+1) ≤ N n d)
    (hlarge : Real.log 2 ≤ N n d*L d) (hJ : r ≤ J)
    (hsize : (S.val.card:ℝ) ≤ 2*L d*N n d)
    (hZ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1))
    (hp : ∀ k : ℕ, (k:ℝ) ≤ J*N n d → 0 < W G S true k (exp b) ∧
      |Real.log (W G S true k (exp b))/N n d -
        layerProfile d s 1 (k/N n d) b| ≤ δ) :
    Rates G d b (fun y => barrier d s b - 2*δ - (20*L d+Real.log 4)/N n d ≤ y) := by
  let i := ⌊l*N n d⌋₊
  let j := ⌊r*N n d⌋₊
  have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right hr.lr.le hN.le)
  have hj : (j:ℝ) ≤ r*N n d := Nat.floor_le (mul_nonneg (hr.lo.trans hr.lr).le hN.le)
  have hj' := hj.trans (mul_le_mul_of_nonneg_right hJ hN.le)
  have hi' := (Nat.cast_le.mpr hij).trans hj'
  have hz₁ : 1 ≤ exp b := one_le_exp_iff.mpr hb
  have hz₂ : exp b ≤ 1.05 := (exp_le_exp.mpr hu).trans_eq (exp_log (by norm_num))
  have hsmall := barrier_basin_small G S hd hL hN hz₁ hz₂ hsize
    (hj.trans (mul_le_of_le_one_left hN.le (by linarith [hr.hi]))) hZ hlarge
  have hb' : b ≤ 0.05 := hu.trans (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)])
  have hleft := stationary_floor_error hL hs hs' hb hb' hr.lo
    (hr.lr.le.trans hr.hi.le) hr.left hN hn
  have hright := stationary_floor_error hL hs hs' hb hb' (hr.lo.trans hr.lr)
    hr.hi.le hr.right hN hn
  obtain ⟨hi,hfi⟩ := hp i hi'
  obtain ⟨hjpos,hfj⟩ := hp j hj'
  let D := N n d * (barrier d s b - 2*δ - 20*L d/N n d)
  have hdiff : D ≤ N n d *
      (layerProfile d s 1 (i/N n d) b-layerProfile d s 1 (j/N n d) b-2*δ) := by
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    change barrier d s b - 2*δ - 20*L d/N n d ≤ _
    rw [barrier_profile hr]
    dsimp only [i,j]
    rw [show 20*L d/N n d = 2*(10*L d/N n d) by ring]
    linarith only [(abs_le.mp hleft).1,(abs_le.mp hright).2]
  have hh := rates_lower_of_layer_drop G S hb hu hN hij hsmall
    (drop_weight hjpos hi hN hfj hfi hdiff)
  have he : (D - Real.log 4)/N n d =
      barrier d s b - 2*δ - (20*L d+Real.log 4)/N n d := by
    dsimp [D]
    field_simp
    <;> ring
  simpa only [he] using hh

theorem short_valley_radius (hd : 0 < d) (hL : 100000000 ≤ L d)
    {s B b l r : ℝ} (hs : Scale d s) (hB : Turn d s B)
    (hv : 0 < b-B) (hu : b-B ≤ 0.01/L d) (hr : ValleyRoots d s b l r) :
    r ≤ 4/L d := by
  obtain ⟨a,ha⟩ := critical_exists hd hL hs hB
  have box := zoom_window ha hv hu
  by_contra! h
  let x := (max l (4/L d)+r)/2
  have hmid : max l (4/L d) < x := by
    dsimp [x]
    linarith [max_lt hr.lr h]
  have hright : x < r := by
    dsimp [x]
    linarith [max_lt hr.lr h]
  have hleft := (le_max_left l (4/L d)).trans_lt hmid
  have hx := (le_max_right l (4/L d)).trans hmid.le
  have hnon := turn_support box ⟨hr.lo.trans hleft,hright.le.trans hr.hi.le⟩
    (Or.inr (box.right.trans hx))
  rw [show B+(b-B) = b by ring] at hnon
  exact (not_lt_of_ge hnon) (hr.neg x ⟨hleft,hright⟩)

end
end Transition.Relaxed

#print axioms Transition.Relaxed.rates_lower_of_layer_drop
