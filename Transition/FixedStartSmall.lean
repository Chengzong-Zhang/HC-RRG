import Transition.RelaxedTheorem51
import Transition.RelaxedUpperWeight

namespace Transition.Relaxed
noncomputable section
open Classical P8Hardcore Real Filter
open scoped Topology

/-- The fixed-activity worst initial state estimate for every maximum independent set. -/
theorem max_start_fixed {z r : ℝ} (hz : 1 < z)
    (hr : 0 < r) (hr' : r < I z) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      WithHighProbabilityDegree d fun _ G => MaxStart G d z r c := by
  let b := log z
  let c := min 1 ((I z-r)/4)
  let e := (I z-r)/8
  have hc : 0 < c := lt_min zero_lt_one (by linarith only [hr'])
  have he : 0 < e := by dsimp [e]; linarith
  have hb : 0 < b := log_pos hz
  have hcap : b ≤ z := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hz)]
  have hbz : exp b = z := exp_log (zero_lt_one.trans hz)
  have hLd : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hell : Tendsto (fun d : ℕ => 2*b*(log (L d)/L d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLd).const_mul (2*b)
  obtain ⟨cZ,hcZ,hpart⟩ := partition_lower_proved
  refine ⟨c,hc,?_⟩
  filter_upwards [coarse_rate,coarse_anchors_proved,graph_estimates_proved,large_degree,hpart,
    (neg_power_limit (by norm_num : (0:ℝ)<0.33)).eventually
      (eventually_le_nhds (by linarith only [hb] : 0 < b/4)),
    (neg_power_limit (by norm_num : (0:ℝ)<0.302)).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)),
    (neg_power_limit (by norm_num : (0:ℝ)<0.33)).eventually
      (eventually_le_nhds (by positivity : 0 < 1/(2*b))),
    hell.eventually (eventually_le_nhds he),
    hLd.eventually (eventually_ge_atTop ((3+b^2)/e)),
    hLd.eventually (eventually_ge_atTop ((4*z+2)/cZ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)]
    with d hrate ha hZ hd hpart hsmall hsmall' hδb hell hsize hZsize hbd
  have hL : 0 < L d := by linarith [hd.2]
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd.1
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  have hδ : 0 < power d (-0.33) := by unfold power; positivity
  have hp : WithHighProbabilityDegree d fun _ G =>
      UpperLayers G false d s (power d (-0.33)) b (2*power d (-0.302)) :=
    upper_whp (a := power d (-0.302)) false b hd.1 hd.2 hs hδ
      (by unfold power; positivity) (by linarith)
  have hcoarse := whp_pair hp (whp_and (whp_and ha hZ) hpart)
    (C := fun n G => d < n ∧
      (UpperLayers G false d s (power d (-0.33)) b (2*power d (-0.302)) ∧
        (∀ s, Scale d s → ∃ S : State G, S.val.card = coarseSize n d s) ∧
        (∀ s, Scale d s → graphBounds G d s ∧ lowerSize G d s) ∧
        exp (cZ*N n d*(L d)^2) ≤ partition G (fun _ => 1)))
    (fun _ hn _ h h' => ⟨hn,h,h'.1.1,h'.1.2,h'.2⟩)
  let T := max (2/b) (max (2/e) (log 3/(c*L d)))
  refine whp_upgrade hcoarse ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T*d)),
    ready_eventually hd.1 hδ hδ] with n hn hready G hG
  have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr (hd.1.trans hG.1)) hd'
  haveI : NeZero n := ⟨(hd.1.trans hG.1).ne'⟩
  have hT : T ≤ N n d := (le_div_iff₀ hd').mpr hn
  have H₁ : 2 ≤ b*N n d := by
    have h := (div_le_iff₀ hb).mp ((le_max_left _ _).trans hT)
    linarith only [h]
  have H₂ : 2 ≤ e*N n d := by
    have h := (div_le_iff₀ he).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
    linarith only [h]
  have H₃ : log 3 ≤ c*(N n d*L d) := by
    have h := (div_le_iff₀ (mul_pos hc hL)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    linarith only [h]
  have hscale := (scale_sandwich hd.1 hd.2 hs).2.1
  obtain ⟨U,hU⟩ := hG.2.2.1 s hs
  obtain ⟨_,hcard⟩ := hG.2.2.2.1 s hs
  let j := ⌊b*N n d⌋₊
  have hj : (j:ℝ) ≤ b*N n d := Nat.floor_le (by positivity)
  have hjn : (j:ℝ) ≤ n := hj.trans (by
    have h := mul_le_mul_of_nonneg_right hbd hN.le
    rwa [mul_comm (d:ℝ), N, div_mul_cancel₀ _ hd'.ne'] at h)
  have hm : (coarseSize n d s:ℝ) ≤ 2*L d*N n d :=
    anchorSize_le_scale hN.le hscale hL.le (by unfold power; positivity)
  refine max_start_scales G hd.1 (by linarith [hd.2]) hz.le hr.le H₃
    (j:=j) (Nat.cast_le.mp hjn)
    (hj.trans (mul_le_mul_of_nonneg_right hcap hN.le)) hm ⟨U,hU.ge⟩ ?_ ?_ ?_
  · intro X
    have hX := hcard X
    have hq := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*N n d by positivity)
    have h := Nat.lt_floor_add_one (b*N n d)
    have h' : ((X.val.card-coarseSize n d s:ℕ):ℝ) ≤ j := by
      change _ ≤ (⌊b*N n d⌋₊:ℝ)
      linarith only [hX,hq,H₁,h]
    have hk : X.val.card - coarseSize n d s ≤ j := Nat.cast_le.mp h'
    omega
  · have hcoeff : 4*z+2*c ≤ cZ*L d := by
      linarith only [(div_le_iff₀ hcZ).mp hZsize,show c ≤ 1 from min_le_left _ _]
    refine (exp_le_exp.mpr ?_).trans (hG.2.2.2.2.trans (partition_mono G hz.le))
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hN.le hL.le)]
  · intro S hS
    have hready' : 1 ≤ N n d*power d (-0.33) := by
      linarith only [hready.2.1, log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hready.1)]
    have hW := W_upper_mesh_radius hready.1 hd.1 hs.1.le hready' hδ.le le_rfl
      S hS hj (hG.2.1 S hS b (mesh_endpoints d b).2 j (Nat.cast_le.mp hjn))
    simp only [Bool.false_eq_true,if_false,hbz] at hW
    have hlayer := floor_profile hd.1 hd.2 hs hb.le hN
    change layerProfile d s 0 ((j:ℝ)/N n d) b ≤ _ at hlayer
    rw [hbz] at hlayer
    have hbudget₁ : 2*log (L d)*b ≤ e*L d :=
      (div_le_iff₀ hL).mp (by
        rw [mul_div_assoc]
        convert hell using 1 <;> ring)
    have hbudget₂ := (div_le_iff₀ he).mp hsize
    have hbudget₃ : s/N n d ≤ e*L d := by
      apply (div_le_iff₀ hN).mpr
      refine hscale.trans ?_
      linarith only [mul_le_mul_of_nonneg_right H₂ hL.le]
    have hbudget₄ : 2*power d (-0.33)*b ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < 2*b by positivity)).mp hδb
      linarith only [h]
    have hneg : r+2*c+3*e ≤ I z := by
      have h := min_le_right (1:ℝ) ((I z-r)/4)
      dsimp [c,e]
      linarith only [h,hr']
    have hbound : layerProfile d s 0 ((j:ℝ)/N n d) b + 2*power d (-0.302) +
        2*power d (-0.33)*b ≤ -(r+2*c)*L d := by
      linarith only [hlayer,hbudget₁,hbudget₂,hbudget₃,hbudget₄,hsmall',
        mul_le_mul_of_nonneg_right hneg hL.le]
    exact hW.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbound hN.le)).trans_eq
      (congrArg exp (by ring)))

def FixedMaxStart : Prop :=
  ∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < I z → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G => MaxStart G d z r c

theorem fixed_max_start_proved : FixedMaxStart :=
  fun _ hz _ hr hr' => max_start_fixed hz hr hr'

end
end Transition.Relaxed

#print axioms Transition.Relaxed.max_start_fixed
#print axioms Transition.Relaxed.fixed_max_start_proved
