import Transition.BarrierLayerLower
import Transition.RelaxedAnchorCoarse
import Transition.LayerProfileProved
import Transition.BarrierAdjustment

namespace Transition.Relaxed
open Real Filter P8Hardcore
open scoped Topology
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 2200000

variable {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)
  {s B b D C l r : ℝ} (S : State G)

theorem coarse_barrier_rate_lower (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hB : Turn d s B) (hb : 0 ≤ b) (hu : b ≤ Real.log 1.05)
    (hN : 0 < N n d) (hn : 2*exp (s+1) ≤ N n d)
    (hlarge : Real.log 2 ≤ N n d*L d)
    (hS : S.val.card = coarseSize n d s) (hp : coarseLayers G d s D)
    (hZ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1)) :
    Rates G d b (fun y => barrier d s b - 2*(D*power d (-0.302)) -
      (20*L d+Real.log 4)/N n d ≤ y) := by
  have hL' : 1 ≤ L d := by linarith
  have hscale := (scale_sandwich hd hL hs).2.1
  by_cases h : B < b
  · obtain ⟨a,ha⟩ := critical_exists hd hL hs hB
    obtain ⟨l,r,hr⟩ := roots_exist ha (sub_pos.mpr h)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)])
    rw [show B+(b-B) = b by ring] at hr
    have hsize : (S.val.card:ℝ) ≤ 2*L d*N n d := by
      rw [hS]
      exact anchorSize_le_scale hN.le hscale (by linarith) (by unfold power; positivity)
    exact rates_lower_of_stationary_layers G S hd hL' hs.1.le hscale hb hu hr hN hn
      hlarge hr.hi.le hsize hZ (by simpa only [if_true] using hp true S hS b hb hu)
  · obtain ⟨a,ha⟩ := critical_exists hd hL hs hB
    have he := barrier_zero ha hb (le_of_not_gt h)
    obtain ⟨t,ht,hpos,_⟩ := mixing_from_gap G (one_le_exp_iff.mpr hb)
      ((exp_le_exp.mpr hu).trans_eq (exp_log (by norm_num)))
    have hd' : 0 ≤ D := by
      have h0 : ((0:ℕ):ℝ) ≤ 0.09*N n d := by simp; positivity
      have hp0 := hp true S hS b hb hu 0 h0
      have he := (abs_nonneg _).trans hp0.2
      exact nonneg_of_mul_nonneg_left he (by unfold power; positivity)
    have hgl := gap_upper_general G (exp_pos b) (Classical.choice inferInstance)
    rw [Fintype.card_fin] at hgl
    have hgn : 0 < gap G (exp b) := by
      rw [Small.gap_bridge]
      exact gap_positive_general G (exp_pos b)
    have hn₁ : (1:ℝ) ≤ n := by
      exact_mod_cast ((Fin.pos_iff_nonempty (n:=n)).mpr inferInstance)
    have hg₁ : gap G (exp b) ≤ 1 := by
      rw [Small.gap_bridge]
      exact hgl.trans (div_le_self zero_le_one hn₁)
    have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast hpos
    have hneg : barrier d s b - 2*(D*power d (-0.302)) -
        (20*L d+Real.log 4)/N n d ≤ 0 := by
      rw [he]
      have hp : 0 ≤ 2*(D*power d (-0.302)) := by unfold power; positivity
      have hq : 0 ≤ (20*L d+Real.log 4)/N n d :=
        div_nonneg (add_nonneg (by linarith) (Real.log_nonneg (by norm_num))) hN.le
      linarith only [hp,hq]
    have hginv : 1 ≤ 1/gap G (exp b) := (le_div_iff₀ hgn).mpr (by simpa only [one_mul] using hg₁)
    exact ⟨hgn,t,ht,hpos,hneg.trans (div_nonneg (Real.log_nonneg ht₁) hN.le),
      hneg.trans (div_nonneg (Real.log_nonneg hginv) hN.le)⟩

theorem short_barrier_rate_lower (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hB : Turn d s B) (hv : 0 < b-B) (hu : b ≤ Real.log 1.05)
    (hshort : b-B ≤ power d (-0.1)) (hzoom : b-B ≤ 0.01/L d)
    (hN : 0 < N n d) (hn : 2*exp (s+1) ≤ N n d)
    (hlarge : Real.log 2 ≤ N n d*L d)
    (hS : S.val.card = anchorSize n d s true) (hp : shortAnchorProfile G d s true B C)
    (hZ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1)) :
    Rates G d b (fun y => barrier d s b - 2*(C*zeta d) -
      (20*L d+Real.log 4)/N n d ≤ y) := by
  have hb : 0 ≤ b := by linarith [hB.1]
  have hscale := (scale_sandwich hd hL hs).2.1
  obtain ⟨a,ha⟩ := critical_exists hd hL hs hB
  obtain ⟨l,r,hr⟩ := roots_exist ha hv
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.05)])
  rw [show B+(b-B) = b by ring] at hr
  have hr' := (short_valley_radius hd hL hs hB hv hzoom hr).trans
    (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 5) (by linarith))
  have hsize : (S.val.card:ℝ) ≤ 2*L d*N n d := by
    rw [hS]
    have hδ : 0 ≤ power d (-(2/3)) := by unfold power; positivity
    simpa only [anchorSize,if_true] using anchorSize_le_scale hN.le hscale (by linarith) hδ
  refine rates_lower_of_stationary_layers G S hd (by linarith) hs.1.le hscale hb hu hr hN hn
    hlarge hr' hsize hZ (fun k hk => ?_)
  exact hp S hS b hb (by linarith) k (hk.trans_eq (by ring))

def Lower192Coarse : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ WithHighProbabilityDegree d fun n G =>
      ∀ s B, Scale d s → Turn d s B → ∀ b, 0 ≤ b → b ≤ Real.log 1.05 →
        Rates G d b (fun y => barrier d s b - C*power d (-0.302) - τ n ≤ y)

theorem barrier_rounding_limit (d : ℕ) :
    Tendsto (fun n => (20*L d+Real.log 4)/N n d) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop.inv_tendsto_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0)).const_mul
      ((20*L d+Real.log 4)*(d:ℝ))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold N
  rw [div_div_eq_mul_div,div_eq_mul_inv]
  rfl

theorem coarse_lower192_of_anchors (ha : ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d fun n G => ∀ s, Scale d s →
      ∃ S : State G, S.val.card = coarseSize n d s) :
    Lower192Coarse := by
  obtain ⟨D,hD,hp⟩ := profile41_proved
  have hZ := graph_estimates independence_upper_proved partition_lower_proved
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [ha,hp,hZ,large_degree] with d ha hp hz hd
  refine ⟨_,barrier_rounding_limit d,?_⟩
  have hA := whp_pair ha hp (C := fun n G =>
    (∀ s, Scale d s → ∃ S : State G, S.val.card = coarseSize n d s) ∧
    (∀ s, Scale d s → coarseLayers G d s D)) (fun _ _ _ x y => ⟨x,y⟩)
  have hB := whp_pair hA hz (C := fun n G =>
    (((∀ s, Scale d s → ∃ S : State G, S.val.card = coarseSize n d s) ∧
    (∀ s, Scale d s → coarseLayers G d s D)) ∧
    (∀ s, Scale d s → graphBounds G d s ∧ lowerSize G d s)))
    (fun _ _ _ x y => ⟨x,y⟩)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd.1
  let T := 2*exp (2*L d+1)+1
  have hT : 1 ≤ T := by dsimp [T]; linarith [exp_nonneg (2*L d+1)]
  refine whp_upgrade hB ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T*d))]
    with n hn G hG s B hs hB b hb hu
  have hN' : T ≤ N n d := (le_div_iff₀ hd').mpr hn
  have hN : 0 < N n d := zero_lt_one.trans_le (hT.trans hN')
  have hnn : 0 < n := by
    have h := mul_pos (zero_lt_one.trans_le hT) hd'
    exact Nat.cast_pos.mp (h.trans_le hn)
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hnn
  have hs' := (scale_sandwich hd.1 hd.2 hs).2.1
  have hsize : 2*exp (s+1) ≤ N n d := by
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_right hs' 1))
      (by norm_num : (0:ℝ) ≤ 2)
    exact he.trans (by dsimp [T] at hN'; linarith)
  have hlog : Real.log 2 ≤ N n d*L d := by
    have he := mul_le_mul (hT.trans hN') (show 1 ≤ L d by linarith [hd.2])
      zero_le_one hN.le
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨S,hS⟩ := hG.1.1 s hs
  have hr := coarse_barrier_rate_lower G S hd.1 hd.2 hs hB hb hu hN hsize hlog hS
    (hG.1.2 s hs) (hG.2 s hs).1.1
  simpa only [mul_assoc] using hr

theorem coarse_lower192_proved : Lower192Coarse :=
  coarse_lower192_of_anchors coarse_anchors_proved

end
end Transition.Relaxed

#print axioms Transition.Relaxed.coarse_barrier_rate_lower
#print axioms Transition.Relaxed.short_barrier_rate_lower
#print axioms Transition.Relaxed.coarse_lower192_proved
