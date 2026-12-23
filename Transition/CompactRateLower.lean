import Transition.CompactLayerUpper
import Transition.BarrierLayerLower
import Transition.RelaxedAnchorCoarse
import Transition.RelaxedCompact
import Transition.RelaxedPartition
import Transition.CoarseExposure

namespace Transition.Relaxed
open P8Hardcore Real Filter
open scoped Topology
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

private theorem compact_basin_small {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)
    (S : State G) {z B cZ : ℝ} {j : ℕ}
    (hd : 0 < d) (hL : 1 ≤ L d) (hN : 1 ≤ N n d)
    (hz : 1 ≤ z) (hB : z ≤ B) (hC : 4*B+1 ≤ cZ*L d)
    (hsize : (S.val.card:ℝ) ≤ 2*L d*N n d) (hjn : j ≤ n) (hj : (j:ℝ) ≤ z*N n d)
    (hZ : exp (cZ*N n d*(L d)^2) ≤ partition G (fun _ => 1)) :
    ExitPath.mass (law G z) (basin G S j) ≤ 1/2 := by
  have hZ' := hZ.trans (partition_mono G hz)
  have h := basin_upper G S j (zero_lt_one.trans_le hz)
  rw [Fintype.card_fin] at h
  refine h.trans ((div_le_iff₀ ((exp_pos _).trans_le hZ')).mpr ?_)
  refine (basin_scale hd hL (zero_le_one.trans hz) hjn hj hsize).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ' (by norm_num : (0:ℝ) ≤ 1/2))
  rw [show (1/2:ℝ) = exp (-Real.log 2) by
    rw [exp_neg,exp_log (by norm_num)]; norm_num, ← exp_add, exp_le_exp]
  have hA : 1 ≤ N n d*L d := one_le_mul_of_one_le_of_one_le hN hL
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [hA,hlog,mul_le_mul_of_nonneg_right (show 4*z+1 ≤ cZ*L d by linarith)
    (show 0 ≤ N n d*L d by linarith)]

/-- The lower inequality for both rates in the compact-activity statement of §20.1. -/
def CompactRateLower : Prop :=
  ∀ B : ℝ, 1 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d fun _ G => ∀ z : ℝ, 1 ≤ z → z ≤ B →
      Rates G d (log z) (fun y => L d * I z - C*(1+log z*log (L d)) ≤ y)

theorem compact_rate_lower_proved : CompactRateLower := by
  intro B hB
  let C : ℝ := 6 + (log B)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₂ : 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (log B)]
  refine ⟨C,hC,?_⟩
  obtain ⟨cZ,hcZ,hpart⟩ := partition_lower_proved
  have hLd : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [compact_layer_upper_proved B hB, coarse_anchors_proved, hpart, large_degree,
    hLd.eventually (eventually_ge_atTop ((4*B+1)/cZ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log B))]
    with d hu ha hZ hd hZsize hbd
  obtain ⟨s,hs,_,hscale⟩ := scale_exists_bounds hd.1 hd.2
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hp := whp_pair (whp_and hu (whp_and ha hZ)) (whp_and hu (whp_and ha hZ))
    (C := fun n G => d < n ∧ CompactLayers B d n G ∧
      (∀ s, Scale d s → ∃ S : State G, S.val.card = coarseSize n d s) ∧
      exp (cZ*N n d*(L d)^2) ≤ partition G (fun _ => 1))
    (fun _ hn _ h _ => ⟨hn,h⟩)
  refine whp_upgrade hp ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L d*d))]
    with n hn G hG z hz hzb
  have hN : L d ≤ N n d := (le_div_iff₀ hd₀).mpr hn
  have hN₀ : 0 < N n d := zero_lt_one.trans_le (hL.trans hN)
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (hd.1.trans hG.1)
  obtain ⟨S,hS⟩ := hG.2.2.1 s hs
  let b := log z
  let j := ⌊b*N n d⌋₊
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hb : 0 ≤ b := log_nonneg hz
  have hbB : b ≤ log B := Real.log_le_log hz₀ hzb
  have hbz : exp b = z := exp_log hz₀
  have hj : (j:ℝ) ≤ b*N n d := Nat.floor_le (by positivity)
  have hjB := hj.trans (mul_le_mul_of_nonneg_right hbB hN₀.le)
  have hjn : j ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hjB.trans ((mul_le_mul_of_nonneg_right hbd hN₀.le).trans_eq ?_)
    rw [N,mul_div_cancel₀ _ hd₀.ne']
  have hjz : (j:ℝ) ≤ z*N n d := hj.trans (mul_le_mul_of_nonneg_right
    (show b ≤ z by linarith [Real.log_le_sub_one_of_pos hz₀]) hN₀.le)
  have hsize : (S.val.card:ℝ) ≤ 2*L d*N n d := by
    rw [hS]
    exact anchorSize_le_scale hN₀.le hscale (by linarith) (by unfold power; positivity)
  have hsmall := compact_basin_small G S hd.1 hL (hL.trans hN) hz hzb
    (by linarith only [(div_le_iff₀ hcZ).mp hZsize]) hsize hjn hjz hG.2.2.2
  have hw := (W_order G S (exp_pos b) j).trans (hG.2.1 s hs S hS b hb hbB j hjB)
  let D := -N n d * (layerProfile d s 0 ((j:ℝ)/N n d) b + 1)
  have hr := rates_lower_of_layer_drop_general G S (D := D) hb hN₀ (Nat.zero_le j)
    (by simpa only [hbz] using hsmall)
    (by rw [W_zero, mul_one]; simpa only [D, neg_mul, neg_neg] using hw)
  obtain ⟨hg,t,ht,ht₀,h₁,h₂⟩ := hr
  have hp := floor_profile hd.1 hd.2 hs hb hN₀
  rw [hbz] at hp
  have hround : s/N n d ≤ 2 := (div_le_iff₀ hN₀).mpr (by linarith only [hscale,hN])
  have hlog : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hround' : log 4 / N n d ≤ 2 :=
    (div_le_iff₀ hN₀).mpr (by linarith only [hlog,hL,hN])
  have hb₂ : b^2 ≤ (log B)^2 := pow_le_pow_left₀ hb hbB _
  have hprod := mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hb (log_nonneg hL))
  have hbound : L d * I z - C*(1+b*log (L d)) ≤ (D-log 4)/N n d := by
    dsimp only [D]
    rw [sub_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hN₀.ne']
    dsimp only [C] at hprod ⊢
    linarith only [hp,hround,hround',hb₂,hprod]
  exact ⟨hg,t,ht,ht₀,hbound.trans h₁,hbound.trans h₂⟩

end
end Transition.Relaxed

#print axioms Transition.Relaxed.compact_rate_lower_proved
