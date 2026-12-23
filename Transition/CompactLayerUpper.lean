import Transition.RelaxedUpper
import Transition.RelaxedUpperWeight

namespace Transition.Relaxed
open Classical Filter P8Hardcore Real
open scoped Topology
noncomputable section

/-- Uniform first-moment layer bound on the compact interval in §20.1. -/
def CompactLayers (B : ℝ) (d n : ℕ) (G : Graph n) : Prop :=
  ∀ s, Scale d s → ∀ S : State G, S.val.card = coarseSize n d s →
    ∀ b : ℝ, 0 ≤ b → b ≤ log B → ∀ j : ℕ, (j:ℝ) ≤ log B * N n d →
      W G S false j (exp b) ≤ exp (N n d * (layerProfile d s 0 (j/N n d) b + 1))

def CompactLayerUpper : Prop :=
  ∀ B : ℝ, 1 < B → ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (CompactLayers B d)

theorem compact_layer_upper_proved : CompactLayerUpper := by
  intro B hB
  let J := max 1 (log B)
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have hLd : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_degree, coarse_rate, budget_eventually (by norm_num : (0:ℝ)<6),
    hLd.eventually (eventually_ge_atTop J),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop J),
    (neg_power_limit (by norm_num : (0:ℝ)<0.33)).eventually
      (eventually_le_nhds (by positivity : 0 < 1/(8*J))),
    (neg_power_limit (by norm_num : (0:ℝ)<0.302)).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ)<1/4)),
    (neg_power_limit (by norm_num : (0:ℝ)<2/3)).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))]
    with d hd hrate hbudget hJL hJd hδ hE hκ
  obtain ⟨s,hs,_,hscale⟩ := scale_exists_bounds hd.1 hd.2
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hδ₀ : 0 < power d (-0.33) := Real.rpow_pos_of_pos hd₀ _
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hterm : (2*J+2*s)*(1/(d:ℝ)) ≤ power d (-(2/3)) := by
    refine le_trans ?_ hbudget
    rw [mul_one_div, div_le_div_iff_of_pos_right hd₀]
    nlinarith only [hJL,hscale,mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L d by linarith)]
  have htotal : 2*power d (-0.302) + 2*power d (-0.33)*J + power d (-(2/3)) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 8*J by positivity)).mp hδ
    linarith only [h,hE,hκ]
  have hp := upper_whp (a := power d (-0.302)) (E := 2*power d (-0.302))
    false (log B) hd.1 hd.2 hs hδ₀ (Real.rpow_pos_of_pos hd₀ _) (by linarith only [hrate])
  refine whp_upgrade hp ?_
  filter_upwards [ready_eventually hd.1 hδ₀ hδ₀] with n hready G hG t ht S hS b hb hβ j hj
  rw [scale_unique hd.1 ht hs] at hS ⊢
  have hready' : 1 ≤ N n d*power d (-0.33) := by
    linarith only [hready.2.1, log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hready.1)]
  have hN : 0 ≤ N n d := by unfold N; positivity
  have hj' := hj.trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (log B)) hN)
  have hjn : j ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hj'.trans ((mul_le_mul_of_nonneg_right hJd hN).trans_eq ?_)
    rw [N, mul_div_cancel₀ _ hd₀.ne']
  have hw := W_upper_radius hready.1 hd.1 hs.1.le hready' hδ₀.le le_rfl hterm
    hG S hS hb hβ hj' hjn
  refine hw.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hN))
  simp only [Bool.false_eq_true, if_false]
  linarith only [htotal]

end
end Transition.Relaxed

#print axioms Transition.Relaxed.compact_layer_upper_proved
