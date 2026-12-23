import Transition.BarrierMix
namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter Set MeasureTheory
open scoped Topology

def Upper192 (c : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧
    WithHighProbabilityDegree d fun m G =>
      ∀ s B, Scale d s → Turn d s B → ∀ b, 0 ≤ b → b ≤ Real.log 1.05 →
        Rates G d b fun y => y ≤ barrier d s (b+shift d c b) +
          3*shift d c b*max (b-B+shift d c b) 0 + τ m

theorem upper192_of_profiles {c : ℝ} (hc : 0 < c) (he : SpectralProfileInput c) : Upper192 c := by
  filter_upwards [large_degree,gap_estimate_whp hc he] with d hd he'
  refine ⟨fun n => 3*timeAdjustment d n,by simpa using (adjustment_limit d).const_mul 3,
    whp_pair he' he' ?_⟩
  intro n hn G h _ s B hs hB b hb hu
  have hn' : 0 < n := hd.1.trans hn
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn'
  have hp : 0 < N n d := div_pos (Nat.cast_pos.mpr hn') (Nat.cast_pos.mpr hd.1)
  have hgap : 0 < gap G (exp b) := by
    rw [Small.gap_bridge]
    exact gap_positive_general G (exp_pos b)
  obtain ⟨t,hfirst,ht,hm⟩ := mixing_from_gap G (Real.one_le_exp_iff.mpr hb)
    ((Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (by norm_num)))
  have hw := h s B hs hB b hb hu
  unfold gapEstimate at hw
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
  have ha : 0 ≤ timeAdjustment d n := div_nonneg (by positivity) hp.le
  have hcost : (Real.log n + 4) / N n d ≤ 2*timeAdjustment d n := by
    rw [timeAdjustment,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
    linarith
  have hh := div_le_div_of_nonneg_right hm hp.le
  rw [add_assoc,add_div] at hh
  refine ⟨hgap,t,hfirst,ht,?_,?_⟩
  · linarith only [hw,hcost,hh]
  · linarith only [hw,ha]

end
end Transition
#print axioms Transition.upper192_of_profiles
