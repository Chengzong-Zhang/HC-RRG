import Transition.UnboundedComparison
import Transition.RelaxedTheorem51
import Transition.ShortProfileProved
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

def WideInput : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G => wideCuts G d

theorem wide_all_kernels_of (hc : WideInput) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ v, 0 < v → v ≤ 0.01/L d → ∀ b, Real.log 1.05 ≤ b → boundedSlow G d v b := by
  filter_upwards [hc,large_degree] with d hw hd
  refine whp_pair hw hw ?_
  intro n hn G h _ v hv hu b hb
  haveI : NeZero n := ⟨(hd.1.trans hn).ne'⟩
  exact wide_slow G hd.2 hv hu hb h

theorem full_strip_of (hc : WideInput) (hb : BoundedStrips) : StripInput := by
  obtain ⟨K,hK,hb⟩ := hb
  refine ⟨K,1/320,1/20,hK,by norm_num,by norm_num,?_⟩
  filter_upwards [hb,hc,large_degree] with d ht hw hd
  refine whp_pair ht hw ?_
  intro n hdn G hh hwide s β hs hβ v hv hu b hlo
  rcases le_total b (Real.log 1.05) with hi|hi
  · exact (hh s hs v hv hu).1 β hβ b hlo hi
  · have hL : 0 < L d := by linarith [hd.2]
    have hd' := hd.1
    have hv' : 0 < v := lt_of_lt_of_le (by unfold width power; positivity) hv
    haveI : NeZero n := ⟨(hd.1.trans hdn).ne'⟩
    exact wide_to_bounded G hd.2 hv' hu hi hwide

/-- The entire activity range at the coarse turning scale, uniform in the kernel. -/
theorem coarse_all_of (hc : WideInput) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s β, Scale d s → Turn d s β → ∀ v : ℝ, power d (-0.2) ≤ v →
      v ≤ 0.01/L d → ∀ b, β+v ≤ b → boundedSlow G d v b := by
  filter_upwards [theorem51_proved.2.2.2,wide_all_kernels_of hc,large_degree] with d ht hw hd
  refine whp_pair ht hw ?_
  intro n hdn G hh hwide s β hs hβ v hv hu b hlo
  rcases le_total b (Real.log 1.05) with hi|hi
  · exact (hh s hs v hv hu).1 β hβ b hlo hi
  · have hd' := hd.1
    exact hwide v (lt_of_lt_of_le (by unfold power; positivity) hv) hu b hi

theorem bounded_strips_of_fine (ha : FineAnchors) : BoundedStrips :=
  bounded_strips (short_layers_of_anchors short_anchor_profiles_proved ha)
    profile41_proved graph_estimates_proved

end
end Transition.Relaxed
