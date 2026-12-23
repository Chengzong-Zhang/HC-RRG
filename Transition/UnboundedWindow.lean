import Transition.UnboundedCut
import Transition.RelaxedAnchorChoice
import Transition.UnboundedCoverage
import Transition.UnboundedReady
import Transition.UnboundedSemantic
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

/-- A single graph event handles the entire unbounded interval. The
smaller basin may depend on the activity, but no activity mesh is used here. -/
theorem wide_cuts_proved : WideInput := by
  filter_upwards [wide_ready_proved] with d hd
  refine whp_pair hd hd ?_
  intro n hdn G hh _ z hz
  obtain ⟨hd',hL,hN,hl,hpoly,s,D,hs,hp,he,hS⟩ := hh
  haveI : NeZero n := ⟨(hd'.trans hdn).ne'⟩
  obtain ⟨S,hsize,hlow,hsmall⟩ := hS z hz
  exact wide_anchor_cut G S hd' hL hs hN hsize hp he hz hlow hl hpoly hsmall

theorem wide_all_kernels_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ v, 0 < v → v ≤ 0.01/L d → ∀ b, Real.log 1.05 ≤ b → boundedSlow G d v b :=
  wide_all_kernels_of wide_cuts_proved

theorem coarse_all_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s β, Scale d s → Turn d s β → ∀ v : ℝ, power d (-0.2) ≤ v →
      v ≤ 0.01/L d → ∀ b, β+v ≤ b → boundedSlow G d v b :=
  coarse_all_of wide_cuts_proved

theorem coarse_all_semantic_proved : CoarseAllSemantic :=
  coarse_all_semantic_of wide_cuts_proved

theorem slow_window_of_fine (ha : FineAnchors) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s β, Scale d s → Turn d s β → SlowWindow G d β K (1/320) (1/20) :=
  slow_window_of_wide_and_fine wide_cuts_proved ha

theorem strip_input_of_bounded (hb : BoundedStrips) : StripInput :=
  full_strip_of wide_cuts_proved hb

theorem strip_input_of_fine (ha : FineAnchors) : StripInput :=
  strip_input_of_bounded (bounded_strips_of_fine ha)

theorem strip_input_of_sharp (ha : SharpIndependence) : StripInput :=
  strip_input_of_fine (anchors_of_sharp ha)

end
end Transition.Relaxed

#print axioms Transition.Relaxed.wide_cuts_proved
#print axioms Transition.Relaxed.wide_all_kernels_proved
#print axioms Transition.Relaxed.coarse_all_proved
#print axioms Transition.Relaxed.strip_input_of_fine
#print axioms Transition.Relaxed.coarse_all_semantic_proved
#print axioms Transition.Relaxed.slow_window_of_fine
