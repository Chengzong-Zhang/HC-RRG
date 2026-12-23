import Transition.FineAnchors
import Transition.UnboundedWindow
import Transition.BarrierShortLower

namespace Transition.Relaxed
open P8Hardcore Filter
noncomputable section

theorem lemma52_proved : ShortLayers :=
  short_layers_of_anchors short_anchor_profiles_proved Fine.fine_anchors_proved

theorem corollary53_proved : Corollary53 :=
  corollary53_of_profiles lemma52_proved profile41_proved graph_estimates_proved

theorem strip_input_proved : StripInput :=
  strip_input_of_fine Fine.fine_anchors_proved

theorem slow_window_proved :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s β, Scale d s → Turn d s β → SlowWindow G d β K (1/320) (1/20) :=
  slow_window_of_fine Fine.fine_anchors_proved

theorem fine_lower192_proved : Lower192Fine :=
  fine_lower192_of_anchors Fine.fine_anchors_proved

end
end Transition.Relaxed

#print axioms Transition.Relaxed.lemma52_proved
#print axioms Transition.Relaxed.corollary53_proved
#print axioms Transition.Relaxed.strip_input_proved
#print axioms Transition.Relaxed.slow_window_proved
#print axioms Transition.Relaxed.fine_lower192_proved
