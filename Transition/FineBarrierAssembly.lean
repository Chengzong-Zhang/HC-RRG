import Transition.FineBarrierBase
import Transition.FineRoots
import Transition.GeometryVacancyFineNearSubsequence
import Transition.CompactRateAssembly

namespace Transition
noncomputable section
open Classical Filter P8Hardcore Field.Fine.Refined

def ExclusionEvent : Prop :=
  ∀ᶠ d in atTop, ∃ P, Exclusion d P ∧ WithHighProbabilityDegree d P

theorem base_gap_of_exclusion (h : ExclusionEvent) : BaseGapAtOne := by
  filter_upwards [degree_large,Field.Fine.regime_eventually,h,gap_one_of_short]
    with d q r hP he
  obtain ⟨P,hP,hg⟩ := hP
  obtain ⟨s,B,hs,hB⟩ := r.2.2.1
  exact Relaxed.whp_upgrade hg (he s B hs hB P
    (mode_subsequence q r hs (Or.inl ⟨rfl,rfl⟩) hP))

theorem spectral_profile_of_exclusion (h : ExclusionEvent) :
    SpectralProfileInput (jointKappa 1000/10) := by
  apply profile_input
  filter_upwards [h,base_gap_of_exclusion h] with d he hb
  obtain ⟨P,hP,hg⟩ := he
  exact ⟨P,hP,Relaxed.whp_and hg hb⟩

theorem theorem192_of_exclusion (h : ExclusionEvent) : Theorem192 := by
  have hk := jointKappa_range (by norm_num : (1:ℝ) ≤ 1000)
  exact Relaxed.theorem192_of_anchors_and_spectral (by linarith) (by linarith)
    Fine.fine_anchors_proved (spectral_profile_of_exclusion h)

theorem theorem13_of_exclusion (h : ExclusionEvent) : Theorem13 :=
  slow_of_strip Relaxed.strip_input_proved (theorem192_of_exclusion h) three_halves_proved

theorem theorem201_of_exclusion (h : ExclusionEvent) : Theorem201 :=
  theorem201_of_base_and_derivative (base_gap_of_exclusion h)
    (fun B hB => compact_derivative_whp B hB.le)

end
end Transition
#print axioms Transition.base_gap_of_exclusion
#print axioms Transition.theorem192_of_exclusion
#print axioms Transition.theorem13_of_exclusion
#print axioms Transition.theorem201_of_exclusion
