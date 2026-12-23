import Transition.UnboundedCoverage
import Transition.RelaxedSemantic51
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore Native51
noncomputable section
open Classical

/-- The coarse slow interval has no upper endpoint. This uses actual
activities, point starts, finite matrix multiplication and the Rayleigh quotient. -/
def CoarseAllSemantic : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
    ∀ s β : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 → critical d s 1 β →
    ∀ v : ℝ, (d:ℝ)^(-0.2:ℝ) ≤ v → v ≤ 0.01/Real.log d →
    ∀ z : ℝ, 0 < z → β+v ≤ Real.log z → lower G d v z

theorem coarse_all_semantic_of (hc : WideInput) : CoarseAllSemantic := by
  filter_upwards [coarse_all_of hc] with d hd
  refine whp_pair hd hd ?_
  intro n _ G hg _ s β hs he hb v hv hu z hz hmin
  exact lower_of G v hz (hg s β ⟨hs,he⟩ (critical_one.mp hb) v hv hu (Real.log z) hmin)

/-- Uniform extension of the bounded short-strip estimate whenever its
fine-size anchor availability has been established. -/
theorem slow_window_of_wide_and_fine (hw : WideInput) (ha : FineAnchors) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s β, Scale d s → Turn d s β → SlowWindow G d β K (1/320) (1/20) := by
  obtain ⟨K,hK,hb⟩ := bounded_strips_of_fine ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,wide_all_kernels_of hw,large_degree] with d ht hw hd
  refine whp_pair ht hw ?_
  intro n _ G hG hwide s β hs hβ v hv hu b hlo
  rcases le_total b (Real.log 1.05) with hi|hi
  · obtain ⟨hp,hc⟩ := (hG s hs v hv hu).1 β hβ b hlo hi
    intro P hk hstat hstep
    simpa only [neg_mul] using thin_cut_slow hp hk hstat hstep hc
  · have hL : 0 < L d := by linarith [hd.2]
    have hd' := hd.1
    exact hwide v (lt_of_lt_of_le (by unfold width power; positivity) hv) hu b hi

end
end Transition.Relaxed

