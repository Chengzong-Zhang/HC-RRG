import Transition.BarrierPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

theorem zoom_measurable (d : ℕ) (s b a v : ℝ) :
    Measurable (fun y => max (zoomSlope d s b a v y) 0) := by
  unfold zoomSlope slope h
  fun_prop

theorem barrier_limit {V S A B : ℕ → ℝ}
    (hv : Tendsto (fun d => L d*V d) atTop (𝓝 0))
    (hc : ∀ᶠ d in atTop, ZoomBox d (S d) (B d) (A d) (V d)) :
    Tendsto (fun d => barrier d (S d) (B d+V d)/height d (V d)) atTop (𝓝 (4/3)) := by
  have hsub {x : ℝ} (hx : x ∈ uIoc (-4:ℝ) 4) : x ∈ Icc (-4:ℝ) 4 := by
    rw [uIoc_of_le (by norm_num : (-4:ℝ) ≤ 4)] at hx
    exact ⟨hx.1.le,hx.2⟩
  let F := fun (d : ℕ) (x : ℝ) => max (zoomSlope d (S d) (B d) (A d) (V d) x) 0
  have ht : Tendsto (fun d => ∫ x in (-4:ℝ)..4, F d x) atTop
      (𝓝 (∫ x in (-4:ℝ)..4, max (1-x^2) 0)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := F) (fun _ => 1)
    · exact Eventually.of_forall fun d => (zoom_measurable d (S d) (B d) (A d) (V d)).aestronglyMeasurable
    · exact hc.mono fun d h => Eventually.of_forall fun x hx => zoom_bound h (hsub hx)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun x hx => (zoom_point_limit hv hc (hsub hx)).max tendsto_const_nhds
  rw [parabola_integral] at ht
  exact ht.congr' (hc.mono fun d hd => (barrier_integral hd).symm)

/-- The three-halves law at the actual critical activity, using the
positive-part integral and the normalized limiting parabola. -/
theorem three_halves_proved : ThreeHalves := by
  intro S B V h hv
  choose! A ha using fun d (hd : 0 < d ∧ 100000000 ≤ L d)
    (hs : Scale d (S d) ∧ Turn d (S d) (B d) ∧ power d (-0.24) ≤ V d) =>
      critical_exists hd.1 hd.2 hs.1 hs.2.1
  have hc := (large_degree.and h).mono fun d hd => ha d hd.1 hd.2
  have hp : ∀ᶠ d in atTop, 0 < V d := by
    filter_upwards [large_degree,h] with d hd h'
    have h0 := hd.1
    exact lt_of_lt_of_le (by unfold power; positivity) h'.2.2
  exact barrier_limit hv (zoom_eventually hc hp hv)

end
end Transition
#print axioms Transition.three_halves_proved
