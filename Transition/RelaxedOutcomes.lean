import Transition.RelaxedVacancyFamily
import Transition.RelaxedAvoidance
import Transition.RelaxedTurning

namespace Transition.Relaxed
open P8Hardcore Real Filter
noncomputable section
open Classical

/-- The combinatorial and partition bounds used for both turning points
hold simultaneously under the original graph law. -/
theorem graph_estimates_proved : GraphEstimates :=
  graph_estimates independence_upper_proved partition_lower_proved

theorem anchors_from_short (h : ShortLayers) : FineAnchors := by
  obtain ⟨C,_,hh⟩ := h
  filter_upwards [large_degree,ordered_thresholds,hh] with d hd ht he
  intro ε hε
  obtain ⟨m,hm⟩ := he ε hε
  refine ⟨m,fun n hn hp hdn => le_trans (hm n hn hp hdn) (prob_mono ?_)⟩
  intro G hG s hs
  obtain ⟨⟨b,hb,_⟩,⟨a,ha,_⟩,_⟩ := ht s hs
  have hn' : 0 < N n d :=
    div_pos (Nat.cast_pos.mpr (hd.1.trans hdn)) (Nat.cast_pos.mpr hd.1)
  constructor
  · simp only [anchorSize,Bool.false_eq_true,if_false,if_true]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (fine_order hd.1 hd.2) s) hn'.le)
  · intro σ
    cases σ
    · exact ((hG s hs a).2 ha).1
    · exact ((hG s hs b).1 hb).1

theorem turning_of_layers (h : ShortLayers) (hc : Profile41) :
    Theorem51 ∧ Corollary53 ∧ BoundedStrips := by
  have hs := bounded_strips h hc graph_estimates_proved
  exact ⟨theorem51_of_profiles (anchors_from_short h) hc graph_estimates_proved,
    corollary53_of_strips hs,hs⟩

theorem turning_of_sharp (h : SharpIndependence) (hc : Profile41) : Theorem51 :=
  theorem51_of_profiles (anchors_of_sharp h) hc graph_estimates_proved

theorem partition_lower_uniform :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
      ∀ z : ℝ, 1 ≤ z → exp ((1/128)*N n d*(L d)^2) ≤ partition G (fun _ => z) := by
  filter_upwards [large_degree] with d hd
  intro ε hε
  obtain ⟨m,hm⟩ := many_insertions hd.1 hd.2 ε hε
  exact ⟨m,fun n hn he hdn => le_trans (hm n hn he hdn)
    (prob_mono (fun G h z hz => (count_partition G hd.1 hd.2 hdn h).trans (partition_mono G hz)))⟩
end
end Transition.Relaxed
