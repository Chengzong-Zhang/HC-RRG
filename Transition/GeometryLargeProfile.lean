import Transition.GeometryLargeLower
import Transition.GeometryLemma
import Transition.Implications

namespace Transition
open Real Filter P8Hardcore
noncomputable section
open Classical

/-- Simultaneous finite-graph profile consequence of R2 lines 1554–1624. -/
theorem joint_graph_profile {C : ℝ} (hC : 1000 ≤ C) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d fun n G => ∀ s b : ℝ,
    Scale d s → exp b ≤ 1.05 →
    ∀ S T : Finset (Fin n), Disjoint S T → ∀ z : Fin n → ℝ,
    (∀ i ∈ S, jointSmall C ≤ h (b-z i)) →
    (∀ i ∈ T, power d (-(jointSmall C/10000))/2 ≤ h (b-z i) ∧
      h (b-z i) ≤ 2*jointSmall C) →
    (∀ i, (∑ j, adjacencyEntry G i j*h (b-z j)) ≤ z i) →
    let B := ((∑ i ∈ S, h (b-z i)) + ∑ i ∈ T, h (b-z i))/N n d
    let r := (S.card:ℝ)/N n d
    let u := (T.card:ℝ)/N n d
    r ≤ 2.01*L d ∧
      (0.985*L d ≤ B → 1.9*L d ≤ r ∧ 0.48 ≤ h b ∧ r+u < 10*L d ∧
        B ≤ h b*s+power d (-jointKappa C/3)) := by
  have hC' : 1 ≤ C := by linarith
  filter_upwards [large_degree,lemma63_proved C hC',joint_weighted_whp hC,
    joint_profile_from_gibbs hC'] with d hd hj hw h
  refine whp_pair hj hw ?_
  intro n hn G hgraph hweight s b
  have hN : 1 ≤ N n d :=
    (one_le_div (Nat.cast_pos.mpr hd.1 : (0:ℝ)<d)).mpr (Nat.cast_le.mpr hn.le)
  exact h hgraph hweight hN (s:=s) (b:=b)

end
end Transition
#print axioms Transition.joint_graph_profile

