import Transition.GeometryProbability
import Transition.GeometryBounded
import Transition.GeometryWeighted
import Transition.GeometrySemantic
import Transition.JointCounts

namespace Transition
open Real Filter Finset
noncomputable section
open Classical

theorem joint_bound_whp {κ : ℝ} (hκ : 0 < κ) (hk : κ ≤ 0.01) :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d (JointProperty d κ) := by
  refine joint_bound_of_pairing ?_ hκ hk
  intro n d S T hST hn hd he κ' hnonpos k
  exact pairingProb_joint_le S T hST hn hd he hnonpos (show (-6:ℝ) ≤ 0 by norm_num)
    k (0.001*L d*T.card)

theorem lemma63_proved : Lemma63 := by
  intro C hC
  exact joint_bound_whp (jointKappa_range hC).1 (jointKappa_range hC).2

theorem lemma63_semantic_proved : Lemma63Semantic :=
  joint_semantic_of_whp lemma63_proved

open P8Hardcore


/-- R2 1357–1366, including all fixed maximum-degree caps. -/
theorem bounded_degree_sets_whp (K : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (fun n G =>
      ∀ S : Finset (Fin n), (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ K) →
      S.card ≤ 2.01*(n:ℝ)*L d/d) :=
  bounded_degree_sets_of_joint joint_bound_whp K

end
end Transition

#print axioms Transition.lemma63_proved
#print axioms Transition.lemma63_semantic_proved
#print axioms Transition.bounded_degree_sets_whp

