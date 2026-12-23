import Transition.EscapeEntropy
import Transition.ExposureWeight
import Transition.LayerProbability
import Transition.RelaxedUnion

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ} (S B : Finset (Fin n))

theorem paired_ind (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (noInternalPairs S) ≤
      ((n:ℝ)*d+1)^4 * exp (-(S.card:ℝ)^2/(2*N n d)) := by
  refine (pairingProb_mono (test':=layerAdmissible S ∅ ∅ false)
    (fun p hp => ⟨hp,fun _ h => by simp at h,by simp⟩)).trans ?_
  simpa [N] using (four_color_exponential S ∅ ∅ (empty_subset _) (disjoint_empty_right _)
    false hn hd he)

set_option maxHeartbeats 700000 in
theorem paired_fiber (good : Record n d → Prop) (bad : Pairing n d → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (tail : ∀ p : Pairing n d, ∀ _ : noInternalPairs S p,
      good (observe S B true p) →
      (∑ q : ExposureAndIndependent S B true p, if bad q.val then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B true p) ≤ ε) :
    uniformFunctionPairingProb n d (fun p => noInternalPairs S p ∧
      good (observe S B true p) ∧ bad p) ≤ ε * uniformFunctionPairingProb n d (noInternalPairs S) := by
  have h := layer_fiber_weight_general S B true good bad (fun _ => 1)
    (fun _ => zero_le_one) hε tail
  simp only [sum_const,nsmul_eq_mul,mul_one,filter_filter] at h
  unfold uniformFunctionPairingProb
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (le_of_eq ?_).trans h
  apply congrArg (fun s : Finset (Pairing n d) => (s.card:ℝ))
  ext x
  simp

theorem union_fixed {I : Type} (s : Finset I) (E : I → Pairing n d → Prop) {q : ℝ}
    (hb : ∀ i ∈ s, uniformFunctionPairingProb n d (E i) ≤ q) :
    uniformFunctionPairingProb n d (fun p => ∃ i ∈ s, E i p) ≤ s.card*q :=
  Relaxed.union_prob s E hb

theorem paired_zero {E : Pairing n d → Prop} (h : ∀ p, ¬ E p) :
    uniformFunctionPairingProb n d E = 0 := by
  rw [pairingProb_as_mean]
  simp [h]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.paired_fiber
#print axioms Transition.EscapeMarks.paired_ind
