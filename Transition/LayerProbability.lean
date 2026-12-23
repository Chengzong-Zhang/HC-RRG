import Transition.PairingCondition

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ}

theorem pairingProb_as_mean (test : Pairing n d → Prop) :
    uniformFunctionPairingProb n d test =
      (∑ p : Pairing n d, if test p then (1:ℝ) else 0) / Fintype.card (Pairing n d) := by
  unfold uniformFunctionPairingProb
  rw [sum_boole]

theorem pairingProb_mono {test test' : Pairing n d → Prop} (h : ∀ p, test p → test' p) :
    uniformFunctionPairingProb n d test ≤ uniformFunctionPairingProb n d test' := by
  simp only [pairingProb_as_mean]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  by_cases hp : test p
  · rw [if_pos hp,if_pos (h p hp)]
  · rw [if_neg hp]
    split <;> positivity

theorem pairingProb_union {I : Type*} (s : Finset I) (test : I → Pairing n d → Prop) :
    uniformFunctionPairingProb n d (fun p => ∃ i ∈ s, test i p) ≤
      ∑ i ∈ s, uniformFunctionPairingProb n d (test i) := by
  simp only [pairingProb_as_mean,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  by_cases hp : ∃ i ∈ s, test i p
  · obtain ⟨i,hi,h₀⟩ := hp
    have h := single_le_sum (f := fun i => if test i p then (1:ℝ) else 0)
      (fun j _ => by dsimp only; split <;> positivity) hi
    dsimp only at h
    rw [if_pos h₀] at h
    rw [if_pos ⟨i,hi,h₀⟩]
    exact h
  · rw [if_neg hp]
    exact sum_nonneg fun i _ => by split <;> positivity

theorem pairingProb_markov (f : Pairing n d → ℝ) (hf : ∀ p, 0 ≤ f p)
    {a : ℝ} (ha : 0 < a) :
    uniformFunctionPairingProb n d (fun p => a ≤ f p) ≤
      ((∑ p, f p) / Fintype.card (Pairing n d)) / a := by
  rw [pairingProb_as_mean,div_right_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_div]
  apply sum_le_sum
  intro p _
  split
  · exact (one_le_div ha).mpr ‹a ≤ f p›
  · exact div_nonneg (hf p) ha.le

end
end Transition
