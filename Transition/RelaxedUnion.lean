import Transition.PairingCondition
import Transition.ExposureUniform

namespace Transition.Relaxed
noncomputable section
open Classical Finset
variable {n d : ℕ}

theorem union_prob {A : Type} (I : Finset A) (E : A → Pairing n d → Prop) {q : ℝ}
    (h : ∀ i ∈ I, uniformFunctionPairingProb n d (E i) ≤ q) :
    uniformFunctionPairingProb n d (fun p => ∃ i ∈ I, E i p) ≤ I.card*q := by
  let f (i : A) := univ.filter (E i)
  have he : @Finset.filter _ (fun p => ∃ i ∈ I, E i p)
      (fun _ => Classical.propDecidable _) univ = I.biUnion f := by
    ext p
    simp [f]
  unfold uniformFunctionPairingProb
  rw [he]
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_biUnion_le (s:=I) (t:=f))) (Nat.cast_nonneg _)) ?_
  rw [Nat.cast_sum,sum_div]
  exact le_trans (sum_le_sum h) (by simp [nsmul_eq_mul])

theorem no_pairs (p : SimpleFunctionPairing n d) (S : Finset (Fin n))
    (h : (graphOfPairing p).val.IsIndepSet (S : Set (Fin n))) :
    noInternalPairs S p.val := by
  intro x hx hy
  have ha : (graphOfPairing p).val.Adj x.1 (p.val.val x).1 :=
    ((function_pairing_realizes p).2 _ _).mpr ⟨x.2,by cases x; rfl⟩
  exact h hx hy ha.ne ha
end
end Transition.Relaxed
