import Transition.PairingBridge

namespace Transition
noncomputable section
open Classical P8Hardcore

def graphOfPairing {n d : ℕ} (p : SimpleFunctionPairing n d) : RegularGraph d n :=
  graphOfSimplePairing (simplePairingEquiv n d p)

def uniformFunctionPairingProb (n d : ℕ) (test : Pairing n d → Prop) : ℝ :=
  ((Finset.univ.filter test).card : ℝ) / Fintype.card (Pairing n d)

def countSimpleFunctionPairings (n d : ℕ) (event : Graph n → Prop) : ℕ :=
  (Finset.univ.filter (fun p : SimpleFunctionPairing n d => event (graphOfPairing p).val)).card

theorem count_simple_functions_eq (n d : ℕ) (event : Graph n → Prop) :
    countSimpleFunctionPairings n d event = simplePairingCount d n event := by
  unfold countSimpleFunctionPairings simplePairingCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((simplePairingEquiv n d).subtypeEquiv (fun _ => Iff.rfl))

/-- The uniform law on function-valued pairings conditioned on simplicity
has precisely the uniform labeled regular graph law as its pushforward. -/
theorem function_pairing_conditional_uniform (n d : ℕ) (event : Graph n → Prop) :
    (countSimpleFunctionPairings n d event : ℝ) / Fintype.card (SimpleFunctionPairing n d) =
      uniformProb d n event := by
  rw [count_simple_functions_eq, Fintype.card_congr (simplePairingEquiv n d)]
  exact conditional_simple_pairing_uniform d n event

theorem function_pairing_realizes {n d : ℕ} (p : SimpleFunctionPairing n d) :
    Realizes (graphOfPairing p).val (pairingEquiv n d p.val) :=
  (simplePairingEquiv n d p).property.choose_spec

set_option maxHeartbeats 800000 in
theorem function_pairing_bad {n d : ℕ} (event : Graph n → Prop) (bad : Pairing n d → Prop)
    (hw : ∀ p : SimpleFunctionPairing n d, ¬ event (graphOfPairing p).val → bad p.val) :
    simpleAndFailureProbability d n event ≤ uniformFunctionPairingProb n d bad := by
  let A := {p : SimpleFunctionPairing n d // ¬ event (graphOfPairing p).val}
  let B := {p : Pairing n d // bad p}
  let e : A ↪ B :=
    ⟨fun p => ⟨p.val.val, hw p.val p.property⟩, fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun q : B => q.val) h))⟩
  have hc := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc
  unfold uniformFunctionPairingProb simpleAndFailureProbability
  rw [← pairing_card, ← count_simple_functions_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold countSimpleFunctionPairings
  convert hc using 1 <;>
    (apply congrArg Finset.card; ext p; simp only [Finset.mem_filter])

theorem function_pairing_transfer {n d : ℕ} (event : Graph n → Prop) (bad : Pairing n d → Prop)
    (hw : ∀ p : SimpleFunctionPairing n d, ¬ event (graphOfPairing p).val → bad p.val)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (hs : α ≤ functionSimplicityProbability n d)
    (hb : uniformFunctionPairingProb n d bad ≤ α * ε) :
    1 - ε ≤ uniformProb d n event :=
  regularGraph_probability_of_pairing d n event α ε hα hε
    ((function_simplicity_eq n d) ▸ hs) ((function_pairing_bad event bad hw).trans hb)

theorem function_pairing_whp (d : ℕ) (event : ∀ n, Graph n → Prop)
    (bad : ∀ n, Pairing n d → Prop)
    (hw : ∀ (n : ℕ) (p : SimpleFunctionPairing n d),
      ¬ event n (graphOfPairing p).val → bad n p.val)
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
      Even (n*d) → uniformFunctionPairingProb n d (bad n) ≤ η) :
    WithHighProbabilityDegree d event := by
  intro ε hε
  obtain ⟨α,hα,hs⟩ := simplicityInput_proved d
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hs.and (ht (α*ε) (mul_pos hα hε)))
  refine ⟨N,fun n hn he _ => ?_⟩
  exact function_pairing_transfer (event n) (bad n) (hw n) hα hε.le
    ((hN n hn).1 he) ((hN n hn).2 he)

def FunctionPairingConditioning : Prop :=
  ∀ (n d : ℕ) (event : Graph n → Prop),
    (countSimpleFunctionPairings n d event : ℝ) / Fintype.card (SimpleFunctionPairing n d) =
      uniformProb d n event

theorem functionPairingConditioning_proved : FunctionPairingConditioning :=
  function_pairing_conditional_uniform

end
end Transition
