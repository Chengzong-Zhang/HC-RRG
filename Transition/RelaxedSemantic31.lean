import Transition.RelaxedNative31
namespace Transition.Relaxed
open Real Filter Finset Native31
noncomputable section
open Classical

def Lemma31Semantic : Prop :=
  ∀ᶠ d : ℕ in atTop, (∃! w : ℝ, 0 < w ∧ w*exp w = exp 1*d/2) ∧
    ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, Even (n*d) →
        0 < count (simple n d) ∧
        ∀ w : ℝ, 0 < w → w*exp w = exp 1*d/2 →
        ∀ m : ℕ, Real.log d/d ≤ (m:ℝ)/n → (m:ℝ)/n ≤ (2*w-(d:ℝ)^(-0.35:ℝ))/d →
        ∀ T : Finset (Fin n) → Pairing n d → Prop, admissible T m K →
          count (fun q => ¬ success T m C q) / Fintype.card (Pairing n d) ≤ ε ∧
          count (fun q => simple n d q ∧ ¬ success T m C q) / count (simple n d) ≤ ε

theorem lemma31_semantic_of (h : Lemma31) : Lemma31Semantic := by
  filter_upwards [h] with d hd
  refine ⟨hd.1,fun K => ⟨switchRadius d K,(hd.2 K).1,?_⟩⟩
  intro ε hε
  filter_upwards [(hd.2 K).2 ε hε] with n hn he
  obtain ⟨hs,hh⟩ := hn he
  have hp : 0 < count (simple n d) := by
    unfold uniformFunctionPairingProb at hs
    rw [div_eq_mul_inv] at hs
    exact pos_of_mul_pos_left hs (by positivity)
  refine ⟨hp,?_⟩
  intro w hw hwe m hlo hhi T ht
  obtain ⟨h1,h2⟩ := hh w ⟨hw,hwe⟩ m hlo hhi T (test_of T hs ht)
  have hi (q : Pairing n d) : ¬success T m (switchRadius d K) q → ¬twoReach T m K q :=
    mt (success_of T q)
  constructor
  · exact (pairingProb_mono hi).trans h1
  · rw [← cond_count _ _ hs]
    exact (div_le_div_of_nonneg_right (pairingProb_mono (fun q h => ⟨h.1,hi q h.2⟩)) hs.le).trans h2

theorem lemma31_semantic_proved : Lemma31Semantic := lemma31_semantic_of lemma31_proved
end
end Transition.Relaxed
#print axioms Transition.Relaxed.lemma31_semantic_proved
