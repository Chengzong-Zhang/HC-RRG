import Transition.LayerProfileProved
import Transition.FineSemantic
import Transition.FixedActivitySemantic

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
noncomputable section
set_option maxHeartbeats 2000000

-- Revised B.1, independent finite weighted sum with the m0 anchor count.
def LayerWeights : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    Native11.graphEvent d fun n G =>
      ∀ s : ℝ, 0 < s → Real.log (Real.exp 1*d/s) = s/2 →
      ∀ σ : Bool, ∀ S : State G,
        S.val.card = ⌊(s-(d:ℝ)^(-0.33:ℝ))*((n:ℝ)/d)⌋₊ →
        ∀ H : Graph n,
          (∀ u v, H.Adj u v ↔ G.Adj u v ∧ (σ = true ∨ u ∈ S.val ∨ v ∈ S.val)) →
          ∀ z : ℝ, 1 ≤ z → z ≤ 1.05 → ∀ j : ℕ, (j:ℝ) ≤ 0.09*((n:ℝ)/d) →
            let a := (j:ℝ)/((n:ℝ)/d)
            let W := (∑ X : State H with (X.val \ S.val).card = j, z^X.val.card)/(1+z)^S.val.card
            0 < W ∧
              |Real.log W/((n:ℝ)/d) - (a*log (exp 1*d/a)+a*log z
                -(if σ then (1:ℝ) else 0)*a^2/2+s*log ((1+exp (log z-a))/(1+z)))| ≤
              C*(d:ℝ)^(-0.302:ℝ)

theorem layerWeights : LayerWeights := by
  obtain ⟨C,hC,h⟩ := Relaxed.profile41_semantic_proved
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with d hd
  exact Native11.graphEvent_mono hd (fun n G hg s hs he => hg s ⟨hs,he⟩)

end
end HC_RRG

#print axioms HC_RRG.layerWeights
