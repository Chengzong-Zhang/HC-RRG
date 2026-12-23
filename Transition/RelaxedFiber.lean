import Transition.CandidateFirst
import Transition.RelaxedUpper
import Transition.LayerBadWeight
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical

def insertionLevel {n d : ℕ} (σ : Bool) (i : ℕ) (η y : ℝ)
    (S _B : Finset (Fin n)) (r : Record n d) :=
  insertBase (V:=Fin n) σ i (N n d) η * exp (-theta y * (residual S r).card/N n d)

def FiberEstimate (n d m i : ℕ) (σ : Bool) (η y R : ℝ) :=
  ∀ S B, (S,B) ∈ layerPairs n m i → ∀ p : Transition.Pairing n d,
    noInternalPairs S p → firstGood B σ η (observe S B σ p) →
    (σ = true → noInternalPairs B p) →
    insertionLevel σ i η y S B (observe S B σ p) ≤
      (1-η)*(candidateVertices S B σ p).card * insertionMean S B σ p ((1+exp y)⁻¹) ∧
    exposureTailBound S B σ p ((1+exp y)⁻¹) η ≤ exp (-(N n d*R))

end
end Transition.Relaxed
