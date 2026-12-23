import Transition.ExposureUniform

namespace Transition
noncomputable section
open Classical Finset Real
variable {n d : ℕ}

def layerTerm (S B : Finset (Fin n)) (σ : Bool) (w : ℝ) (p : Pairing n d) :=
  if noInternalPairs S p ∧ (σ = true → noInternalPairs B p) then
    (1+w)^(remaining S B p).card else 0

def layerPairs (n m i : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (((univ : Finset (Fin n)).powersetCard m) ×ˢ ((univ : Finset (Fin n)).powersetCard i)).filter
    fun x => Disjoint x.1 x.2

def pairingLayerMass (σ : Bool) (m i : ℕ) (w : ℝ) (p : Pairing n d) :=
  ∑ x ∈ layerPairs n m i, layerTerm x.1 x.2 σ w p

end
end Transition
