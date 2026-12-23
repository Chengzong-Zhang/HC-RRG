import Transition.CandidateDeviation
import Transition.LayerProbability

namespace Transition
noncomputable section
open Classical Real Finset
variable {n d : ℕ}

def firstGood (B : Finset (Fin n)) (σ : Bool) (η : ℝ) (r : Record n d) : Prop :=
  σ = true → (1-η)*((n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) ≤
    (untouched B r).card

theorem firstGood_failure (S B : Finset (Fin n)) (hn : 0 < n) (hd : 0 < d)
    (hB : 2*B.card ≤ n) {η : ℝ} (hη : 0 < η)
    (hv : 0 < (n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) :
    let v := (n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)
    uniformFunctionPairingProb n d (fun p => noInternalPairs B p ∧
      ¬ firstGood B true η (observe S B true p)) ≤
      2*((n:ℝ)*d+1)*exp (-((η*v)^2/(4*(v+η*v)))) := by
  have h := first_exposure_failure S B hn hd hB (mul_pos hη hv)
  dsimp only at h ⊢
  refine le_trans (pairingProb_mono ?_) h
  rintro p ⟨hp,hp'⟩
  have hef : (untouched B (observe S B true p)).card <
      (1-η)*((n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) := by
    simpa [firstGood,not_le] using hp'
  exact ⟨hp,by linarith only [hef]⟩

end
end Transition
