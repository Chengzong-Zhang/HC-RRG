import Transition.PaperProof
import HC_RRGFiniteTransport

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
noncomputable section

-- The observables used in 1.1, 3.1 and 5.1 refer to the same discrete chain.
theorem heat_tv_coherence {n : ℕ} (G : Graph n) {z : ℝ} (hz : 0 < z)
    (t : ℕ) (X : State G) :
    Relaxed.Native51.tv (heatBath G z) (literalMass G z) t X = Native11.tv G z X t := by
  rw [Native11.tv_eq G z hz X t, ← Native12.distance_eq G z hz t X]
  unfold Native12.distance
  rw [Native142.clock_eq G z hz]

theorem heat_rayleigh_coherence {n : ℕ} (G : Graph n) {z : ℝ} (hz : 0 < z) :
    Relaxed.Native51.poincare (heatBath G z) (literalMass G z) = Native142.discrete G z := by
  rw [Native142.discrete_eq G z hz, literal_law]
  rfl

theorem hitting_time_coherence {n : ℕ} (G : Graph n) {z : ℝ} (hz : 0 < z)
    (ε : ℝ) (t : ℕ) : Native11.mixingTimeAt G z ε t ↔ Native12.mixing G z ε t := by
  rw [Native11.mixingTimeAt_eq G z hz,Native12.mixing_iff G z hz]

end
end HC_RRG
#print axioms HC_RRG.heat_tv_coherence
#print axioms HC_RRG.heat_rayleigh_coherence
#print axioms HC_RRG.hitting_time_coherence
