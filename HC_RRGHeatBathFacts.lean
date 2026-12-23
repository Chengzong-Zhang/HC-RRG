import Transition.Clock
import Transition.Literal
import HC_RRGLocality2b

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 300000

section
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
theorem literal_heat_kernel {z : ℝ} (hz : 0 < z) :
    IsKernel (heatBath G z) := (thermal G hz).2.1

theorem literal_heat_reversible {z : ℝ} (hz : 0 < z) :
    IsReversible (literalMass G z) (heatBath G z) := by
  rw [literal_law]
  exact (thermal G hz).2.2.1

theorem literal_heat_stationary {z : ℝ} (hz : 0 < z) :
    evolve (heatBath G z) (literalMass G z) = literalMass G z := by
  rw [literal_law]
  exact (thermal G hz).2.2.2
end

theorem heat_jump_bound {n : ℕ} (G : Graph n) {z B : ℝ} (hz : 0 < z) (hB : 1 ≤ B)
    (X Y : State G) (hxy : 0 < heatBath G z X Y) :
    (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ):ℝ) ≤ B := by
  have h : (X.val \ Y.val).card + (Y.val \ X.val).card ≤ 1 := heatBath_jump G hz X Y hxy
  exact (show (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ):ℝ) ≤ 1 by exact_mod_cast h).trans hB

end
end HC_RRG
#print axioms HC_RRG.literal_heat_kernel
#print axioms HC_RRG.literal_heat_reversible
#print axioms HC_RRG.literal_heat_stationary
#print axioms HC_RRG.heat_jump_bound
